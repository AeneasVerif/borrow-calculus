module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarry297
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassGuardCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWrapRt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRaise
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSameFoldKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDRKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryHide297

/-!
# The reach-tracked V2 carry across the fold pass (round m314A, R4 of `reports/bc3-wI-m311.md`)

The premise-free half of the reach-tracked carry (`Env.RCarryF_m297A`, `RCarry297.lean`) across
every move of the fold pass (`Env.FoldPassMove`), lifted along the states the pass reaches
(`Env.FoldPassReach.rCarryF_m311`). A move keeps the hidden lifetimes and the anchor pairs
(`Env.FoldPassStep0`), so the subjects `reach_Ω(F)`, the selector `hidden(Ω)` and the context
`Γ₀.thaw^Ω` are unchanged; what is owed is the clause family `Env.RFormsX_m297A` at every depth
(`Env.VCarryX_m314`). Every subject has a hidden initial lifetime (`reach ⊆ hidden`), so for the
moves whose crossing fact is a transfer in every context above `Γ₀^Ω` the carry is the generic
`Env.VCarryG_m314` (any pair predicate with hidden initial lifetimes, any context above `Γ₀^Ω`).

* `cur`: the frames below are kept.
* PIN: `Call.Env.CallerKillStepsVBelow.of_pin`, the pin path invisible (recorded in the move).
* WRAP / wrapRt / wrapLeaf: (K3) `Env.CallerKillStepsV.foldWrapHid_m311I` at the crossing record
  `Env.WrapCrossHid_m311` (WRAP: recorded; wrapRt: zero crossing; wrapLeaf: (K) in every context).
* NORM / DEAD-RIGHT-F: `of_norm_m105A` / `of_deadWrap_m51A` at the fold as content container, the
  crossing transfer from the m22 gate of the recorded guard (`Env.NormCrossKept_m311`,
  `Env.DrOuterGuardO_m311`).
* RAISE: `of_sameFold_m110A`, zero crossing (clause 1 of the certificate).
* activated WRAP / W-DR: the kept form (K) in the killed contexts of `Γ₀^Ω` (`ActCrossKC_m233A`,
  `Env.ActWDRKept_m314`); a clause of the component `some y` is read in `Γ₀.thaw^Ω` killed at
  `y` then at the view `a`, which is below `y = α₀` (`viewLe`), so it is the single kill at `y`.

The DEAD-RIGHT twin of the gated-WRAP lemma (K1) for the reveal's DR-F run under the m176C guard:
`Env.crossHidKept_of_guard176_m314` and the carry `Env.FoldDeadRightAtFH_m301B.rCarryF176_m314`.

The pass-level conclusions (round m320B, at the merge of m314A with m315B) are no longer twins
here: `Call.fold_hide_pass_framed` and `Call.runtime_fold_framed`
(`PreparedRuntimeReorganization.lean`, which imports this file) conclude the carry themselves.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The per-step carries -/

/-- Proof-only (round m314A): **the reach-tracked carry of one step, generic form**: for every
    pair predicate whose initial lifetimes are hidden at the source, in every context above `Θc`,
    at every depth, the outer-view clauses are carried. -/
def Env.VCarryG_m314 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θc : LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (Pr : Lifetime → Lifetime → Prop), (∀ α₀ a, Pr α₀ a → α₀ ∈ Ω.hidden ∨ a ∈ Ω.hidden) →
    ∀ Θ : LftCtx, BC.Ctx.Le Θc Θ → ∀ d : Nat,
      Call.Env.CallerKillStepsV D Δ Pr Θ (Env.outFrames^[d] Ω) →
      Call.Env.CallerKillStepsV D Δ Pr Θ (Env.outFrames^[d] Ω')

/-- Proof-only (round m314A): **the reach-tracked carry of one step keeping the subjects**: the
    clause family `Env.RFormsX_m297A` at hidden subjects, in the context `Θ`, at every depth. -/
def Env.VCarryX_m314 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (Ω Ω' : Env) : Prop :=
  ∀ (S H : Finset Lifetime), S ⊆ Ω.hidden.toFinset → ∀ d : Nat,
    Env.RFormsX_m297A D Δ S H Θ (Env.outFrames^[d] Ω) →
    Env.RFormsX_m297A D Δ S H Θ (Env.outFrames^[d] Ω')

/-- The generic carry above `Γ^Ω` gives the clause family in `Γ.thaw^Ω`: each component's context
    is a kill of the thawed context, above `Γ^Ω`. -/
theorem Env.VCarryG_m314.toX {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.VCarryG_m314 D Δ (Env.hctx Γ Ω) Ω Ω') :
    Env.VCarryX_m314 D Δ (Env.hctx Γ.thaw Ω) Ω Ω' := by
  intro S H hS d hX x
  refine h _ (fun α₀ a hp => ?_) _ ((Env.hctx_le_thaw Γ Ω).trans (BC.Ctx.Le.kill_self _ x)) d
    (hX x)
  cases x with
  | none => exact .inr (List.mem_toFinset.mp (hS hp))
  | some y => exact .inl (List.mem_toFinset.mp (hS hp.2))

theorem Env.VCarryG_m314.of_outFrames {Θc : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) : Env.VCarryG_m314 D Δ Θc Ω Ω' :=
  fun _ _ _ _ d h => Call.Env.CallerKillStepsV.iterate_congr_outFrames hout d h

theorem Env.VCarryX_m314.of_outFrames {Θ : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) : Env.VCarryX_m314 D Δ Θ Ω Ω' :=
  fun _ _ _ d h => Env.RFormsX_m297A.iterate_congr_outFrames hout d h

/-- **A step keeping the hidden lifetimes and the anchor pairs** carries the reach-tracked forms
    once it carries the clause family at hidden subjects: the subjects, the selector and the
    context are those of the source. -/
theorem Env.RCarryF_m297A.of_vCarryX_m314 {L : Finset Lifetime} {Γ : LftCtx} {Ω Ω' : Env}
    (hhid : Ω'.hidden = Ω.hidden) (hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (h : Env.VCarryX_m314 D Δ (Env.hctx Γ.thaw Ω) Ω Ω')
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.RCarryF_m297A D Δ L Γ Ω Γ Ω' := by
  intro k F _ hX
  have hK : Env.hctx Γ.thaw Ω' = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hhid]) hanc hu
  rw [Env.reach_congr_anchors_m262B hanc F, hhid, hK]
  exact h _ _ (Env.reach_subset_hidden Ω F) k hX

/-! ### (K3): a `⊥`-wrap in the field of a folded value -/

/-- The current frame lies below every outer offset (port of m311I's scratch helper). -/
theorem Env.curFrame_le_outOffset_succ_m311I (d : Nat) (Ω : Env) :
    Ω.curFrame.bindings.length ≤ Call.Env.outOffset (d + 1) Ω := by
  induction d with
  | zero =>
      rw [Call.Env.outOffset_succ_iterate]
      simp [Call.Env.outOffset]
  | succ d ih =>
      rw [Call.Env.outOffset_succ_iterate]
      omega

/-- **(K3) The V2-shaped clauses across a fold-field `⊥`-wrap** (round m314A, port of m311I's
    kernel-checked scratch lemma, `reports/bc3-wI-m311.md` cp. 2): at any pair predicate whose
    initial lifetimes are hidden, in any context `Θ` above `Θc`, at every depth, given the
    crossing transfer at `Θc` of the crossed hidden-`α₀` borrows of an outer-frame write. -/
theorem Env.CallerKillStepsV.foldWrapHid_m311I {Pr : Lifetime → Lifetime → Prop}
    {Θ Θc : LftCtx} {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} {T : String}
    {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hPr : ∀ α₀ a, Pr α₀ a → α₀ ∈ Ω.hidden)
    (hkept : Ω.curFrame.bindings.length ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId)
      (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      P = P₁ ++ .deref :: P₂ → Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write w P₂ (.bot (some c) τ_b) w' → α₀ ∈ Ω.hidden →
      Value.CrossTransfer D Δ Θc w w' τ_p)
    (hΘ : BC.Ctx.Le Θc Θ) (d : Nat)
    (hcl : Call.Env.CallerKillStepsV D Δ Pr Θ (Env.outFrames^[d] Ω)) :
    Call.Env.CallerKillStepsV D Δ Pr Θ (Env.outFrames^[d] Ω') := by
  refine Call.Env.CallerKillStepsV.iterate_write d hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content h vs])) (fun π' hp hq _ => ?_) hcl
  obtain ⟨hr', hw'⟩ := Call.EnvWrite.iterate_outFrames_at hr hw d hp hq
  obtain ⟨p', Q'⟩ := π'
  change Q' = Q at hq
  subst hq
  change p' + Call.Env.outOffset d Ω = p at hp
  by_cases hlt : p' < (Env.outFrames^[d] Ω).curFrame.bindings.length
  · exact Call.Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [Call.EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Call.Env.outOffset (d + 1) Ω ≤ p := by
      rw [Call.Env.outOffset_succ_iterate]
      omega
    have hcur : Ω.curFrame.bindings.length ≤ p :=
      le_trans (Env.curFrame_le_outOffset_succ_m311I d Ω) hoff
    exact Call.Env.CallerKillStepsVBelow.of_wrapAtCT hk (hcl.mono (fun _ _ h => h)
        (BC.Ctx.Le.refl Θ)) hr' hw' hrc hwP
      (fun P₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hP h₁ h₂ hpr G hG =>
        hkept hcur P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hP h₁ h₂ (hPr α₀ a hpr) G hG) hΘ

/-- **The WRAP's crossing record carries the reach-tracked clause family** ((K3) at the record). -/
theorem Env.WrapCrossHid_m311.vCarryX_m314 {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.WrapCrossHid_m311 D Δ Γ Ω Ω') :
    Env.VCarryX_m314 D Δ (Env.hctx Γ.thaw Ω) Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, hrK, hwK,
    hrc, hwP, hkept, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  intro S H hS d hX x₀
  cases x₀ with
  | none =>
      refine Call.Env.CallerKillStepsV.iterate_write (π := ⟨i, Q⟩) d (.base hl hrK)
        (.base hl hwK rfl)
        (fun _ => by rw [Value.toBC_fold_content hd vs]; exact BC.Subtype.refl' _)
        (.inr (by rw [Value.toBC_fold_content hd vs])) (fun π' hp hq _ => ?_) (hX none)
      obtain ⟨hr', hw'⟩ := Call.EnvWrite.iterate_outFrames_at (π := ⟨i, Q⟩) (.base hl hrK)
        (.base hl hwK rfl) d hp hq
      obtain ⟨p', Q'⟩ := π'
      change Q' = Q at hq
      subst hq
      change p' + Call.Env.outOffset d Ω = i at hp
      by_cases hlt : p' < (Env.outFrames^[d] Ω).curFrame.bindings.length
      · exact Call.Env.CallerKillStepsVBelow.of_lt_curFrame
          (by rw [Call.EnvWrite.curFrame_length_eq hw']; exact hlt)
      · have hoff : Call.Env.outOffset (d + 1) Ω ≤ i := by
          rw [Call.Env.outOffset_succ_iterate]
          omega
        have hcur : Ω.curFrame.bindings.length ≤ i :=
          le_trans (Env.curFrame_le_outOffset_succ_m311I d Ω) hoff
        intro S' ℓ α₀ a τ_p_0 τ_p w hx hnv hout hpr
        obtain ⟨_, w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ :=
          Call.EnvWrite.wrapAt_back hk hr' hw' hrc hwP hx hnv
        have h₀ := hX none _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hpr
        rcases hcase with rfl | ⟨P₁, P₂, hP', hr₁, hw₁⟩
        · exact h₀
        · exact HasType.mono ((Env.hctx_le_thaw Γ Ω).kill (some a))
            ((hkept hcur P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w₀ w hP' hr₁ hw₁).2 a rfl
              (List.mem_toFinset.mp (hS hpr))
              (HasType.mono ((Env.hctx_thaw_le Γ Ω).kill (some a)) h₀))
  | some y =>
      exact Env.CallerKillStepsV.foldWrapHid_m311I hk (.base hl hrK) (.base hl hwK rfl) hrc hwP
        (fun _ _ hp => List.mem_toFinset.mp (hS hp.2))
        (fun hcur P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hh =>
          (hkept hcur P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂).1 hh)
        ((Env.hctx_le_thaw Γ Ω).trans (BC.Ctx.Le.kill_self _ (some y))) d (hX (some y))

/-- **A zero-crossing retyped WRAP has the crossing record** (nothing is crossed). -/
theorem Env.WrapStepRt_m171C.wrapCrossHid_m314 {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.WrapStepRt_m171C D Δ Γ Ω Ω') : Env.WrapCrossHid_m311 D Δ Γ Ω Ω' := by
  obtain ⟨i, W, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -, hget,
    -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, -, -, -, hz, rfl⟩ := h
  exact ⟨i, x, root, out, Q, T, n, some (αs, θ₀), τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget,
    hrK, hwK, hrc, hwP,
    fun _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hPe h₁ _ => absurd h₁ (hz P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe),
    rfl⟩

/-- **A tested leaf WRAP has the crossing record** ((K): every crossed borrow keeps its typing in
    every context). -/
theorem Env.WrapStepLeaf_m195B.wrapCrossHid_m314 {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.WrapStepLeaf_m195B D Δ Γ Ω Ω') : Env.WrapCrossHid_m311 D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, W, c, τ_b, f', hget, -, hrK,
    hwK, -, hrc, hwP, ⟨-, -, -, -, hK⟩, rfl⟩ := h
  exact ⟨i, x, root, out, Q₀, T, n, some (αs, θ₀), τs, vs, ηs, none, φ, k, hk, W, c, τ_b, f',
    hget, hrK, hwK, hrc, hwP,
    fun _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ =>
      ⟨fun _ G _ ht =>
          hK P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ (Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂) G ht,
        fun a _ _ ht =>
          hK P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ (Write.crossedMutBorrow_m182B (hPe ▸ hwP) h₁ h₂) _ ht⟩,
    rfl⟩

/-! ### Rewrites below a content container -/

/-- Proof-only (round m314A): **the crossing transfer at `Θ` of the borrows of `f` with an initial
    lifetime or view in `H` crossed by the write `f ↦ f'` of `nv` at `P`**. -/
def Value.HidCrossT_m314 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (H : List Lifetime)
    (f f' nv : Value) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ → Read f P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write w P₂ nv w' → Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    (α₀ ∈ H ∨ ∃ a, α = some a ∧ a ∈ H) →
    Value.CrossTransfer D Δ Θ w w' τ_p

/-- **The crossing fact of a write below a content container, for any family of kept contexts**
    (the context-indexed twin of `Call.Value.containerCrossK_m133A`): a borrow crossed above the
    container `K` keeps a BC content at least as precise (`Write.toBC_container`); one crossed
    below it is retyped by `hbelow` in the contexts `Tr` selects. -/
theorem Value.containerCrossG_m314 {Tr : Lifetime → Option Lifetime → LftCtx → Prop}
    {root K K' cK cK' nv : Value} {Q P : PathElems} {ek : PathElem}
    (hrK : Read root Q K) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hwP : Write cK P nv cK')
    (hbelow : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read cK P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ nv w' →
      Read cK' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ∀ G : LftCtx, Tr α₀ α G → HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    ∀ (R₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w w' : Value), Q ++ ek :: P = R₁ ++ .deref :: P₂ →
      Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ nv w' →
      ∀ G : LftCtx, Tr α₀ α G → HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p := by
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hbc : K'.toBC = K.toBC := Write.toBC_container hct hwK
  have hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rintro ℓ α₀ α τ_p_0 τ_p w rfl
    simp [Value.IsContentContainer] at hct
  intro R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ G htr ht
  rcases List.append_eq_append_iff.mp hR with ⟨a', rfl, hfa⟩ | ⟨c'', hQ, hdc⟩
  · cases a' with
    | nil => exact absurd (Read.det hr₁ (by simpa using hrK)).symm (hnmb _ _ _ _ _ _)
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨u', hu', huP⟩ := Read.split hr₁
        obtain rfl := Read.det hu' hrK
        obtain ⟨c₁, hc₁, hc₁P⟩ := Read.cons_iff.mp huP
        rw [hKc, Option.some.injEq] at hc₁
        subst hc₁
        have hwP' : Write cK (P₁ ++ .deref :: P₂) nv cK' := by
          rw [← hP]
          exact hwP
        exact hbelow P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hc₁P hw₁
          (Read.write_cross_m133A hc₁P hwP' hw₁) G htr ht
  · cases c'' with
    | nil =>
        simp only [List.append_nil] at hQ
        subst hQ
        exact absurd (Read.det hr₁ hrK).symm (hnmb _ _ _ _ _ _)
    | cons e₁ Z =>
        simp only [List.cons_append, List.cons.injEq] at hdc
        obtain ⟨rfl, rfl⟩ := hdc
        subst hQ
        obtain ⟨m, hm, hmR⟩ := Read.split hrK
        obtain rfl := Read.det hm hr₁
        obtain ⟨u₁, hu₁, huR⟩ := Read.cons_iff.mp hmR
        simp only [Value.childAt, Option.some.injEq] at hu₁
        subst hu₁
        obtain ⟨v₁, v₁', hv₁, hw₁', hw₂⟩ := Write.split hw₁
        obtain rfl := Read.det hv₁ huR
        obtain rfl := Write.det hw₁' hwKP
        unfold HasType at ht ⊢
        rw [Write.toBC_congr hw₂ huR hbc]
        exact ht

/-- The outer offsets past the current frame: a position of the frames at depth `d` outside their
    current frame is outside the current frame of `Ω`. -/
theorem Env.curFrame_le_of_iterate_m314 {Ω : Env} {d p q : Nat}
    (hp : q + Call.Env.outOffset d Ω = p)
    (hlt : ¬ q < (Env.outFrames^[d] Ω).curFrame.bindings.length) :
    Ω.curFrame.bindings.length ≤ p := by
  have hoff : Call.Env.outOffset (d + 1) Ω ≤ p := by
    rw [Call.Env.outOffset_succ_iterate]
    omega
  exact le_trans (Env.curFrame_le_outOffset_succ_m311I d Ω) hoff

/-- **The generic carry of a rewrite below a content container of a binding** whose crossed
    hidden-`α₀` borrows have the crossing transfer at `Θc` in an outer frame: the binding keeps its
    BC view, so `Call.Env.CallerKillStepsV.iterate_write` reduces the carry to the clauses below
    the binding, given by the rewrite's own transport `hstep` from the root-level crossing fact
    (`Value.containerCrossG_m314`). -/
theorem Env.vCarryG_container_m314 {Θc : LftCtx} {Ω : Env} {p : Nat} {Q P : PathElems}
    {root out K K' cK cK' n nv : Value} {ek : PathElem}
    (hl : Ω.lookup p = some root) (hrK : Read root Q K) (hct : K.IsContentContainer)
    (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K') (hwo : Write root Q K' out)
    (hrc : Read cK P n) (hwP : Write cK P nv cK')
    (hbelow : Ω.curFrame.bindings.length ≤ p →
      Value.HidCrossT_m314 D Δ Θc Ω.hidden cK cK' nv P)
    (hstep : ∀ (Pr : Lifetime → Lifetime → Prop) (Θ : LftCtx) (E E' : Env) (p' : Nat),
      Call.Env.CallerKillStepsV D Δ Pr Θ E → E.lookup p' = some root →
      EnvWrite E ⟨p', Q ++ ek :: P⟩ nv E' → BC.Ctx.Le Θc Θ →
      Call.Value.DWCrossAt_m51A D Δ (fun b β => ∃ a, β = some a ∧ Pr b a) Θc root
        (Q ++ ek :: P) nv →
      ∀ π, Call.Env.CallerKillStepsVBelow D Δ Pr Θ E' π) :
    Env.VCarryG_m314 D Δ Θc Ω (Ω.update p out) := by
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hwr : Write root (Q ++ ek :: P) nv out := Write.append hrK hwKP hwo
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  intro Pr hPr Θ hΘ d hcl
  refine Call.Env.CallerKillStepsV.iterate_write (π := ⟨p, []⟩) d (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
    (.inr hto) (fun π' hp _ _ => ?_) hcl
  obtain ⟨hl', hw'⟩ := Call.EnvWrite.deadWrap_iterate_m51A hl hrn hwr rfl d hp
  by_cases hlt : π'.pos < (Env.outFrames^[d] Ω).curFrame.bindings.length
  · exact Call.Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [Call.EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hcur : Ω.curFrame.bindings.length ≤ p := Env.curFrame_le_of_iterate_m314 hp hlt
    have hcr := Value.containerCrossG_m314
      (Tr := fun b β G => (∃ a, β = some a ∧ Pr b a) ∧ BC.Ctx.Le Θc G) hrK hct hKc hwK hwP
      fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ h₁' G hG ht => by
        obtain ⟨⟨a, rfl, hpr⟩, hle⟩ := hG
        exact hbelow hcur P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hPe h₁ h₂ h₁'
          ((hPr α₀ a hpr).imp_right fun ha => ⟨a, rfl, ha⟩) G hle ht
    exact hstep Pr Θ _ _ π'.pos hcl hl' hw' hΘ
      (fun R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ htr G hG ht =>
        hcr R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ G ⟨htr, hG⟩ ht) π'

/-- **The outer-view clauses below a `⊥`-wrap, crossing fact at the clauses' own kill** (the
    single-kill twin of `Call.Env.CallerKillStepsVBelow.of_botWrap_m83I`). -/
theorem Env.CallerKillStepsVBelow.of_botWrap1_m314 {Pr : Lifetime → Lifetime → Prop}
    {Θ : LftCtx} {E E' : Env} {p : Nat} {R : PathElems} {root n : Value} {τ_b : BC.Ty}
    (hpre : Call.Env.CallerKillStepsV D Δ Pr Θ E)
    (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ (.bot (some n) τ_b) E') (hnvR : ¬ root.VisibleAlong R)
    (hcross : ∀ (R₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w w' : Value), R = R₁ ++ .deref :: P₂ →
      Read root R₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w P₂ (.bot (some n) τ_b) w' →
      Pr α₀ a → HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p →
      HasType D Δ (Θ.killOpt (some a)) ∅ w' τ_p) (π : Path) :
    Call.Env.CallerKillStepsVBelow D Δ Pr Θ E' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnv hout hP
  obtain ⟨q₀, w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ :=
    Call.EnvWrite.botWrap_back_m83I hl hrn hw hnvR hx hnv
  have h₀ := hpre q₀ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨R₁, P₂, hR, hr₁, hw₁⟩
  · exact h₀
  · exact hcross R₁ P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hR hr₁ hw₁ hP h₀

/-- **The outer-view clauses below a dead wrap, crossing fact at the clauses' own kill** (the
    single-kill twin of `Call.Env.CallerKillStepsVBelow.of_deadWrap_m51A`). -/
theorem Env.CallerKillStepsVBelow.of_deadWrap1_m314 {Pr : Lifetime → Lifetime → Prop}
    {Θ : LftCtx} {E E' : Env} {p : Nat} {R : PathElems} {root n d : Value}
    (hdw : d.DeadWrapOf n) (hpre : Call.Env.CallerKillStepsV D Δ Pr Θ E)
    (hl : E.lookup p = some root) (hrn : Read root R n) (hw : EnvWrite E ⟨p, R⟩ d E')
    (hnvR : ¬ root.VisibleAlong R)
    (hcross : ∀ (R₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w w' : Value), R = R₁ ++ .deref :: P₂ →
      Read root R₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w P₂ d w' →
      Pr α₀ a → HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p →
      HasType D Δ (Θ.killOpt (some a)) ∅ w' τ_p) (π : Path) :
    Call.Env.CallerKillStepsVBelow D Δ Pr Θ E' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnv hout hP
  obtain ⟨q₀, w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ :=
    Call.EnvWrite.deadWrap_back_m51A hdw hl hrn hw hnvR hx hnv
  have h₀ := hpre q₀ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨R₁, P₂, hR, hr₁, hw₁⟩
  · exact h₀
  · exact hcross R₁ P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hR hr₁ hw₁ hP h₀

/-- **A component's clause context at a subject below its initial lifetime is a single kill of
    `Γ^Ω`, up to `Ctx.Le` both ways**: at `x = none` the kill at the view of `Γ.thaw^Ω`; at
    `x = some α₀` the view `a` is below `α₀` (`hle`), so killing it after `α₀` changes nothing. -/
theorem Env.compKill_m314 {Γ : LftCtx} {Ω : Env} {S H : Finset Lifetime} {x : Option Lifetime}
    {α₀ a : Lifetime} (hpr : Env.rPair_m297A S H x α₀ a)
    (hle : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) :
    ∃ b : Option Lifetime,
      BC.Ctx.Le ((Env.hctx Γ Ω).killOpt b) (((Env.hctx Γ.thaw Ω).killOpt x).killOpt (some a)) ∧
      BC.Ctx.Le (((Env.hctx Γ.thaw Ω).killOpt x).killOpt (some a)) ((Env.hctx Γ Ω).killOpt b) := by
  cases x with
  | none =>
      have e : (Env.hctx Γ.thaw Ω).killOpt none = Env.hctx Γ.thaw Ω :=
        BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
      rw [e]
      exact ⟨some a, (Env.hctx_le_thaw Γ Ω).kill _, (Env.hctx_thaw_le Γ Ω).kill _⟩
  | some y =>
      obtain ⟨rfl, -⟩ := hpr
      have hle' := (Env.hctx_le_thaw Γ Ω).lftLe hle
      rw [BC.LftCtx.kill_eq_of_dead (Env.lftDead_kill_of_le_m297A hle')]
      exact ⟨some α₀, (Env.hctx_le_thaw Γ Ω).kill _, (Env.hctx_thaw_le Γ Ω).kill _⟩

/-- **The clause-family carry of a rewrite below a content container with the kept form (K) in
    an outer frame** (the activated WRAP / W-DR): (K) holds in the killed contexts of `Γ^Ω`, and
    each clause context of a crossed subject is one of them up to `Ctx.Le` (`Env.compKill_m314`,
    the view below the initial lifetime by `viewLe`). -/
theorem Env.vCarryX_containerK_m314 {Γ : LftCtx} {Ω : Env} {p : Nat} {Q P : PathElems}
    {root out K K' cK cK' n nv : Value} {ek : PathElem}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hl : Ω.lookup p = some root) (hrK : Read root Q K) (hct : K.IsContentContainer)
    (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K') (hwo : Write root Q K' out)
    (hrc : Read cK P n) (hwP : Write cK P nv cK')
    (hkept : Ω.curFrame.bindings.length ≤ p →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) cK cK' P)
    (hstep : ∀ (Pr : Lifetime → Lifetime → Prop) (Θ : LftCtx) (E E' : Env) (p' : Nat),
      Call.Env.CallerKillStepsV D Δ Pr Θ E → E.lookup p' = some root →
      EnvWrite E ⟨p', Q ++ ek :: P⟩ nv E' →
      (∀ (R₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
        Q ++ ek :: P = R₁ ++ .deref :: P₂ →
        Read root R₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w P₂ nv w' → Pr α₀ a →
        HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p → HasType D Δ (Θ.killOpt (some a)) ∅ w' τ_p) →
      ∀ π, Call.Env.CallerKillStepsVBelow D Δ Pr Θ E' π) :
    Env.VCarryX_m314 D Δ (Env.hctx Γ.thaw Ω) Ω (Ω.update p out) := by
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hwr : Write root (Q ++ ek :: P) nv out := Write.append hrK hwKP hwo
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  intro S H _ d hX x
  refine Call.Env.CallerKillStepsV.iterate_write (π := ⟨p, []⟩) d (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
    (.inr hto) (fun π' hp _ _ => ?_) (hX x)
  obtain ⟨hl', hw'⟩ := Call.EnvWrite.deadWrap_iterate_m51A hl hrn hwr rfl d hp
  by_cases hlt : π'.pos < (Env.outFrames^[d] Ω).curFrame.bindings.length
  · exact Call.Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [Call.EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hcur : Ω.curFrame.bindings.length ≤ p := Env.curFrame_le_of_iterate_m314 hp hlt
    refine hstep _ _ _ _ π'.pos (hX x) hl' hw'
      (fun R₁ P₂ ℓ α₀ a τ_p_0 τ_p w w' hR h₁ h₂ hpr ht => ?_) π'
    have hle : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀) :=
      hwf.toWellFormed.viewLe_m107B (EnvRead.base (π := ⟨p, R₁⟩) hl h₁)
    obtain ⟨b, hle₁, hle₂⟩ := Env.compKill_m314 hpr hle
    have hcr := Value.containerCrossG_m314
      (Tr := fun _ β G => β = some a ∧ G = ((Env.hctx Γ.thaw Ω).killOpt x).killOpt (some a))
      hrK hct hKc hwK hwP fun P₁ P₂' ℓ' α₀' α' τ_p_0' τ_p' u u' hPe hu hwu hu' G hG hut => by
        obtain ⟨rfl, rfl⟩ := hG
        exact HasType.mono hle₁ (hkept hcur P₁ P₂' ℓ' α₀' (some a) τ_p_0' τ_p' u u' hPe hu hu'
          trivial b (HasType.mono hle₂ hut))
    exact hcr R₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hR h₁ h₂ _ ⟨rfl, rfl⟩ ht

/-! ### The moves -/

/-- **PIN at an invisible path** carries the clauses (`Call.Env.CallerKillStepsVBelow.of_pin`). -/
theorem Env.vCarryG_pin_m314 {Θc : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) Ω')
    (hnv : ∀ b root, Ω.bindings[π.pos]? = some (b, root) → ¬ root.VisibleAlong π.projs) :
    Env.VCarryG_m314 D Δ Θc Ω Ω' := by
  have hto : (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w).toBC =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC := by simp only [Value.toBC]
  intro _ _ _ _ d hcl
  exact Call.Env.CallerKillStepsV.iterate_write d hr hw
    (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
    (.inr hto) (fun π' hp hq _ => by
      obtain ⟨hr', hw'⟩ := Call.EnvWrite.iterate_outFrames_at hr hw d hp hq
      exact Call.Env.CallerKillStepsVBelow.of_pin hcl hr' hw'
        (Call.Env.not_visiblePath_of_binding (Call.Env.not_visibleAlong_iterate d hnv hp hq))) hcl

/-- The m22 gate at every crossed position gives the crossing transfer above `Γ^Ω`
    (`Value.DrCrossGood_m19w3.hasType`), at any written node. -/
theorem Env.CrossAllGood_m171C.hidCrossT_m314 {Γ : LftCtx} {Ω : Env} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {k : Nat} (hk : k < vs.length) {f' nv : Value}
    {P : PathElems} (hD : D.WellFormed)
    (hg : Env.CrossAllGood_m171C D Δ Γ Ω root Q T n αs τs vs ηs k f' P)
    (hwf' : f'.toBC.WellFormed D Δ.toBC) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) (H : List Lifetime) :
    Value.HidCrossT_m314 D Δ (Env.hctx Γ Ω) H vs[k] f' nv P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ _ hr' _ G hle hty
  exact (hg P₁ (.deref :: P₂) hPe (List.cons_ne_nil _ _) vs[k] ℓ α₀ α τ_p_0 τ_p w w'
    (List.getElem?_eq_getElem hk) h₁ hr' G hle hty T_d hT hk').hasType hD hle hwf' hre hr'

/-- **The DEAD-RIGHT twin of (K1)** (round m314A; for the reveal's DR-F run,
    `reports/bc3-wI-m311.md` cp. 3 Q4): under the m176C guard (`Env.CrossAllExposedGood_m176C`,
    the guard of `Env.DrOuterGuard176_m306B`), every crossed borrow with a HIDDEN initial
    lifetime is not frozen (`hidden_wf`), so it passes the m22 gate and its new content is retyped
    in every context above `Γ^Ω`. Stated for any written node `nv` (the DR-F's dead borrow; (K1)'s `⊥`). -/
theorem Env.crossHidKept_of_guard176_m314 {Γ : LftCtx} {Ω : Env} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {k : Nat} (hk : k < vs.length) {f' nv : Value}
    {P : PathElems} (hD : D.WellFormed) (hhw : Env.HiddenWf Γ Ω)
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hg : Env.CrossAllExposedGood_m176C D Δ Γ Ω root Q T n αs τs vs ηs k f' P) :
    Value.HidCrossT_m314 D Δ (Env.hctx Γ Ω) Ω.hidden vs[k] f' nv P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ _ hr' hhid G hle hty
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  obtain ⟨T_d, hT, hk'⟩ := hTd
  rcases (hg P₁ (.deref :: P₂) hPe (by simp)).2 with hgood | hfrz
  · exact (hgood vs[k] ℓ α₀ α τ_p_0 τ_p w w' hkc h₁ hr' G hle hty T_d hT hk').hasType hD hle
      hwf' (hre T_d hT hk') hr'
  · rcases hhid with hhid | ⟨a, rfl, hhid⟩
    · exact absurd (Γ.frozenLive (hfrz vs[k] ℓ α₀ α τ_p_0 τ_p w hkc h₁).1) (hhw.not_live α₀ hhid)
    · exact absurd (Γ.frozenLive ((hfrz vs[k] ℓ α₀ (some a) τ_p_0 τ_p w hkc h₁).2 a rfl))
        (hhw.not_live a hhid)

/-- The new field of a DEAD-RIGHT-F at depth is well formed, and the folded value's declaration
    has the field (the facts of `Env.FoldDeadRightAt.killCarry_guard_m188B`). -/
theorem Env.drFieldWf_m314 {Γ : LftCtx} {i : Nat} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {x : String} {root : Value} {Q : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {f' : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write vs[k] P
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f')
    (hleaf : ∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))))
    (hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)) :
    f'.toBC.WellFormed D Δ.toBC ∧
      ∃ T_d, D.HasTypeDecl T T_d ∧ k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hD : D.WellFormed := hwf.declsWf
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      vs[k].loanSet vs[k] f' :=
    Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) hwff hrN hwP
      subset_rfl fun Λ'' _ => hleaf Λ''
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hxwf
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  exact ⟨(hwff'.weak hD).toBCWF, T_d, hT, hlen ▸ hk⟩

/-- **The carry of a DEAD-RIGHT-F at depth (relaxed P37) whose crossed hidden-`α₀` borrows have
    the crossing transfer above `Γ^Ω` in an outer frame**: `of_deadWrap_m51A` at the fold as
    content container. -/
theorem Env.FoldDeadRightAtFH_m301B.vCarryG_of_m314 {Γ : LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω')
    (hbelow : ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value)
      (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
      (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
      root.FoldedSpineAlong Q →
      Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
      Ω' = Ω.update i out → vs[k].LoanSpineAlong false P →
      Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write vs[k] P
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' →
      (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) →
      (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
      Value.HidCrossT_m314 D Δ (Env.hctx Γ Ω) Ω.hidden vs[k] f'
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) P) :
    Env.VCarryG_m314 D Δ (Env.hctx Γ Ω) Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, -, hleaf, hxwf, -, hre, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ) [.field k] f'
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hrn : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], hKc, hrN⟩)
  have hnvR : ¬ root.VisibleAlong (Q ++ .field k :: P) :=
    Value.container_path_invisible_m110A hrK hct P
  refine Env.vCarryG_container_m314 hl hrK hct hKc hwK₁ hwK hrN hwP
    (fun hcur => hbelow x root out Q T n αs θ₀ τs vs ηs φ k hk P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p
      τ'_c hcur hget hQ hrK hwK rfl hP hrN hwP hleaf hxwf hre)
    fun Pr Θ E E' p' hpre hl' hw' hΘ hc π => ?_
  exact Call.Env.CallerKillStepsVBelow.of_deadWrap_m51A (.inl ⟨β, τ'_p, τ'_c, rfl⟩) hpre hl'
    hrn hw' hnvR
    (fun R₁ P₂ ℓ' b β' σ_0 σ u u' hR h₁ h₂ htr c ht =>
      hc R₁ P₂ ℓ' b β' σ_0 σ u u' hR h₁ h₂ htr _ (hΘ.trans (BC.Ctx.Le.kill_self _ c)) ht) π

/-- **The carry of a strict DEAD-RIGHT-F at depth under the m172A guard** (`Env.DrOuterGuardO_m311`,
    recorded in the move): the m22 gate at every crossed position. -/
theorem Env.FoldDeadRightAt.vCarryG_m314 {Γ : LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (hg : Env.DrOuterGuardO_m311 D Δ Γ i Ω Ω') : Env.VCarryG_m314 D Δ (Env.hctx Γ Ω) Ω Ω' := by
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  refine h.toFH_m301B.vCarryG_of_m314 fun x root out Q T n αs θ₀ τs vs ηs φ k hk P f' ℓ α₀ α
    τ_p_0 τ_p w β τ'_p τ'_c hcur hget hQ hrK hwK hΩ hP hrN hwP hleaf hxwf hre => ?_
  obtain ⟨hwf', T_d, hT, hk'⟩ := Env.drFieldWf_m314 hinv hk hget hQ hrK hP hrN hwP hleaf hxwf
  exact (hg hcur x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c
    hget hrK hwK hΩ (List.getElem?_eq_getElem hk) hrN hwP).hidCrossT_m314 hk hD hwf' hT hk'
    (hre T_d hT hk') Ω.hidden

/-- **The carry of a DR-F at depth (relaxed P37) under the m176C guard** (the reveal's DR-F,
    `fold_pass_deadRightF_outer0_176_m306B`): the DEAD-RIGHT twin of (K1)
    (`Env.crossHidKept_of_guard176_m314`) at every crossed hidden-`α₀` borrow. -/
theorem Env.FoldDeadRightAtFH_m301B.vCarryG176_m314 {Γ : LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω')
    (hg : Ω.curFrame.bindings.length ≤ i → Env.DrOuterGuard176_m306B D Δ Γ i Ω Ω') :
    Env.VCarryG_m314 D Δ (Env.hctx Γ Ω) Ω Ω' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  refine h.vCarryG_of_m314 fun x root out Q T n αs θ₀ τs vs ηs φ k hk P f' ℓ α₀ α
    τ_p_0 τ_p w β τ'_p τ'_c hcur hget hQ hrK hwK hΩ hP hrN hwP hleaf hxwf hre => ?_
  obtain ⟨hwf', hTd⟩ := Env.drFieldWf_m314 hinv hk hget hQ hrK hP hrN hwP hleaf hxwf
  exact Env.crossHidKept_of_guard176_m314 hk hD hhw hwf' hTd hre
    (hg hcur x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c hget
      hrK hwK hΩ (List.getElem?_eq_getElem hk) hrN hwP)

/-- **The reach-tracked carry of the reveal's DR-F under the m176C guard**, the hidden lifetimes
    and the anchor pairs kept (as `fold_pass_deadRightF_outer0_176_m306B` gives them). -/
theorem Env.FoldDeadRightAtFH_m301B.rCarryF176_m314 {Γ : LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω')
    (hg : Ω.curFrame.bindings.length ≤ i → Env.DrOuterGuard176_m306B D Δ Γ i Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (L : Finset Lifetime) : Env.RCarryF_m297A D Δ L Γ Ω Γ Ω' :=
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, rfl⟩ := h
    exact Env.upConstraints_update _ _ _
  Env.RCarryF_m297A.of_vCarryX_m314 hhid hanc (h.vCarryG176_m314 hinv hg).toX hu

/-- **C-DRL (iii) with the reach-tracked carry**: `fold_pass_deadRightF_outer0_176_m306B` and the
    premise-free V2 carry of its step, for every family. -/
theorem fold_pass_deadRightF_outer0_176R_m314 {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ₀ i Ω Ω')
    (hg : Env.DrOuterGuard176_m306B D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep0 D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ₀ Ω Γ₀ Ω' := by
  obtain ⟨h0, hlt, hrl⟩ := fold_pass_deadRightF_outer0_176_m306B hinv hdvp h hg
  exact ⟨h0, hlt, hrl, fun L =>
    h.rCarryF176_m314 hinv (fun _ => hg) h0.2.2.2.2.1 h0.2.2.2.2.2.1 L⟩

/-- **The carry of a guarded NORM at depth** (the guard at the step's own decomposition): the m22
    gate retypes every crossed borrow above `Γ^Ω`; the normed borrow's view is `∅`, so it is no
    subject (`Call.Env.CallerKillStepsVBelow.of_norm_m105A`). The facts of the new field are those
    of `Env.NormStepAtDepthF.killCarry_guard_m188B`. -/
theorem Env.NormStepGuarded_m172A.vCarryG_m314 {Γ : LftCtx} {A : Lifetime → Prop} {i : Nat}
    {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.NormStepGuarded_m172A D Δ Γ A i Ω Ω') :
    Env.VCarryG_m314 D Δ (Env.hctx Γ Ω) Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w, f',
    act, -, ⟨hget, hQ, hrK, hwK, hwfK, hP, hact, hrc, hwP, -, hcwf, hre, rfl⟩, hg⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden
    (Value.FoldedSpineAlong.bot_not_mem_tuD hQ) (hhw.2.2.2 _ _ hmem)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hD : D.WellFormed := by
    have h' : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h'.declsWf
  have hkill : (Env.hctx Γ Ω).killOpt none = Env.hctx Γ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f' :=
    Subtype.write_spine hD P hP (fun h _ => by
        rw [Value.toBC, Value.toBC]
        exact BC.SubtypeTF.mutBorrow_none_le_dead (hact h) hcwf.2.2.2.2)
      hwff hrc hwP hrf.loanSet_subset fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
    obtain ⟨-, h2⟩ := hcwf
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h2⟩
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hnwf
  obtain ⟨T_d, hT, hk'⟩ : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    exact ⟨T_d, hT, hlen ▸ hk⟩
  have hre' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    have h' := hre T_d hT hk'
    rwa [hkill] at h'
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ) [.field k] f'
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hrn : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], hKc, hrc⟩)
  refine Env.vCarryG_container_m314 hl hrK hct hKc hwK₁ hwK hrc hwP
    (fun _ => (And.left hg).hidCrossT_m314 hk hD (hwff'.weak hD).toBCWF hT hk' hre' Ω.hidden)
    fun Pr Θ E E' p' hpre hl' hw' hΘ hc π => ?_
  exact Call.Env.CallerKillStepsVBelow.of_norm_m105A hpre hl' hrn hw'
    (fun R₁ P₂ ℓ' b β σ_0 σ u u' hR h₁ h₂ htr c ht =>
      hc R₁ P₂ ℓ' b β σ_0 σ u u' hR h₁ h₂ htr _ (hΘ.trans (BC.Ctx.Le.kill_self _ c)) ht) π

/-- **The carry of an outer RAISE** (zero crossing, clause 1 of its certificate;
    `Call.Env.CallerKillStepsVBelow.of_sameFold_m110A`), at any context. -/
theorem Env.RaiseStepOuter_m174C.vCarryG_m314 {Γ Θc : LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RaiseStepOuter_m174C D Δ Γ i Ω Ω') : Env.VCarryG_m314 D Δ Θc Ω Ω' := by
  obtain ⟨hstep, hcert, -⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -,
    rfl⟩ := hstep
  obtain ⟨hz, -, -, -⟩ := hcert x root out Q T n αs θ₀ τs vs ηs ζ φ k hk P T₁ n₁ αs₁ αs'₁
    θ₁ τs₁ τs'₁ vs₁ ηs₁ φ₁ f' hget hrK hwK rfl hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hrn : Read root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], hKc, hrc⟩)
  refine Env.vCarryG_container_m314 hl hrK hct hKc hwK₁ hwK hrc hwP
    (fun _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hPe h₁ _ _ _ =>
      absurd h₁ (hz P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe))
    fun Pr Θ E E' p' hpre hl' hw' hΘ hc π => ?_
  exact Call.Env.CallerKillStepsVBelow.of_sameFold_m110A hpre hl' hrn hw'
    (Value.SameFold.adtRaise_m174C _ _ _ _ _ _ _ _ _ _) (fun _ _ _ _ _ _ he => by cases he)
    (fun e S => Value.container_below_invisible_m110A hrK hct P e S) hc hΘ π

/-- **The clause-family carry of the activated WRAP** (`Env.ExitWrapStepAct`; the kept form (K)
    of `Env.ActCrossKC_m233A` in an outer frame). -/
theorem Env.ExitWrapStepAct.vCarryX_m314 {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (h : Env.ExitWrapStepAct D Δ Γ Ω Ω') :
    Env.VCarryX_m314 D Δ (Env.hctx Γ.thaw Ω) Ω Ω' := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc, hwP,
    -, -, -, -, -, -, -, -, -, hkC, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hct, -⟩ := Value.actStored_contentContainer hs c'
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) :=
    Value.container_path_invisible_m110A hrK hct P
  obtain ⟨hrn, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact Env.vCarryX_containerK_m314 hwf hl hrK hct hc (Value.actStored_write hs c') hwK hrc hwP
    hkC.1 fun _ _ _ _ _ hpre hl' hw' hcr π =>
      Env.CallerKillStepsVBelow.of_botWrap1_m314 hpre hl' hrn hw' hnvR hcr π

/-- **The clause-family carry of the activated W-DR** at its crossing record
    (`Env.ActWDRKept_m314`, (K) in an outer frame). -/
theorem Env.ActWDRKept_m314.vCarryX_m314 {Γ : LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (h : Env.ActWDRKept_m314 D Δ Γ Ω Ω') :
    Env.VCarryX_m314 D Δ (Env.hctx Γ.thaw Ω) Ω Ω' := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hrK, hwK, hs, hc, hrc, hdw, hwP,
    hkO, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hct, -⟩ := Value.actStored_contentContainer hs c'
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) :=
    Value.container_path_invisible_m110A hrK hct P
  obtain ⟨hrn, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact Env.vCarryX_containerK_m314 hwf hl hrK hct hc (Value.actStored_write hs c') hwK hrc hwP
    hkO fun _ _ _ _ _ hpre hl' hw' hcr π =>
      Env.CallerKillStepsVBelow.of_deadWrap1_m314 hdw hpre hl' hrn hw' hnvR hcr π

/-! ### The pass -/

/-- **The clause-family carry of one move of the fold pass** (round m314A, R4): every move, no
    P3 premise, no row. -/
theorem Env.FoldPassMove.vCarryX_m314 {Γ₀ : LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (h : Env.FoldPassMove D Δ Γ₀ Ω Ω') :
    Env.VCarryX_m314 D Δ (Env.hctx Γ₀.thaw Ω) Ω Ω' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  cases h with
  | cur hout => exact Env.VCarryX_m314.of_outFrames hout
  | pin hr hw hnv => exact (Env.vCarryG_pin_m314 hr hw hnv).toX
  | wrap _ hc => exact hc.vCarryX_m314
  | @norm i hn hg =>
      obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
        f', act, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hn
      by_cases hcur : i < Ω.curFrame.bindings.length
      · exact Env.VCarryX_m314.of_outFrames (Env.outFrames_update_of_lt Ω _ _ hcur)
      · exact (Env.NormStepGuarded_m172A.vCarryG_m314 hinv (hg (Nat.le_of_not_lt hcur))).toX
  | deadRight hd hg => exact (hd.vCarryG_m314 hinv hg).toX
  | actWrap hA => exact hA.vCarryX_m314 hwf
  | wrapRt hw => exact hw.wrapCrossHid_m314.vCarryX_m314
  | raise hr => exact hr.vCarryG_m314.toX
  | actWrapDR _ hK => exact hK.vCarryX_m314 hwf
  | wrapLeaf hw => exact hw.wrapCrossHid_m314.vCarryX_m314

/-- **The premise-free reach-tracked carry across one move of the fold pass** (round m314A, R4 of
    `reports/bc3-wI-m311.md`): the move keeps the hidden lifetimes and the anchor pairs
    (`Env.FoldPassStep0`). -/
theorem Env.FoldPassMove.rCarryF_m311 {Γ₀ : LftCtx} {A : Lifetime → Prop} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω Ω')
    (h : Env.FoldPassMove D Δ Γ₀ Ω Ω') (L : Finset Lifetime) :
    Env.RCarryF_m297A D Δ L Γ₀ Ω Γ₀ Ω' :=
  Env.RCarryF_m297A.of_vCarryX_m314 h0.2.2.2.2.1 h0.2.2.2.2.2.1 (h.vCarryX_m314 hinv)
    h0.2.2.2.2.2.2.upConstraints_eq

/-- **The premise-free reach-tracked carry across the states the fold pass reaches** (round
    m314A, R4): induction on `Env.FoldPassReach`, `sim_inv` at every reached state from the
    steps. -/
theorem Env.FoldPassReach.rCarryF_m311 {Γ₀ : LftCtx} {A : Lifetime → Prop} {E Ω₁ : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] E) (h : Env.FoldPassReach D Δ Γ₀ A E Ω₁)
    (L : Finset Lifetime) : Env.RCarryF_m297A D Δ L Γ₀ E Γ₀ Ω₁ := by
  have key : Env.SimInvariant D Δ Γ₀ [] Ω₁ ∧ Env.RCarryF_m297A D Δ L Γ₀ E Γ₀ Ω₁ := by
    induction h with
    | refl => exact ⟨hinv, Env.RCarryF_m297A.refl _ _⟩
    | tail _ hs ih => exact ⟨hs.1.2.1, ih.2.trans (hs.2.rCarryF_m311 ih.1 hs.1 L)⟩
  exact key.2

end BorrowCheck.LLBCA

end
