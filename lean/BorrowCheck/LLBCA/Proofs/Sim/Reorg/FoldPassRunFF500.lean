module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWrapRt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepHid119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesWire90

@[expose] public section

/-! # The fold pass under R10.3: the ∅-alternatives as pass steps (round m500A)

Proof-only (`reports/bc3-wA-m500.md`). Every subject of the pass is in the current frame
(`Env.SimInvariant.foldPass_cur_m402A`), so the ∅-alternative of a move — DEAD-RIGHT-F of the first
crossing related at `∅` only by Dead-Right (`Env.DRAtEmptyAt_m500A`) — is a current-frame
DEAD-RIGHT-F (`fold_pass_deadRightF`), which keeps R10.3 (`Env.FoldDeadRightAt.of_deadRightAlongFF_m500A`).
-/

namespace BorrowCheck.LLBCA

/-- PIN, WRAP and NORM keep the reserved loans with a current (moved here from
    `FoldPassRun.lean`, round m500A). -/
theorem Env.RlKept.rl_eq {Ω Ω' : Env} (h : Env.RlKept Ω Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨π, u, u', hr, hw, hs⟩ := h
  have he := EnvWrite.rlTrueCount_add hr hw
  rcases hs with ⟨τ, rfl⟩ | ⟨ℓ, α₀, α, α', τ0, τp, w, rfl, rfl⟩ | ⟨ℓ, α₀, τ0, τp, w, rfl, rfl⟩
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega

/-- **The ∅-alternative as a step of the pass** (round m500A): at a Dead-Right crossing at `∅` in
    a binding of the current frame, DEAD-RIGHT-F of the crossing (`fold_pass_deadRightF`) lowers
    `openMbCount`, keeps `rlTrueCount`, and keeps R10.3. -/
theorem fold_pass_deadRightFF_m500A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω) {i : Nat}
    (hcur : i < Ω.curFrame.bindings.length) (hd : Env.DRAtEmptyAt_m500A D Δ Γ₀ Ω i) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount ∧ Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨o, hdrs, hst⟩ := Env.FoldDeadRightAt.of_deadRightAlongFF_m500A hwf hhw hff hd
  obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
    (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) (hdrs.toStep hcur))
  exact ⟨_, hstep, hlt, hrl, hstep.ff_m500A hst hff⟩

/-- **The pass's WRAP under R10.3, with its ∅-alternative** (round m500A): at a WRAP selection in the
    current frame, the WRAP (`fold_pass_wrap_select_m171C`) when it keeps R10.3, otherwise
    DEAD-RIGHT-F of the crossing related at `∅` only by Dead-Right. Both lower `openMbCount` and keep
    `rlTrueCount`. Member: m498A's counter-shape (`Tests/M498AWrapFFScratch.lean`, regression
    `Tests/M500AWrapAltScratch.lean`). -/
theorem fold_pass_wrapSelFF_m500A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsel : Env.WrapSelect_m171C D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') := by
  obtain ⟨Ω', hstep, hlt, hrk, hffw⟩ := fold_pass_wrap_select_m171C hinv hdvp hget hrr hpa hsel
  by_cases hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω
  · rcases hffw hff with h | hd
    · exact ⟨Ω', hstep, hlt, hrk.rl_eq, fun _ => h⟩
    · obtain ⟨Ω'', hstep', hlt', hrl', hff'⟩ := fold_pass_deadRightFF_m500A hinv hdvp hff hcur hd
      exact ⟨Ω'', hstep', hlt', hrl', fun _ => hff'⟩
  · exact ⟨Ω', hstep, hlt, hrk.rl_eq, fun h => absurd h hff⟩

/-- **The WRAP inside a fold of activated content under R10.3, with its ∅-alternative** (round
    m500A): as `fold_pass_wrapSelFF_m500A`, for `fold_pass_wrap_act_m182B`. -/
theorem fold_pass_wrapActFF_m500A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsel : Env.WrapSelectA_m182B D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') := by
  obtain ⟨Ω', hstep, hlt, hrk, hffw⟩ := fold_pass_wrap_act_m182B hinv hdvp hget hrr hpa hsel
  by_cases hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω
  · rcases hffw hff with h | hd
    · exact ⟨Ω', hstep, hlt, hrk.rl_eq, fun _ => h⟩
    · obtain ⟨Ω'', hstep', hlt', hrl', hff'⟩ := fold_pass_deadRightFF_m500A hinv hdvp hff hcur hd
      exact ⟨Ω'', hstep', hlt', hrl', fun _ => hff'⟩
  · exact ⟨Ω', hstep, hlt, hrk.rl_eq, fun h => absurd h hff⟩

end BorrowCheck.LLBCA

end
