module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormPinD115
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchEndCarry

/-!
# The NORM kit below a content container (round m105A)

`reports/bc3-wA-m105.md`, task 1 (the corrected statements of `reports/bc3-wA-m100.md`
Checkpoint 2). A NORM writes, at a loan-spine path `P` of the child `cK` of a content container
`K` (a folded value's field, or an activated node's content), the mutable borrow
`M' = MB(ℓ, α₀, ∅, τ_p_0, τ_p, w)` over `M = MB(ℓ, α₀, α, τ_p_0, τ_p, w)`: the same children, the
view raised to `∅`. `K`'s BC view is kept, so the borrows above `K` keep their BC contents. The
carry (`Call.Env.KillCarry.of_norm_m105A`) needs, besides the step's data:
- `hfull`: `M`'s own full form (it is a fresh subject: its kill-step clause at the view `∅`
  asks the live form, and its outer form is read when `α₀` is hidden);
- `hfree`: no node strictly above `M` on `P` has a hard initial lifetime (the covers);
- `hkept` (round m133A, design KEEP; formerly `hnt`, "no tracked mutable borrow of `cK` is
  crossed by `P`"): every tracked crossed borrow keeps its typings in the killed contexts of the
  carried context (`Env.ActCrossKeptT_m131A`; the kill-steps and the outer-view kill-steps, read
  through the K-form crossing facts `Call.Value.DWCrossK_m133A`);
- `hcrossH` (`Env.NormCrossHAt_m105A`, defined in `ExitNormPinD115.lean` since round m118A): the crossed borrows of `cK` with a dead view and a hidden
  initial lifetime keep their full form across the raise (the outer forms; the twin of the
  WRAP's `Env.WrapCrossHAtIn`).
The covers across the raise are re-chosen below the raised node (`Value.normAt_trackedNodes_lsp_m105A`:
descending along the loan spine, `Value.forgettable_descend_lsp_m105A`, into `M`'s content), not
transported by a lowering, which a raise is not. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A mutable borrow after a NORM at `⟨p, R⟩`** (the NORM twin of `EnvWrite.insertDW_back`):
    either the normed borrow itself, or one of the source at the same position, visible and out
    of the current frame exactly when the source is, whose folded ancestors hiding a lifetime
    remain, inside a folded value not hiding a lifetime only if the source is; its content is the
    source's or, if `R` crosses it, the source's with the normed borrow written below. -/
theorem EnvWrite.normWrite_back_m105A {E E' : Env} {p : Nat} {R : PathElems} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hl : E.lookup p = some root) (hrn : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite E ⟨p, R⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) E')
    {q : Path} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
    {u : Value} (hx : EnvRead E' q (.mutBorrow ℓ' β₀ β σ_0 σ u)) :
    (q = ⟨p, R⟩ ∧ ℓ' = ℓ ∧ β₀ = α₀ ∧ β = none ∧ σ_0 = τ_p_0 ∧ σ = τ_p ∧ u = w) ∨
    ∃ u₀, EnvRead E q (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧ (E'.VisiblePath q ↔ E.VisiblePath q) ∧
      (E'.OutsideCurFrame q ↔ E.OutsideCurFrame q) ∧
      (∀ a, E.InsideFoldedHiding q a → E'.InsideFoldedHiding q a) ∧
      (∀ a, E'.InsideFoldedNotHiding q a → E.InsideFoldedNotHiding q a) ∧
      (u = u₀ ∨ ∃ R₁ P₂, R = R₁ ++ .deref :: P₂ ∧ q = ⟨p, R₁⟩ ∧
        Read root R₁ (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧
        Write u₀ P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) u) := by
  have hr : EnvRead E ⟨p, R⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrn
  have hs := Value.SameShape.mutBorrowView ℓ α₀ α none τ_p_0 τ_p w
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hout : ∀ ρ : Path, E'.OutsideCurFrame ρ ↔ E.OutsideCurFrame ρ := by
    intro ρ
    unfold Env.OutsideCurFrame
    rw [hlen]
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · have hne : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p, R⟩ : Path) ++ (e :: S) := by
      intro e S hq
      subst hq
      exact hd.1 ⟨rfl, List.prefix_append _ _⟩
    exact .inr ⟨u, hrE, EnvWrite.visiblePath_iff hw q hne, hout q,
      fun a hi => (EnvWrite.insideFoldedHiding_iff hw q hne).mpr hi,
      fun a hi => (EnvWrite.insideFoldedNotHiding_iff hw q hne).mp hi, .inl rfl⟩
  · cases S with
    | nil =>
        have he := Read.det hS (.base rfl rfl)
        simp only [Value.mutBorrow.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        refine .inl ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
        show (⟨p, R ++ []⟩ : Path) = ⟨p, R⟩
        simp
    | cons e S =>
        have hS₀ : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: S)
            (.mutBorrow ℓ' β₀ β σ_0 σ u) := hs.read.mp hS
        exact .inr ⟨u, EnvRead.append hr hS₀, EnvWrite.visiblePath_below hr hw hs e S,
          hout _, fun a hi => (EnvWrite.insideFoldedHiding_below hr hw hs e S).mpr hi,
          fun a hi => EnvWrite.insideFoldedNotHiding_below hr hw hs e S hi, .inl rfl⟩
  · have hqext : ∀ (e : PathElem) (S' : PathElems), q ≠ (⟨p, R⟩ : Path) ++ (e :: S') := by
      intro e S' hq
      have := congrArg (fun π : Path => π.projs.length) hq
      have h2 := congrArg (fun π : Path => π.projs.length) hπ
      change q.projs.length = (R ++ e :: S').length at this
      change R.length = (q.projs ++ S).length at h2
      simp only [List.length_append, List.length_cons] at this h2
      have : S.length ≠ 0 := by simpa using hne
      omega
    cases S with
    | nil => exact absurd rfl hne
    | cons e S =>
        obtain ⟨u₀, rfl, hW, rfl⟩ := Write.cons_inv_mutBorrow hwo
        refine .inr ⟨u₀, hold, EnvWrite.visiblePath_iff hw q hqext, hout q,
          fun a hi => (EnvWrite.insideFoldedHiding_iff hw q hqext).mpr hi,
          fun a hi => (EnvWrite.insideFoldedNotHiding_iff hw q hqext).mp hi, .inr ?_⟩
        obtain ⟨qp, R₁⟩ := q
        have hpos : p = qp := congrArg Path.pos hπ
        subst hpos
        have hR : R = R₁ ++ .deref :: S := congrArg Path.projs hπ
        obtain ⟨hl₀, hr₀⟩ := hold
        obtain rfl := Option.some.inj (hl₀.symm.trans hl)
        exact ⟨R₁, S, hR, rfl, hr₀, hW⟩

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The kill-steps -/

/-- **The clauses below any path after a NORM** (the NORM twin of
    `Call.Env.CallerKillStepsBelow.of_botWrap_m83I`): the normed borrow takes its full form
    (`hfull`; its view is `∅`, so only the live form is asked), a borrow crossed by the NORM is
    retyped by the crossing fact in the killed contexts of `Θ` (`hcross`; round m133A: the K-form,
    `Θ` equivalent to the clauses' context), every other borrow keeps its source clause. -/
theorem Env.CallerKillStepsBelow.of_norm_m105A {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {R : PathElems} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Θ : BC.LftCtx}
    (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hl : E.lookup p = some root) (hrn : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite E ⟨p, R⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) E')
    (hcross : Value.DWCrossK_m133A D Δ (fun b _ => b ∈ F) Θ root R
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hΘ : BC.Ctx.Le Θ (Γ.extend X [])) (hΘ' : BC.Ctx.Le (Γ.extend X []) Θ)
    (hfull : α₀ ∈ F → HasType D Δ (Γ.extend X []) ∅ w τ_p) (π : Path) :
    Env.CallerKillStepsBelow D Δ Γ F X E' π := by
  intro S ℓ' β₀ β σ_0 σ u hx hnv hout hF hfr hfold
  rcases EnvWrite.normWrite_back_m105A hl hrn hw hx with
    ⟨-, -, rfl, rfl, -, rfl, rfl⟩ | ⟨u₀, hx₀, hvis, hout', hIFH, hIFNH, hcase⟩
  · exact ⟨fun _ => hfull hF, fun h => absurd rfl h⟩
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ' β₀ β σ_0 σ u₀ hx₀ (fun h => hnv (hvis.mpr h))
    (hout'.mp hout) hF hfr (hfold.imp_right fun hn hi => hn (hIFH β₀ hi))
  have htr : ∀ b : Option Lifetime, HasType D Δ ((Γ.extend X []).killOpt b) ∅ u₀ σ →
      HasType D Δ ((Γ.extend X []).killOpt b) ∅ u σ := by
    rcases hcase with rfl | ⟨R₁, P₂, hR, -, hr₁, hw₁⟩
    · exact fun _ h => h
    · exact HasType.keepK_m133A hΘ hΘ' (hcross R₁ P₂ ℓ' β₀ β σ_0 σ u₀ u hR hr₁ hw₁ hF)
  exact ⟨fun hc => htr none (hlive (hc.imp_right (hIFNH β₀))),
    fun ha => htr (some β₀) (hkill ha)⟩

/-- **The outer-view clauses below any path after a NORM** (the NORM twin of
    `Call.Env.CallerKillStepsVBelow.of_botWrap_m83I`): the normed borrow has the view `∅`, so it
    is no subject; a crossed borrow is retyped by the crossing fact in the killed contexts of `Θ`
    (round m133A: the K-form). -/
theorem Env.CallerKillStepsVBelow.of_norm_m105A {Pr : Lifetime → Lifetime → Prop}
    {Θ : BC.LftCtx} {E E' : Env} {p : Nat} {R : PathElems} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hl : E.lookup p = some root) (hrn : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite E ⟨p, R⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) E')
    (hcross : Value.DWCrossK_m133A D Δ (fun b β => ∃ a, β = some a ∧ Pr b a) Θ root R
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (π : Path) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' π := by
  intro S ℓ' b a σ_0 σ u hx hnv hout hP
  rcases EnvWrite.normWrite_back_m105A hl hrn hw hx with
    ⟨-, -, -, hnone, -⟩ | ⟨u₀, hx₀, hvis, hout', -, -, hcase⟩
  · cases hnone
  have h₀ := hpre _ ℓ' b a σ_0 σ u₀ hx₀ (fun h => hnv (hvis.mpr h)) (hout'.mp hout) hP
  rcases hcase with rfl | ⟨R₁, P₂, hR, -, hr₁, hw₁⟩
  · exact h₀
  · exact hcross R₁ P₂ ℓ' b (some a) σ_0 σ u₀ u hR hr₁ hw₁ ⟨a, rfl, hP⟩ (some a) h₀

/-- **The kill-steps carry across an outer NORM** (the NORM twin of
    `Call.Env.KillStepsCarry.of_botWrap_m83I`): the binding keeps its BC view (`hto`), so
    `Env.KillStepsCarry.one_write` at the binding reduces the carry to the clauses below it,
    `Call.Env.CallerKillStepsBelow.of_norm_m105A` at each depth whose frames below the current one
    contain the binding; the normed borrow's live form is `hfull`. -/
theorem Env.KillStepsCarry.of_norm_m105A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root out : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hl : Ω.lookup p = some root) (hrn : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwr : Write root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out) (hE : Ω' = Ω.update p out)
    (hto : out.toBC = root.toBC) (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossK_m133A D Δ (fun b _ => b ∈ L k' ∧ b ∉ Φ k') (Env.hctx Ξ.thaw Ω) root R
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hfull : HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ w τ_p) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write (hvw := .inr hto) (π := ⟨p, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) hE) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) hK
    fun k' F hF hk' π' hp _ => by
      obtain ⟨hl', hw'⟩ := EnvWrite.deadWrap_iterate_m51A hl hrn hwr hE k' hp
      by_cases hlt : π'.pos < (Env.outFrames^[k'] Ω).curFrame.bindings.length
      · exact Env.CallerKillStepsBelow.of_lt_curFrame
          (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
      · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          change π'.pos + Env.outOffset k' Ω = p at hp
          omega
        exact Env.CallerKillStepsBelow.of_norm_m105A hk'.toRun hl' hrn hw'
          (fun R₁ P₂ ℓ' b β σ_0 σ u u' hR hr₁ hw₁ hF₀ =>
            hcross k' hoff R₁ P₂ ℓ' b β σ_0 σ u u' hR hr₁ hw₁ (Finset.mem_sdiff.mp (hF hF₀)))
          (Env.hctx_thaw_le_run Ξ Ω) (Env.hctx_run_le_thaw rfl)
          (fun _ => HasType.mono (Env.hctx_thaw_le_run Ξ Ω) hfull) π'

/-- **The outer-view kill-steps carry across an outer NORM** (the NORM twin of
    `Call.Env.KillStepsCarryV.of_botWrap_m83I`). -/
theorem Env.KillStepsCarryV.of_norm_m105A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root out : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hl : Ω.lookup p = some root) (hrn : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwr : Write root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out) (hE : Ω' = Ω.update p out)
    (hto : out.toBC = root.toBC) (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossK_m133A D Δ
        (fun b β => ∃ a, β = some a ∧ ((b ∈ L k' ∧ b ∉ Φ k') ∨ (a ∈ L k' ∧ a ∉ Φ k')))
        (Env.hctx Ξ.thaw Ω) root R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarryV.of_tracked_m290B fun k' Pr hPr hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write (π := ⟨p, []⟩) k' (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) hE) (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
    (.inr hto) (fun π' hp _ _ => ?_) hk'
  obtain ⟨hl', hw'⟩ := EnvWrite.deadWrap_iterate_m51A hl hrn hwr hE k' hp
  by_cases hlt : π'.pos < (Env.outFrames^[k'] Ω).curFrame.bindings.length
  · exact Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
      rw [Env.outOffset_succ_iterate]
      change π'.pos + Env.outOffset k' Ω = p at hp
      omega
    exact Env.CallerKillStepsVBelow.of_norm_m105A hk' hl' hrn hw'
      (fun R₁ P₂ ℓ' b β σ_0 σ u u' hR hr₁ hw₁ ⟨a, ha, hpr⟩ =>
        hcross k' hoff R₁ P₂ ℓ' b β σ_0 σ u u' hR hr₁ hw₁ ⟨a, ha, hPr b a hpr⟩) π'

/-- **The crossing fact of a write below a content container**: a mutable borrow crossed above
    the container `K` (at `Q`) keeps a BC content at least as precise (`K`'s BC view does not read
    its child, `Write.toBC_container`); one crossed below it, in the child `cK` at `P₁`, is
    retyped by `hbelow`. The container-agnostic twin of `Call.Value.actBotWrap_cross_m83I`. -/
theorem Value.containerCross_m105A {Tr : Lifetime → Option Lifetime → Prop} {Θ : BC.LftCtx}
    {root K K' cK cK' nv : Value} {Q P : PathElems} {ek : PathElem}
    (hrK : Read root Q K) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hwP : Write cK P nv cK')
    (hbelow : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read cK P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ nv w' →
      Tr α₀ α → ∀ G : BC.LftCtx, BC.Ctx.Le Θ G →
        HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Value.DWCrossAt_m51A D Δ Tr Θ root (Q ++ ek :: P) nv := by
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hbc : K'.toBC = K.toBC := Write.toBC_container hct hwK
  have hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rintro ℓ α₀ α τ_p_0 τ_p w rfl
    simp [Value.IsContentContainer] at hct
  intro R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ htr G hG ht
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
        exact hbelow P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hc₁P hw₁ htr G hG ht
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

/-- **The K-form of `Call.Value.containerCross_m105A`** (round m133A, design KEEP): the crossing
    fact in the killed contexts of `Θ`, a borrow crossed below the container retyped by `hbelow`
    read at its current before and after the write (the form `Env.ActCrossKeptT_m131A` gives). -/
theorem Value.containerCrossK_m133A {Tr : Lifetime → Option Lifetime → Prop} {Θ : BC.LftCtx}
    {root K K' cK cK' nv : Value} {Q P : PathElems} {ek : PathElem}
    (hrK : Read root Q K) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hwP : Write cK P nv cK')
    (hbelow : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read cK P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Read cK' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      Tr α₀ α → ∀ b : Option Lifetime,
        HasType D Δ (Θ.killOpt b) ∅ w τ_p → HasType D Δ (Θ.killOpt b) ∅ w' τ_p) :
    Value.DWCrossK_m133A D Δ Tr Θ root (Q ++ ek :: P) nv := by
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hbc : K'.toBC = K.toBC := Write.toBC_container hct hwK
  have hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    rintro ℓ α₀ α τ_p_0 τ_p w rfl
    simp [Value.IsContentContainer] at hct
  intro R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ htr b ht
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
        exact hbelow P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hc₁P
          (Read.write_cross_m133A hc₁P hwP' hw₁) htr b ht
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

/-! ### The covers -/

/-- **Forgettability descends along a loan spine** (the endpoint twin of
    `Call.Value.forgettable_branch_lsp`): below a forgettable value, the node at the end of a
    loan-spine path is forgettable, by `BC.Forgettable.descend` through boxes, tuples, mutable
    borrows and constructed values, and `BC.Forgettable.forgetHead` through the value-level loans
    and conditionals. -/
theorem Value.forgettable_descend_lsp_m105A {G : BC.LftCtx} (hD : D.WellFormed) :
    ∀ (P : PathElems) {v n : Value} {Α : BC.LftSet} {inside : Bool},
      v.LoanSpineAlong false P → v.WeakWellFormed D Δ → Read v P n →
      BC.Forgettable D Δ.toBC G Α inside v.toBC →
      ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' n.toBC
  | [], v, n, Α, inside, _, _, hr, hf => by
      cases Read.det hr (.base rfl rfl)
      exact ⟨Α, inside, hf⟩
  | e :: P, v, n, Α, inside, hP, hwf, hr, hf => by
      obtain ⟨c, hc, hcP⟩ := Read.cons_iff.mp hr
      have hwfc : c.WeakWellFormed D Δ := hwf.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      have hwfB := hwf.toBCWF
      cases v with
      | box v₁ =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD (.box .nil) hwfB hf
              exact Value.forgettable_descend_lsp_m105A hD P hP hwfc hcP hf₁
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong] at hP
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD (.mutBorrow .nil) hwfB hf
              exact Value.forgettable_descend_lsp_m105A hD P hP hwfc hcP hf₁
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong] at hP
      | tuple vs =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              obtain ⟨x, hx, hPx⟩ := hP
              obtain rfl : x = c := Option.some.inj (hx.symm.trans hc)
              simp only [Value.toBC] at hf hwfB
              obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD
                (.tuple (List.mem_map.mpr ⟨x, List.mem_of_getElem? hc, rfl⟩) .nil) hwfB hf
              exact Value.forgettable_descend_lsp_m105A hD P hPx hwfc hcP hf₁
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.LoanSpineAlong] at hP
      | adt T n' cons αs τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.LoanSpineAlong] at hP
          | true =>
              cases e with
              | field i =>
                  simp only [Value.childAt] at hc
                  obtain ⟨x, hx, hPx⟩ := hP
                  obtain rfl : x = c := Option.some.inj (hx.symm.trans hc)
                  simp only [Value.toBC] at hf hwfB
                  obtain ⟨Α₁, in₁, hf₁⟩ := BC.Forgettable.descend hD
                    (.cons (List.mem_map.mpr ⟨x, List.mem_of_getElem? hc, rfl⟩) .nil) hwfB hf
                  exact Value.forgettable_descend_lsp_m105A hD P hPx hwfc hcP hf₁
              | var | deref | loan | cycle | bot | ifThenElse =>
                  simp [Value.LoanSpineAlong] at hP
      | variants T n τs vs V =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              obtain ⟨x, hx, hPx⟩ := hP
              obtain rfl : x = c := Option.some.inj (hx.symm.trans hc)
              obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hwf
              have hnV : n < V.length := by
                obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ :=
                  BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
                obtain rfl := hd.unique hd'
                rw [List.length_set] at hlenV
                omega
              simp only [Value.toBC] at hf hwfB
              exact Value.forgettable_descend_lsp_m105A hD P hPx hwfc hcP
                (BC.Forgettable.variants_fields hD hwfB hf _ (List.mem_set hnV _) _
                  (List.mem_map.mpr ⟨x, List.mem_of_getElem? hc, rfl⟩))
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.LoanSpineAlong] at hP
      | fakeMutLoan γ v₁ =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC] at hf hwfB
              obtain ⟨-, hf₁, -⟩ := hf.forgetHead hD hwfB
              exact Value.forgettable_descend_lsp_m105A hD P hP hwfc hcP hf₁
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong] at hP
      | shrLoan vis ℓ γ v₁ =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hf₁ : ∃ (Α₁ : BC.LftSet) (in₁ : Bool),
                  BC.Forgettable D Δ.toBC G Α₁ in₁ v₁.toBC := by
                cases vis with
                | true =>
                    simp only [Value.toBC] at hf hwfB
                    obtain ⟨-, hf₁, -⟩ := hf.forgetHead hD hwfB
                    exact ⟨_, _, hf₁⟩
                | false =>
                    simp only [Value.toBC] at hf
                    exact ⟨_, _, hf⟩
              obtain ⟨Α₁, in₁, hf₁⟩ := hf₁
              exact Value.forgettable_descend_lsp_m105A hD P hP hwfc hcP hf₁
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong] at hP
      | resLoan res ℓ α₀ α τ_p c₀ vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.LoanSpineAlong] at hP
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  simp only [Value.toBC] at hf hwfB
                  obtain ⟨⟨-, hf₁⟩, -⟩ := hf.forgetHead hD hwfB
                  exact Value.forgettable_descend_lsp_m105A hD P hP hwfc hcP hf₁
              | var | deref | cycle | bot | field | ifThenElse =>
                  simp [Value.LoanSpineAlong] at hP
      | ifThenElse s b v₁ τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hf₁ : ∃ (Α₁ : BC.LftSet) (in₁ : Bool),
                  BC.Forgettable D Δ.toBC G Α₁ in₁ v₁.toBC := by
                cases b with
                | true =>
                    simp only [Value.toBC, if_true] at hf hwfB
                    exact ⟨_, _, (hf.forgetHead hD hwfB).1⟩
                | false =>
                    simp only [Value.toBC, Bool.false_eq_true, if_false] at hf hwfB
                    exact ⟨_, _, (hf.forgetHead hD hwfB).2⟩
              obtain ⟨Α₁, in₁, hf₁⟩ := hf₁
              exact Value.forgettable_descend_lsp_m105A hD P hP hwfc hcP hf₁
          | var | deref | loan | cycle | bot | field => simp [Value.LoanSpineAlong] at hP
      | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
      | activatedResLoan | cyclicResLoan | cyclicResBorrow | bot | fnPtr =>
          cases e with
          | _ => simp [Value.LoanSpineAlong] at hP

/-- The forgettability sources and the children of a mutable borrow do not read its view. -/
theorem Value.ForgetFreeAlong.mutBorrowView_m105A {ℓ : LoanId} {α₀ : Lifetime}
    {α β : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {S : PathElems}
    (h : (Value.mutBorrow ℓ α₀ β τ_p_0 τ_p w).ForgetFreeAlong S) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ForgetFreeAlong S := by
  cases S with
  | nil => trivial
  | cons e S =>
      obtain ⟨-, h₂⟩ := h
      exact ⟨by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl,
        fun c hc => h₂ c (by rw [← hc]; exact Value.childAt_mutBorrow_view e)⟩

/-- **The tracked nodes after a NORM along a loan spine, and their covers** (the NORM twin of
    `Call.Value.wrapAt_trackedNodes_lsp`): `M` at `P` in `f` is normed (`MB … α … ↦ MB … ∅ …`).
    A tracked node of the result is a node of the source at the same path (it is not `M`, not
    strictly above `M` by `hcrossF`); a cover of it off `P` is kept, one strictly above the branch
    point is re-chosen at the branch (`Call.Value.forgettable_branch_lsp`), and one at or above `M`
    of a node below `M` is re-chosen at `M`'s content (`Value.forgettable_descend_lsp_m105A`,
    then `BC.Forgettable.descend` through the borrow), which the NORM keeps. -/
theorem Value.normAt_trackedNodes_lsp_m105A {G : BC.LftCtx} {F : Finset Lifetime} {f f' : Value}
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ)
    (hP : f.LoanSpineAlong false P) (hrc : Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write f P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f')
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC := by
  intro T' u hu hff hob hmb
  have hs := Value.SameShape.mutBorrowView ℓ α₀ α none τ_p_0 τ_p w
  /- the cover at `M`'s content, from a forgettable node at or above `M` on `P` -/
  have hatM : ∀ (R₁ : PathElems) (x : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: P →
      Read f R₁ x → BC.Forgettable D Δ.toBC G Α inside x.toBC →
      ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w.toBC := by
    intro R₁ x Α inside hR hx hf
    obtain ⟨Pr, rfl⟩ := hR
    obtain ⟨m, hm, hmP⟩ := Read.split hrc
    obtain rfl := Read.det hm hx
    obtain ⟨Α₁, in₁, hfM⟩ := Value.forgettable_descend_lsp_m105A hD Pr
      (Value.LoanSpineAlong.read_suffix R₁ hP hx) (hwfv.read hx) hmP hf
    have hwfM := (hwfv.read hrc).toBCWF
    simp only [Value.toBC] at hfM hwfM
    obtain ⟨Α₂, in₂, hf₂⟩ := BC.Forgettable.descend hD (.mutBorrow .nil) hwfM hfM
    exact ⟨Α₂, in₂, hf₂⟩
  rcases Write.read_cases hwP hu with ⟨hdis, hs₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hPS, hSne, old, hold, hwo⟩
  · /- off the normed path -/
    obtain ⟨hPT, hTP⟩ := hdis
    have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e S h' => hPT ⟨e :: S, h'.symm⟩) hff
    refine ⟨hs₀, hffs, ?_⟩
    intro R₁ x Α inside hR hx hf
    by_cases hRP : R₁ <+: P
    · obtain ⟨Pr, rfl⟩ := hRP
      obtain ⟨Tr, rfl⟩ := hR
      obtain ⟨x₀, x₀', hx₀, hwT, hwR⟩ := Write.split hwP
      obtain rfl := Read.det hx₀ hx
      obtain ⟨m, hm, hmT⟩ := Read.split hs₀
      obtain rfl := Read.det hm hx
      obtain ⟨R, x', -, hRT, -, hr', hcov⟩ := Value.forgettable_branch_lsp hD Pr
        (Value.LoanSpineAlong.read_suffix R₁ hP hx) (hwfv.read hx) hwT hmT
        (fun h' => hPT ((List.prefix_append_right_inj R₁).mpr h'))
        (fun h' => hTP ((List.prefix_append_right_inj R₁).mpr h')) hf
      exact ⟨R₁ ++ R, x', List.prefix_append _ _, (List.prefix_append_right_inj R₁).mpr hRT,
        hwR.readback.append hr', hcov⟩
    · have hPR : ¬ P <+: R₁ := fun h' => hPT (h'.trans hR)
      exact ⟨R₁, x, List.prefix_refl _, hR, (Write.read_disjoint_value hwP ⟨hPR, hRP⟩).mpr hx,
        Α, inside, hf⟩
  · /- at or below the normed borrow -/
    cases S with
    | nil =>
        exact absurd (Read.det hS (.base rfl rfl)) (hmb _ _ _ _ _ _)
    | cons e S =>
        have hS₀ : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: S) u := hs.read.mp hS
        have he : e = .deref := by
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hS₀
          cases e with
          | deref => rfl
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
        subst he
        have hffP : f.ForgetFreeAlong P :=
          Write.forgetFreeAlong_back_above hwP (fun e S' h' => by
            have := congrArg List.length h'
            simp at this) (Value.ForgetFreeAlong.of_append hff)
        have hffS : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ForgetFreeAlong (.deref :: S) :=
          Value.ForgetFreeAlong.mutBorrowView_m105A
            (Value.forgetFreeAlong_append_read hff hwP.readback)
        have hrw' : Read f' (P ++ [.deref]) w :=
          hwP.readback.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
        refine ⟨hrc.append hS₀, Value.ForgetFreeAlong.append hffP fun x hx => by
          obtain rfl := Read.det hx hrc
          exact hffS, ?_⟩
        intro R₁ x Α inside hR hx hf
        rcases List.prefix_or_prefix_of_prefix hR (List.prefix_append P (.deref :: S)) with
          hRP | hPR
        · /- the cover is at or above `M`: re-chosen at `M`'s content -/
          obtain ⟨Α', in', hfw⟩ := hatM R₁ x Α inside hRP hx hf
          exact ⟨P ++ [.deref], w, hRP.trans (List.prefix_append _ _),
            (List.prefix_append_right_inj P).mpr (List.cons_prefix_cons.mpr
              ⟨rfl, List.nil_prefix⟩), hrw', Α', in', hfw⟩
        · obtain ⟨S₁, rfl⟩ := hPR
          cases S₁ with
          | nil =>
              obtain ⟨Α', in', hfw⟩ := hatM (P ++ []) x Α inside (by simp) hx hf
              exact ⟨P ++ [.deref], w, by simp,
                (List.prefix_append_right_inj P).mpr (List.cons_prefix_cons.mpr
                  ⟨rfl, List.nil_prefix⟩), hrw', Α', in', hfw⟩
          | cons e₁ S₂ =>
              obtain ⟨m, hm, hmS⟩ := Read.split hx
              obtain rfl := Read.det hm hrc
              exact ⟨P ++ e₁ :: S₂, x, List.prefix_refl _, hR,
                hwP.readback.append (hs.read.mpr hmS), Α, inside, hf⟩
  · /- strictly above the normed borrow: no tracked hard initial lifetime -/
    exfalso
    obtain ⟨a, ha, haF⟩ := hob
    obtain ⟨e, S', rfl⟩ : ∃ e S', S = e :: S' := by
      cases S with
      | nil => exact absurd rfl hSne
      | cons e S' => exact ⟨e, S', rfl⟩
    have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e₁ S₁ h' => by
        have h1 := congrArg List.length h'
        have h2 := congrArg List.length hPS
        simp only [List.length_append, List.length_cons] at h1 h2
        omega) hff
    rw [Write.hardInitLfts_cons hwo] at ha
    exact hcrossF T' (e :: S') old hPS (List.cons_ne_nil _ _) hold hffs a ha haF

/-- **The covers across an outer NORM below a content container** (the NORM twin of
    `Call.Env.RevealCarry.of_botWrap_m83I`): the container `K` at `⟨p, Q⟩` has its child `cK` at
    `ek` rewritten into `cK'`, `M` normed at a loan-spine path `P` of `cK`
    (`Env.RevealPayload.childRewrite`, `Call.Value.normAt_trackedNodes_lsp_m105A`), given that no
    node strictly above `M` on `P` has a hard initial lifetime (`hfree`). -/
theorem Env.RevealCarry.of_norm_m105A {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {K K' cK cK' : Value} {ek : PathElem}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hD : D.WellFormed) (hr : EnvRead Ω ⟨p, Q⟩ K) (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω')
    (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P)
    (hrc : Read cK P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write cK P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) cK')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hfree : ∀ (P' S : PathElems) (y : Value), P = P' ++ S → S ≠ [] → Read cK P' y →
      y.hardInitLfts = ∅) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun _ _ _ _ _ _ hr' hw' hp => Env.RevealPayload.envWrite hr' hw'
      fun _ _ hl hrd hwr => hp.childRewrite hl hrd hct hKc hwK hwr
        fun hu hff hob hmb => .inl (Value.normAt_trackedNodes_lsp_m105A hD hwfv hP hrc hwP
          (fun P' S y hS hSn hy _ a ha _ => by
            rw [hfree P' S y hS hSn hy] at ha
            exact absurd ha (Finset.notMem_empty a)) hu hff hob hmb)

/-! ### The outer forms -/

/-- **An outer NORM keeps the outer forms** (the NORM twin of
    `Call.Env.OuterFormsCarry.outerActWrap_oft`): the normed borrow, now of view `∅`, is a fresh
    subject, with its full form (`hfull`); a subject crossed by the NORM below the container is
    retyped by the crossing fact `hcrossH`; one crossed above it keeps its BC content, the
    container's view being independent of its child; every other subject is the source's. -/
theorem Env.OuterFormsCarry.of_norm_m105A {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {root out K K' cK cK' : Value} {Q P : PathElems} {ek : PathElem}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hl : Ω.lookup p = some root) (hrK : Read root Q K) (hct : K.IsContentContainer)
    (hKc : K.childAt ek = some cK) (hrc : Read cK P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write cK P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) cK') (hwK : Write K [ek] cK' K')
    (hwo : Write root Q K' out)
    (hh : (Ω.update p out).hidden = Ω.hidden) (hanc : (Ω.update p out).anchors = Ω.anchors)
    (hfull : HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ w τ_p)
    (hcrossH : LLBCA.Env.NormCrossHAt_m105A D Δ Ω cK P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      (Env.hctx Ξ.thaw Ω)) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ (Ω.update p out) := by
  have hctx : Env.hctx Ξ.thaw (Ω.update p out) = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [hanc])
  have hwKP : Write K (ek :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hrAll : Read root (Q ++ ek :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwAll : Write root (Q ++ ek :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out :=
    Write.append hrK hwKP hwo
  have hwW : EnvWrite Ω ⟨p, Q ++ ek :: P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      (Ω.update p out) := .base hl hwAll rfl
  have hrE : EnvRead Ω ⟨p, Q⟩ K := .base hl hrK
  have hbc : K'.toBC = K.toBC := Write.toBC_container hct hwK
  have hnmb : ∀ ℓ' β₀ β σ_0 σ u, K ≠ .mutBorrow ℓ' β₀ β σ_0 σ u := by
    rintro ℓ' β₀ β σ_0 σ u rfl
    simp [Value.IsContentContainer] at hct
  have hch : ∀ β, Env.chain Ω β = Env.chain (Ω.update p out) β :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [hanc])
  have hchain : ∀ {q q' : Path} {β₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → (Ω.update p out).InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q β₀ → (Ω.update p out).InsideFoldedHidingChain q' β₀ :=
    fun hT hi => Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro k' F _ hf
  rw [hctx]
  have hreach : Ω.reach F ⊆ (Ω.update p out).reach F :=
    Env.reach_mono_of_anchors subset_rfl fun q hq => by rw [hanc]; exact hq
  intro q ℓ' β₀ σ_0 σ u hd hq hex hhid
  have hd₀ : k' + 1 ≤ Ω.frameDepth q.pos := by rwa [hwW.frameDepth_oe2] at hd
  have hhid₀ : β₀ ∈ Ω.hidden := by rwa [hh] at hhid
  rcases EnvWrite.normWrite_back_m105A hl hrAll hwW hq with
    ⟨-, -, -, -, -, rfl, rfl⟩ | ⟨u₀, hx₀, -, -, hIFH, -, hcase⟩
  · exact .inl hfull
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q β₀ := fun hi => hex (hchain hIFH hi)
  refine (hf q ℓ' β₀ σ_0 σ u₀ hd₀ hx₀ hex₀ hhid₀).imp (fun ht => ?_)
    fun hz => Finset.union_subset_union subset_rfl hreach hz
  rcases hcase with rfl | ⟨R₁, P₂, hR, rfl, hr₁, hwr⟩
  · exact ht
  rcases List.append_eq_append_iff.mp hR with ⟨a', rfl, hfa⟩ | ⟨c'', hQ, hdc⟩
  · cases a' with
    | nil => exact absurd (Read.det hr₁ (by simpa using hrK)).symm (hnmb _ _ _ _ _ _)
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨K₀, hK₀, hKr⟩ := Read.split hr₁
        obtain rfl := Read.det hK₀ hrK
        obtain ⟨c₁, hc₁, hc₁P⟩ := Read.cons_iff.mp hKr
        rw [hKc, Option.some.injEq] at hc₁
        subst hc₁
        exact hcrossH P₁ P₂ ℓ' β₀ σ_0 σ u₀ u hP hc₁P hwr hhid₀ ht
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
        obtain ⟨v₁, v₁', hv₁, hw₁, hw₂⟩ := Write.split hwr
        obtain rfl := Read.det hv₁ huR
        obtain rfl := Write.det hw₁ hwKP
        unfold HasType at ht ⊢
        rw [Write.toBC_congr hw₂ huR hbc]
        exact ht

/-! ### The assembly -/

/-- **`Call.Env.KillCarry` across an outer NORM below a content container** (round m105A; the
    NORM twin of `Call.Env.KillCarry.of_actBotWrap_m83I`): the container `K` at `Q` of the binding
    `root` (at `p`) has `M` at the loan-spine path `P` of its child `cK` normed. Given
    - `hfull`: `M`'s full form, in the thawed hidden extension;
    - `hfree`: no node strictly above `M` on `P` has a hard initial lifetime;
    - `hkept` (round m133A, design KEEP; formerly `hnt`, "no tracked mutable borrow of `cK` is
      crossed by `P`"): every tracked mutable borrow of `cK` crossed by `P` keeps its typings in
      every killed context of `Ξ.thaw^Ω`, at every depth whose frames below the current one contain
      the binding (`Env.ActCrossKeptT_m131A`);
    - `hcrossH`: the crossing fact of the crossed dead borrows with a hidden initial lifetime,
    the kill-steps and outer-view kill-steps by `Call.Env.KillStepsCarry.of_norm_m105A` /
    `Call.Env.KillStepsCarryV.of_norm_m105A` (crossing facts: above `K` the BC content is kept,
    below it `hkept`, `Call.Value.containerCrossK_m133A`), the covers by `Call.Env.RevealCarry.of_norm_m105A`, the frozen
    hidden lifetimes by `Call.Env.FrzCarry.walk`, the outer forms by
    `Call.Env.OuterFormsCarry.of_norm_m105A`. -/
theorem Env.KillCarry.of_norm_m105A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω : Env}
    {p : Nat} {Q P : PathElems} {root out K K' cK cK' : Value} {ek : PathElem} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hD : D.WellFormed) (hl : Ω.lookup p = some root) (hrK : Read root Q K)
    (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K')
    (hwo : Write root Q K' out) (hwfv : cK.WeakWellFormed D Δ)
    (hP : cK.LoanSpineAlong false P) (hrc : Read cK P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwP : Write cK P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) cK')
    (hh : (Ω.update p out).hidden = Ω.hidden) (hanc : (Ω.update p out).anchors = Ω.anchors)
    (hfull : HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ w τ_p)
    (hfree : ∀ (P' S : PathElems) (y : Value), P = P' ++ S → S ≠ [] → Read cK P' y →
      y.hardInitLfts = ∅)
    (hkept : ∀ k, Env.outOffset (k + 1) Ω ≤ p →
      LLBCA.Env.ActCrossKeptT_m131A D Δ (Env.hctx Ξ.thaw Ω) (LLBCA.Env.TrackedAt_m133A L Φ k) cK
        cK' P)
    (hcrossH : LLBCA.Env.NormCrossHAt_m105A D Δ Ω cK P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      (Env.hctx Ξ.thaw Ω)) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update p out) := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update p out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [hanc])
  have hwKP : Write K (ek :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hrn : Read root (Q ++ ek :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwr : Write root (Q ++ ek :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out :=
    Write.append hrK hwKP hwo
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  have hrE : EnvRead Ω ⟨p, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨p, Q⟩ K' (Ω.update p out) := .base hl hwo rfl
  have hct' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  have hcrossK : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossK_m133A D Δ (fun b _ => b ∈ L k' ∧ b ∉ Φ k') (Env.hctx Ξ.thaw Ω) root
        (Q ++ ek :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := fun k' hoff =>
    Value.containerCrossK_m133A hrK hct hKc hwK hwP
      fun P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hr₁' htr =>
        hkept k' hoff P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hr₁' (.inl htr)
  have hcrossV : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossK_m133A D Δ
        (fun b β => ∃ a, β = some a ∧ ((b ∈ L k' ∧ b ∉ Φ k') ∨ (a ∈ L k' ∧ a ∉ Φ k')))
        (Env.hctx Ξ.thaw Ω) root (Q ++ ek :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
    fun k' hoff =>
    Value.containerCrossK_m133A hrK hct hKc hwK hwP
      fun P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hr₁' htr => by
        obtain ⟨a, ha', hor⟩ := htr
        exact hkept k' hoff P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hr₁'
          (hor.imp id fun h => ⟨a, ha', h.1, h.2⟩)
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.of_norm_m105A hl hrn hwr rfl hto (hctx Ξ).symm hcrossK hfull,
      Env.RevealCarry.of_norm_m105A hD hrE hwE hct hKc hwK hwfv hP hrc hwP (hctx Ξ.thaw)
        hfree,
      Env.FrzCarry.walk hrE hct' hwE (fun q hq => by rw [hanc]; exact hq),
      .ofReal (Env.KillStepsCarryV.of_norm_m105A hl hrn hwr rfl hto (hctx Ξ.thaw) hcrossV),
      Env.AnchCarryP_m155I.of_update_m167B hl
        (fun _ => Value.AnchRootStep_m167B.mbView hrn hwr (by rw [hto]))
        (fun q hq => by rw [hanc]; exact hq)⟩
    (Env.OuterFormsCarry.of_norm_m105A hl hrK hct hKc hrc hwP hwK hwo hh hanc hfull hcrossH)

end Call

end BorrowCheck.LLBCA

end
