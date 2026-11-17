module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDRKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RevealCarrySpine

/-!
# The `⊥`-wrap kit below a content container (round m83I, plan R1 of `reports/bc3-wI-m80.md`)

The `⊥`-wrap, container-agnostic twins of the dead-wrap kit (`ExitWrapDRKit.lean`, round m51):
one write of `⊥(some n, τ_b)` over the node `n` at a path `R` of a binding `root`, whatever the
content container above it. The crossing fact is `Call.Value.DWCrossAt_m51A` at `d := ⊥(…)`,
indexed by depth: the kill-steps read it for the crossed borrows tracked at a depth whose frames
below the current one contain the binding. The covers are `Call.Value.wrapAt_trackedNodes_lsp`
through `Env.RevealPayload.childRewrite`.

The assembly `Call.Env.KillCarry.of_actBotWrap_m83I` is the activated arm of the End exit's
terminal WRAP (`Env.ExitWrapStepAct`): the step's data, the crossing fact for the tracked crossed
borrows (`hnt`: none is crossed, the form ACT-TU gives through
`Env.TrackedActUncrossable_m80I.crossed_untracked_m80I`) and the covers premise `hres` (no live
reservation with a tracked initial lifetime strictly above the wrapped node) give
`Call.Env.KillCarry`; the outer forms by `Call.Env.OuterFormsCarry.outerActWrap_oft`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **A mutable borrow not visible across a `⊥`-insertion at `⟨p, R⟩`** (the `⊥` twin of
    `Call.EnvWrite.deadWrap_back_m51A`, by `Call.EnvWrite.insertBot_back`): one of the source at
    a position of the same binding, not visible, as far out of the current frame, whose folded
    ancestors hiding a lifetime remain, inside a folded value not hiding a lifetime only if the
    source is; its content is the source's or, if `R` crosses it, the source's with the `⊥`
    written below. `R` itself is not visible (`hnvR`). -/
theorem EnvWrite.botWrap_back_m83I {E E' : Env} {p : Nat} {R : PathElems} {root n : Value}
    {τ_b : BC.Ty} (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ (.bot (some n) τ_b) E') (hnvR : ¬ root.VisibleAlong R)
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ E'.VisiblePath q) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      ¬ E.VisiblePath q₀ ∧ (E'.OutsideCurFrame q → E.OutsideCurFrame q₀) ∧
      (∀ a, E.InsideFoldedHiding q₀ a → E'.InsideFoldedHiding q a) ∧
      (∀ a, E'.InsideFoldedNotHiding q a → E.InsideFoldedNotHiding q₀ a) ∧
      (w = w₀ ∨ ∃ R₁ P₂, R = R₁ ++ .deref :: P₂ ∧
        Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ Write w₀ P₂ (.bot (some n) τ_b) w) := by
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hout : ∀ ρ ρ' : Path, ρ'.pos = ρ.pos → E'.OutsideCurFrame ρ → E.OutsideCurFrame ρ' := by
    intro ρ ρ' hp ho
    unfold Env.OutsideCurFrame at ho ⊢
    rw [hlen] at ho
    rw [hp]
    exact ho
  rcases EnvWrite.insertBot_back (.base hl hrn) hw hx with ⟨T', rfl, hx₀, hIFH, hIFNH⟩ |
    ⟨hne, w₀, hx₀, hw₀⟩
  · refine ⟨(⟨p, R⟩ : Path) ++ T', w, hx₀, ?_, hout _ _ rfl, hIFH,
      fun a hi => absurd hi (hIFNH a), .inl rfl⟩
    rintro ⟨x, v, hv, hvis⟩
    change E.bindings[p]? = _ at hv
    have hl' : E.lookup p = some v := by simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (R ++ T') at hvis
    exact hnvR ((Read.visibleAlong_append hrn _).mp hvis).1
  · refine ⟨q, w₀, hx₀, fun hv => hnv ((EnvWrite.visiblePath_iff hw _ hne).mpr hv),
      hout _ _ rfl, fun a hi => (EnvWrite.insideFoldedHiding_iff hw _ hne).mpr hi,
      fun a hi => (EnvWrite.insideFoldedNotHiding_iff hw _ hne).mp hi, ?_⟩
    rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
    · exact .inl rfl
    · obtain ⟨qp, R₁⟩ := q
      have hpos : p = qp := congrArg Path.pos hπ
      subst hpos
      have hR : R = R₁ ++ .deref :: P₂ := congrArg Path.projs hπ
      obtain ⟨hl₀, hr₀⟩ := hx₀
      obtain rfl := Option.some.inj (hl₀.symm.trans hl)
      exact .inr ⟨R₁, P₂, hR, hr₀, hwr⟩

/-- **The clauses below any path after a `⊥`-wrap** (the `⊥` twin of
    `Call.Env.CallerKillStepsBelow.of_deadWrap_m51A`): a borrow crossed by the wrap is retyped by
    the crossing fact at `Θ` (`hcross`), `Θ` below the clauses' context (`hΘ`). -/
theorem Env.CallerKillStepsBelow.of_botWrap_m83I {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {R : PathElems} {root n : Value} {τ_b : BC.Ty}
    {Θ : BC.LftCtx} (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ (.bot (some n) τ_b) E') (hnvR : ¬ root.VisibleAlong R)
    (hcross : Value.DWCrossAt_m51A D Δ (fun α₀ _ => α₀ ∈ F) Θ root R (.bot (some n) τ_b))
    (hΘ : BC.Ctx.Le Θ (Γ.extend X [])) (π : Path) :
    Env.CallerKillStepsBelow D Δ Γ F X E' π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF hfr hfold
  obtain ⟨q₀, w₀, hx₀, hnv₀, hout₀, hIFH, hIFNH, hcase⟩ :=
    EnvWrite.botWrap_back_m83I hl hrn hw hnvR hx hnv
  obtain ⟨hlive, hkill⟩ := hpre q₀ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  have htr : ∀ G : BC.LftCtx, BC.Ctx.Le Θ G → HasType D Δ G ∅ w₀ τ_p → HasType D Δ G ∅ w τ_p := by
    rcases hcase with rfl | ⟨R₁, P₂, hR, hr₁, hw₁⟩
    · exact fun _ _ h => h
    · exact hcross R₁ P₂ ℓ α₀ α τ_p_0 τ_p w₀ w hR hr₁ hw₁ hF
  exact ⟨fun hc => htr _ hΘ (hlive (hc.imp_right (hIFNH α₀))),
    fun ha => htr _ (hΘ.trans (BC.Ctx.Le.kill_self _ _)) (hkill ha)⟩

/-- **The outer-view clauses below any path after a `⊥`-wrap** (the `⊥` twin of
    `Call.Env.CallerKillStepsVBelow.of_deadWrap_m51A`), the crossing fact at `Θc` below `Θ`. -/
theorem Env.CallerKillStepsVBelow.of_botWrap_m83I {Pr : Lifetime → Lifetime → Prop}
    {Θ Θc : BC.LftCtx} {E E' : Env} {p : Nat} {R : PathElems} {root n : Value} {τ_b : BC.Ty}
    (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ (.bot (some n) τ_b) E') (hnvR : ¬ root.VisibleAlong R)
    (hcross : Value.DWCrossAt_m51A D Δ (fun α₀ α => ∃ a, α = some a ∧ Pr α₀ a) Θc root R
      (.bot (some n) τ_b))
    (hΘ : BC.Ctx.Le Θc Θ) (π : Path) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnv hout hP
  obtain ⟨q₀, w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ :=
    EnvWrite.botWrap_back_m83I hl hrn hw hnvR hx hnv
  have h₀ := hpre q₀ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨R₁, P₂, hR, hr₁, hw₁⟩
  · exact h₀
  · exact hcross R₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w₀ w hR hr₁ hw₁
      ⟨a, rfl, hP⟩ _ (hΘ.trans (BC.Ctx.Le.kill_self _ _)) h₀

/-- **The kill-steps carry across an outer `⊥`-wrap** (the `⊥` twin of
    `Call.Env.KillStepsCarry.of_deadWrap_m51A`, the crossing fact indexed by depth): the binding
    keeps its BC view (`hto`), so `Env.KillStepsCarry.one_write` at the binding reduces the carry
    to the clauses below it, `Env.CallerKillStepsBelow.of_botWrap_m83I` at each depth whose
    frames below the current one contain the binding, where the crossing fact is read for the
    borrows tracked there (`α₀ ∈ L k \ Φ k`). -/
theorem Env.KillStepsCarry.of_botWrap_m83I {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root n out : Value} {τ_b : BC.Ty}
    (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R (.bot (some n) τ_b) out) (hE : Ω' = Ω.update p out)
    (hto : out.toBC = root.toBC)
    (hnvR : ¬ root.VisibleAlong R) (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossAt_m51A D Δ (fun α₀ _ => α₀ ∈ L k' ∧ α₀ ∉ Φ k') Θ root R (.bot (some n) τ_b))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarry.one_write (π := ⟨p, []⟩) (.base hl (.base rfl rfl))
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
        exact Env.CallerKillStepsBelow.of_botWrap_m83I hk'.toRun hl' hrn hw' hnvR
          ((hcross k' hoff).mono (fun α₀ _ hF₀ => Finset.mem_sdiff.mp (hF hF₀))
            (BC.Ctx.Le.refl _))
          (hΘ.trans (Env.hctx_thaw_le_run Ξ Ω)) π'

/-- **The outer-view kill-steps carry across an outer `⊥`-wrap** (the `⊥` twin of
    `Call.Env.KillStepsCarryV.of_deadWrap_m51A`, the crossing fact indexed by depth, read for the
    pairs `(α₀, a)` with both in `L k` and one of them outside `Φ k`). -/
theorem Env.KillStepsCarryV.of_botWrap_m83I {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root n out : Value} {τ_b : BC.Ty}
    (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R (.bot (some n) τ_b) out) (hE : Ω' = Ω.update p out)
    (hto : out.toBC = root.toBC)
    (hnvR : ¬ root.VisibleAlong R) (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossAt_m51A D Δ
        (fun α₀ α => ∃ a, α = some a ∧ α₀ ∈ L k' ∧ a ∈ L k' ∧ (α₀ ∉ Φ k' ∨ a ∉ Φ k')) Θ root R
        (.bot (some n) τ_b))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := fun k' Z F hZ hF hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write (π := ⟨p, []⟩) k' (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) hE) (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
    (fun π' hp _ _ => ?_) hk'
  obtain ⟨hl', hw'⟩ := EnvWrite.deadWrap_iterate_m51A hl hrn hwr hE k' hp
  by_cases hlt : π'.pos < (Env.outFrames^[k'] Ω).curFrame.bindings.length
  · exact Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
      rw [Env.outOffset_succ_iterate]
      change π'.pos + Env.outOffset k' Ω = p at hp
      omega
    exact Env.CallerKillStepsVBelow.of_botWrap_m83I hk' hl' hrn hw' hnvR
      ((hcross k' hoff).mono
        (fun α₀ α ⟨a, ha, hz, hf, hor⟩ => ⟨a, ha, hZ hz, hF hf, hor⟩) (BC.Ctx.Le.refl _))
      hΘ π'

/-- **The covers across an outer `⊥`-wrap below a content container** (the `⊥` twin of
    `Call.Env.RevealCarry.of_deadWrap_m51A`): the container `K` at `⟨p, Q⟩` (a folded value or an
    activated node) has its child `cK` at `ek` rewritten into `cK'`, the `⊥` written at a
    loan-spine path `P` of `cK` (`Env.RevealPayload.childRewrite`,
    `Call.Value.wrapAt_trackedNodes_lsp`), given that the crossed nodes above the wrapped one have
    no hard initial lifetime tracked at a depth whose frames contain the binding (`hcrossF`). -/
theorem Env.RevealCarry.of_botWrap_m83I {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {K K' cK cK' n : Value} {ek : PathElem}
    {τ_b : BC.Ty}
    (hD : D.WellFormed) (hr : EnvRead Ω ⟨p, Q⟩ K) (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω')
    (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P)
    (hrc : Read cK P n) (hwP : Write cK P (.bot (some n) τ_b) cK')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcrossF : ∀ (k : Nat), Env.outOffset k Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read cK P' y → cK.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L k) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun k _ _ hF hp' _ hr' hw' hp => Env.RevealPayload.envWrite hr' hw'
      fun _ _ hl hrd hwr => hp.childRewrite hl hrd hct hKc hwK hwr
        fun hu hff hob hmb => .inl (Value.wrapAt_trackedNodes_lsp hD hwfv hP hrc hwP
          (fun P' S y hS hSn hy hff' a ha haF =>
            hcrossF k (by have := hp'; simp only at this; omega) P' S y hS hSn hy hff' a ha
              (hF haF)) hu hff hob hmb)

/-- **On a loan spine only a live reservation has a hard initial lifetime**: the nodes a loan
    spine passes strictly above its end are boxes, tuples, mutable borrows, constructed values,
    fake and shared loans, live reservations and conditionals. -/
theorem Value.LoanSpineAlong.hardInitLfts_m83I {v y : Value} :
    ∀ {P' S : PathElems}, v.LoanSpineAlong false (P' ++ S) → S ≠ [] → Read v P' y →
      ∀ a ∈ y.hardInitLfts, ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
        (c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
        (τs : List BC.Ty), y = .resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs ∧
        (a = α₀ ∨ a = β₀) := by
  intro P' S hP hS hy a ha
  have hyS : y.LoanSpineAlong false S :=
    Value.LoanSpineAlong.read_suffix P' hP hy
  obtain ⟨e, S', rfl⟩ : ∃ e S', S = e :: S' := by
    cases S with
    | nil => exact absurd rfl hS
    | cons e S' => exact ⟨e, S', rfl⟩
  cases y with
  | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs =>
      cases res with
      | true =>
          simp only [Value.hardInitLfts, if_true, Finset.mem_insert,
            Finset.mem_singleton] at ha
          exact ⟨ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl, ha⟩
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.LoanSpineAlong] at hyS
  | mutLoan | virtualMutLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.LoanSpineAlong] at hyS
  | _ => simp [Value.hardInitLfts] at ha

/-- **The crossing fact of an activated WRAP** at the path `Q ++ .loan :: P` of the binding: a
    borrow crossed above the activated node `u` keeps a BC content at least as precise (the view
    of `u` does not read its child); one crossed below it, in the content `c` at `P₁`, is retyped
    by `hbelow`. -/
theorem Value.actBotWrap_cross_m83I {Tr : Lifetime → Option Lifetime → Prop} {Θ : BC.LftCtx}
    {root out u c c' n : Value} {Q P : PathElems} {τ_s τ_b : BC.Ty}
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hrc : Read c P n)
    (hwP : Write c P (.bot (some n) τ_b) c')
    (hbelow : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some n) τ_b) w' →
      Tr α₀ α → ∀ G : BC.LftCtx, BC.Ctx.Le Θ G →
        HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p) :
    Value.DWCrossAt_m51A D Δ Tr Θ root (Q ++ .loan :: P) (.bot (some n) τ_b) := by
  obtain ⟨-, -, -, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hbc : ∀ (G : BC.LftCtx) (Α : BC.LftSet),
      BC.Subtype D Δ.toBC G Α (u.actSet c').toBC u.toBC := fun G Α => by
    have he : (u.actSet c').toBC = u.toBC := by
      cases u with
      | activatedResBorrow => simp only [Value.actSet, Value.toBC]
      | activatedResLoan => simp only [Value.actSet, Value.toBC]
      | _ => simp [Value.actStored] at hs
    rw [he]
    exact BC.Subtype.refl' _
  intro R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ htr G hG ht
  rcases List.append_eq_append_iff.mp hR with ⟨a', rfl, hfa⟩ | ⟨c'', rfl, hdc⟩
  · cases a' with
    | nil => simp at hfa
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨u', hu', huP⟩ := Read.split hr₁
        obtain rfl := Read.det hu' hrK
        obtain ⟨c₁, hc₁, hc₁P⟩ := Read.cons_iff.mp huP
        rw [hc, Option.some.injEq] at hc₁
        subst hc₁
        exact hbelow P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hc₁P hw₁ htr G hG ht
  · cases c'' with
    | nil => simp at hdc
    | cons e₁ Z =>
        simp only [List.cons_append, List.cons.injEq] at hdc
        obtain ⟨rfl, rfl⟩ := hdc
        obtain ⟨m, hm, hmR⟩ := Read.split hrK
        obtain rfl := Read.det hm hr₁
        obtain ⟨u₁, hu₁, huR⟩ := Read.cons_iff.mp hmR
        simp only [Value.childAt, Option.some.injEq] at hu₁
        subst hu₁
        obtain ⟨v₁, v₁', hv₁, hw₁', hw₂⟩ := Write.split hw₁
        obtain rfl := Read.det hv₁ huR
        obtain rfl := Write.det hw₁' hwu
        have hsub := Write.subtype_back_le hw₂ huR (hbc G)
        unfold HasType at ht ⊢
        exact (hsub ∅).trans ht

/-- **`Call.Env.KillCarry` across an outer activated `⊥`-wrap** (plan R1 of
    `reports/bc3-wI-m80.md`): the activated node `u` at `Q` of the binding `root` (at `p`) has
    the node `n` at the loan-spine path `P` of its content `c` wrapped as `⊥(some n, τ_b)`. Given
    - `hnt`: **no tracked borrow is crossed** — a mutable borrow of `c` at a strict prefix `P₁`
      of `P` (`P = P₁ ++ .deref :: P₂`) is tracked at no depth `k` whose frames below the current
      one contain the binding (the form `Env.TrackedActUncrossable_m80I.crossed_untracked_m80I`
      gives);
    - `hres`: **no live reservation strictly above `n` on a forgettability-free prefix of `P`
      has a hard initial lifetime tracked (in `L k \ Φ k`) at such a depth** (the covers
      premise, read by `Call.Env.KillCarry`'s covers at the tracked set `L k \ Φ k`; P37 of the
      step only gives "frozen or hidden");
    - `hcrossH`: the step's crossing fact of the dead borrows (`Env.WrapCrossHAtIn`, F-H),
    the kill-steps and outer-view kill-steps by `Call.Env.KillStepsCarry.of_botWrap_m83I` /
    `Call.Env.KillStepsCarryV.of_botWrap_m83I` (their crossing facts: above `u` the BC content is
    kept, below it vacuous by `hnt`), the covers by `Call.Env.RevealCarry.of_botWrap_m83I` (from
    `hres` and `Call.Value.LoanSpineAlong.hardInitLfts_m83I`), the frozen hidden lifetimes by
    `Call.Env.FrzCarry.walk`, the outer forms by `Call.Env.OuterFormsCarry.outerActWrap_oft`. -/
theorem Env.KillCarry.of_actBotWrap_m83I {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω : Env}
    {p : Nat} {Q P : PathElems} {root out u c c' n : Value} {τ_s τ_b : BC.Ty}
    {F₀ : Finset Lifetime}
    (hD : D.WellFormed) (hl : Ω.lookup p = some root) (hrK : Read root Q u)
    (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hwfv : c.WeakWellFormed D Δ)
    (hP : c.LoanSpineAlong false P) (hrc : Read c P n) (hwP : Write c P (.bot (some n) τ_b) c')
    (hh : (Ω.update p out).hidden = Ω.hidden) (ha : (Ω.update p out).anchors = Ω.anchors)
    (hcrossH : LLBCA.Env.WrapCrossHAtIn D Δ Ω c P n τ_b (Env.hctx Ξ.thaw Ω) F₀)
    (hnt : ∀ k, Env.outOffset (k + 1) Ω ≤ p →
      ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
        Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        ¬ ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k))
    (hres : ∀ k, Env.outOffset k Ω ≤ p →
      ∀ (P' S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
        (v : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
        (τs : List BC.Ty), P = P' ++ S → S ≠ [] →
        Read c P' (.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs) → c.ForgetFreeAlong P' →
        α₀ ∉ L k \ Φ k ∧ β₀ ∉ L k \ Φ k) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update p out) := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update p out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  obtain ⟨hrn, hwr, -, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hct : u.IsContentContainer := (Value.actStored_contentContainer hs c').1
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    cases u with
    | activatedResBorrow => simp [Value.VisibleAlong] at hu
    | activatedResLoan => simp [Value.VisibleAlong] at hu
    | _ => simp [Value.actStored] at hs
  have hrE : EnvRead Ω ⟨p, Q⟩ u := .base hl hrK
  have hwE : EnvWrite Ω ⟨p, Q⟩ (u.actSet c') (Ω.update p out) := .base hl hwK rfl
  have hct' : (u.actSet c').IsContentContainer := (Value.actStored_contentContainer hs c').2
  have hcrossK : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossAt_m51A D Δ (fun α₀ _ => α₀ ∈ L k' ∧ α₀ ∉ Φ k') (Env.hctx Ξ.thaw Ω) root
        (Q ++ .loan :: P) (.bot (some n) τ_b) := fun k' hoff =>
    Value.actBotWrap_cross_m83I hrK hwK hs hc hrc hwP
      fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hPe hr₁ _ htr =>
        absurd (.inl htr) (hnt k' hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr₁)
  have hcrossV : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossAt_m51A D Δ
        (fun α₀ α => ∃ a, α = some a ∧ α₀ ∈ L k' ∧ a ∈ L k' ∧ (α₀ ∉ Φ k' ∨ a ∉ Φ k'))
        (Env.hctx Ξ.thaw Ω) root (Q ++ .loan :: P) (.bot (some n) τ_b) := fun k' hoff =>
    Value.actBotWrap_cross_m83I hrK hwK hs hc hrc hwP
      fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ hPe hr₁ _ htr => by
        obtain ⟨a, ha', hα₀, haL, hor⟩ := htr
        refine absurd ?_ (hnt k' hoff P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr₁)
        rcases hor with h₀ | h₁
        · exact .inl ⟨hα₀, h₀⟩
        · exact .inr ⟨a, ha', haL, h₁⟩
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.of_botWrap_m83I hl hrn hwr rfl hto hnvR (hctx Ξ).symm hcrossK
        (BC.Ctx.Le.refl _),
      Env.RevealCarry.of_botWrap_m83I hD hrE hwE hct hc (Value.actStored_write hs c') hwfv hP
        hrc hwP (hctx Ξ.thaw)
        (fun k hk P' S y hS hSn hy hff a ha' haL => by
          obtain ⟨ℓ, α₀, α, τ_p, v, vis, β₀, β, τ_f, τs, rfl, hab⟩ :=
            Value.LoanSpineAlong.hardInitLfts_m83I (hS ▸ hP) hSn hy a ha'
          obtain ⟨h₀, h₁⟩ := hres k hk P' S ℓ α₀ α τ_p v vis β₀ β τ_f τs hS hSn hy hff
          rcases hab with rfl | rfl
          · exact h₀ haL
          · exact h₁ haL),
      Env.FrzCarry.walk hrE hct' hwE (fun q hq => by rw [ha]; exact hq),
      .ofReal (Env.KillStepsCarryV.of_botWrap_m83I hl hrn hwr rfl hto hnvR (hctx Ξ.thaw)
        hcrossV (BC.Ctx.Le.refl _))⟩
    (Env.OuterFormsCarry.outerActWrap_oft hl hrK hwK hs hc hrc hwP hh ha hcrossH)

/-- Proof-only (round m83I; second conjunct dropped in round m94A): **the crossing premise of an
    activated `⊥`-wrap at the binding `p` for the tracked family `(L, Φ)`**: no mutable borrow of
    the content `c` crossed by the wrap (at a strict prefix `P₁` of `P` with
    `P = P₁ ++ .deref :: P₂`) is tracked, at every depth `k` whose frames below the current one
    contain the binding. Round m94A (`reports/bc3-wC-m85.md` (c)): m83I's second conjunct (the
    covers premise: no tracked live reservation strictly above the wrapped node) is gone — the step
    `Env.ExitWrapStepAct` now records in outer frames that no node strictly above the wrapped node
    has a hard initial lifetime at all; as a free hypothesis it was also ranged one depth too far
    (`outOffset k`, the current frame of `outFrames^[k]`). -/
def Env.ActWrapUntracked_m83I (L Φ : Nat → Finset Lifetime) (Ω : Env) (p : Nat) (c : Value)
    (P : PathElems) : Prop :=
  ∀ k, Env.outOffset (k + 1) Ω ≤ p →
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k)

/-- **The activated arm of the End exit's terminal WRAP carries the caller kill-steps, given
    the crossing premises** (plan R1 of `reports/bc3-wI-m80.md`): when the step writes in an outer
    frame, `Call.Env.KillCarry.of_actBotWrap_m83I` with the step's F-H crossing fact
    (`Env.WrapCrossHAtIn`, at `Γ^Ω` thawed) and `hX`, the crossing premises
    `Call.Env.ActWrapUntracked_m83I` at the step's own write data; when it keeps the outer
    frames, `Call.Env.KillCarry.of_outFrames_eq`. The first conjunct of `hX` is what
    `Env.TrackedActUncrossable_m80I.crossed_untracked_m80I` gives under ACT-TU and the clause
    `Env.ActWrapCrossImg_m80I` (plan R2). Round m94A: the covers premise comes from the step's
    outer-frame hard-free clause (no hard initial lifetime strictly above the wrapped node), so
    `hX` is only "no crossed borrow is tracked". -/
theorem _root_.BorrowCheck.LLBCA.Env.ExitWrapStepAct.killCarry_of_cross_m83I {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitWrapStepAct D Δ Γ Ω Ω') (L Φ : Nat → Finset Lifetime)
    (hX : ∀ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u c c' : Value)
      (τ_s : BC.Ty) (P : PathElems) (n : Value) (τ_b : BC.Ty),
      Ω.bindings[i]? = some (.named x, root) → Read root Q u → Write root Q (u.actSet c') out →
      u.actStored = some τ_s → u.childAt .loan = some c → c.LoanSpineAlong false P →
      Read c P n → Write c P (.bot (some n) τ_b) c' → Ω' = Ω.update i out →
      Env.ActWrapUntracked_m83I L Φ Ω i c P) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, -, hh, ha, -⟩ := LLBCA.Env.ExitWrapStep.facts hinv hpre (.inl h)
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · exact Env.KillCarry.of_outFrames_eq hout (fun a ha' => by rw [hh] at ha'; exact ha')
      (fun q hq => by rw [ha]; exact hq)
  have hwf : LLBCA.Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [LLBCA.Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hwP, -, -, -, -, -, -, -, hcH, -, hfree, -, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (LLBCA.Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  have hl : Ω.lookup i = some root := by simp [LLBCA.Env.lookup, hget]
  have hnt := hX i x root out Q u c c' τ_s P n τ_b hget hrK hwK hs hc hP hrc hwP rfl
  /- the covers premise: no live reservation strictly above the wrapped node, by the step's
     outer-frame hard-free clause -/
  have hres : ∀ k, Env.outOffset k Ω ≤ i →
      ∀ (P' S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
        (v : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
        (τs : List BC.Ty), P = P' ++ S → S ≠ [] →
        Read c P' (.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs) → c.ForgetFreeAlong P' →
        α₀ ∉ L k \ Φ k ∧ β₀ ∉ L k \ Φ k := by
    intro k _ P' S ℓ α₀ α τ_p v vis β₀ β τ_f τs hS hSn hy _
    have h₀ := hfree hi P' S _ hS hSn hy
    simp [Value.hardInitLfts] at h₀
  exact Env.KillCarry.of_actBotWrap_m83I hD hl hrK hwK hs hc
    ((Value.actStored_wellFormed hs hc hwfK).weak hD) hP hrc hwP hh ha (hcH hi) hnt hres

end Call

end BorrowCheck.LLBCA

end
