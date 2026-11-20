module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks

/-!
# The same-fold rewrite kit below a content container (round m110A)

`reports/bc3-wA-m110.md`. LOWER (`Env.LowerStepAtDepthF`), P-DEMOTE (`Env.DemoteStepAtDepthF`)
and ActLOWER (`Env.ActLowerStep`) write, at a path `P` of the child `cK` of a content container
`K` (a folded value's field), a node `nv` in place of a node `n` with the same children and the
same fold data (`Value.SameFold`), neither a mutable borrow. `K`'s BC view is kept, so the
borrows above `K` keep their BC contents. The carry (`Call.Env.KillCarry.of_sameFold_m110A`)
needs, besides the write's data:
- `hcross`: every mutable borrow of `cK` crossed by `P` keeps its content typed, in every
  context at least as dead as the thawed hidden extension, across the rewrite below it (the
  kill-steps, the outer-view kill-steps and the outer forms);
- `hkeep`: every node of `cK` at or above `n` on `P` whose BC view is forgettable keeps it so
  across the rewrite below it (the covers);
- the node facts: `nv` crosses a forgettability source wherever `n` does (`hfs`), its hard
  initial lifetimes are among `n`'s (`hhard`), `n` is no mutable borrow.
No node is created, so no fresh subject has to be typed. For LOWER both `hcross` and `hkeep` follow
from the lowering (`nv.toBC ≤ n.toBC` at every context in which the lowered lifetimes are dead,
`Call.Value.lowerHeader_le_m110A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A mutable borrow after a same-fold rewrite at `⟨p, R⟩`** (the twin of
    `EnvWrite.normWrite_back_m105A` for a written node that is no mutable borrow): a borrow of the
    source at the same position, visible only if it is visible after the step, out of the current
    frame exactly when the source is, whose folded ancestors hiding a lifetime remain, inside a
    folded value not hiding a lifetime only if the source is; its content is the source's or, if
    `R` crosses it, the source's with the new node written below. The positions strictly below
    the written node are invisible (`hinv`). -/
theorem EnvWrite.sameFoldWrite_back_m110A {E E' : Env} {p : Nat} {R : PathElems}
    {root n nv : Value} (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ nv E') (hs : n.SameFold nv)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hinv : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong (R ++ e :: S))
    {q : Path} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
    {u : Value} (hx : EnvRead E' q (.mutBorrow ℓ' β₀ β σ_0 σ u)) :
    ∃ u₀, EnvRead E q (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧ (E.VisiblePath q → E'.VisiblePath q) ∧
      (E'.OutsideCurFrame q ↔ E.OutsideCurFrame q) ∧
      (∀ a, E.InsideFoldedHiding q a → E'.InsideFoldedHiding q a) ∧
      (∀ a, E'.InsideFoldedNotHiding q a → E.InsideFoldedNotHiding q a) ∧
      (u = u₀ ∨ ∃ R₁ P₂, R = R₁ ++ .deref :: P₂ ∧ q = ⟨p, R₁⟩ ∧
        Read root R₁ (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧ Write u₀ P₂ nv u) := by
  have hr : EnvRead E ⟨p, R⟩ n := .base hl hrn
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
    exact ⟨u, hrE, (EnvWrite.visiblePath_iff hw q hne).mpr, hout q,
      fun a hi => (EnvWrite.insideFoldedHiding_iff hw q hne).mpr hi,
      fun a hi => (EnvWrite.insideFoldedNotHiding_iff hw q hne).mp hi, .inl rfl⟩
  · cases S with
    | nil =>
        have he := Read.det hS (.base rfl rfl)
        exact absurd he.symm (hnmb _ _ _ _ _ _)
    | cons e S =>
        have hS₀ : Read n (e :: S) (.mutBorrow ℓ' β₀ β σ_0 σ u) := hs.read.mp hS
        refine ⟨u, EnvRead.append hr hS₀, fun hv => ?_, hout _,
          fun a hi => (EnvWrite.insideFoldedHiding_below_sameFold hr hw hs e S).mpr hi,
          fun a hi => EnvWrite.insideFoldedNotHiding_below_sameFold hr hw hs e S hi, .inl rfl⟩
        exfalso
        obtain ⟨x, v, hb, hva⟩ := hv
        change E.bindings[p]? = some (BC.Binder.named x, v) at hb
        have hvr : v = root := by
          have h' : E.lookup p = some v := by simp [Env.lookup, hb]
          exact Option.some.inj (h'.symm.trans hl)
        subst hvr
        exact hinv e S hva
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
        refine ⟨u₀, hold, (EnvWrite.visiblePath_iff hw q hqext).mpr, hout q,
          fun a hi => (EnvWrite.insideFoldedHiding_iff hw q hqext).mpr hi,
          fun a hi => (EnvWrite.insideFoldedNotHiding_iff hw q hqext).mp hi, .inr ?_⟩
        obtain ⟨qp, R₁⟩ := q
        have hpos : p = qp := congrArg Path.pos hπ
        subst hpos
        have hR : R = R₁ ++ .deref :: S := congrArg Path.projs hπ
        obtain ⟨hl₀, hr₀⟩ := hold
        obtain rfl := Option.some.inj (hl₀.symm.trans hl)
        exact ⟨R₁, S, hR, rfl, hr₀, hW⟩

/-- The positions strictly below a child of a content container are invisible. -/
theorem Value.container_below_invisible_m110A {root K : Value} {Q : PathElems} {ek : PathElem}
    (hrK : Read root Q K) (hct : K.IsContentContainer) (P : PathElems) (e : PathElem)
    (S : PathElems) : ¬ root.VisibleAlong ((Q ++ ek :: P) ++ e :: S) := by
  intro hv
  rw [List.append_assoc, List.cons_append] at hv
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hv hrK)
  rw [hct.visibleChildAt_none] at hd
  cases hd

/-- The written path below a child of a content container is invisible. -/
theorem Value.container_path_invisible_m110A {root K : Value} {Q : PathElems} {ek : PathElem}
    (hrK : Read root Q K) (hct : K.IsContentContainer) (P : PathElems) :
    ¬ root.VisibleAlong (Q ++ ek :: P) := by
  intro hv
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hv hrK)
  rw [hct.visibleChildAt_none] at hd
  cases hd

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The kill-steps -/

/-- **The clauses below any path after a same-fold rewrite** (the twin of
    `Call.Env.CallerKillStepsBelow.of_norm_m105A` with no fresh subject): a borrow crossed by the
    rewrite is retyped by the crossing fact at `Θ` (`hcross`), every other borrow keeps its source
    clause. -/
theorem Env.CallerKillStepsBelow.of_sameFold_m110A {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {R : PathElems} {root n nv : Value}
    {Θ : BC.LftCtx} (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ nv E') (hs : n.SameFold nv)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hinv : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong (R ++ e :: S))
    (hcross : Value.DWCrossAt_m51A D Δ (fun b _ => b ∈ F) Θ root R nv)
    (hΘ : BC.Ctx.Le Θ (Γ.extend X [])) (π : Path) :
    Env.CallerKillStepsBelow D Δ Γ F X E' π := by
  intro S ℓ' β₀ β σ_0 σ u hx hnv hout hF hfr hfold
  obtain ⟨u₀, hx₀, hvis, hout', hIFH, hIFNH, hcase⟩ :=
    EnvWrite.sameFoldWrite_back_m110A hl hrn hw hs hnmb hinv hx
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ' β₀ β σ_0 σ u₀ hx₀ (fun h => hnv (hvis h))
    (hout'.mp hout) hF hfr (hfold.imp_right fun hn hi => hn (hIFH β₀ hi))
  have htr : ∀ G : BC.LftCtx, BC.Ctx.Le Θ G → HasType D Δ G ∅ u₀ σ → HasType D Δ G ∅ u σ := by
    rcases hcase with rfl | ⟨R₁, P₂, hR, -, hr₁, hw₁⟩
    · exact fun _ _ h => h
    · exact hcross R₁ P₂ ℓ' β₀ β σ_0 σ u₀ u hR hr₁ hw₁ hF
  exact ⟨fun hc => htr _ hΘ (hlive (hc.imp_right (hIFNH β₀))),
    fun ha => htr _ (hΘ.trans (BC.Ctx.Le.kill_self _ _)) (hkill ha)⟩

/-- **The outer-view clauses below any path after a same-fold rewrite** (the twin of
    `Call.Env.CallerKillStepsVBelow.of_norm_m105A` with no fresh subject). -/
theorem Env.CallerKillStepsVBelow.of_sameFold_m110A {Pr : Lifetime → Lifetime → Prop}
    {Θ Θc : BC.LftCtx} {E E' : Env} {p : Nat} {R : PathElems} {root n nv : Value}
    (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ nv E') (hs : n.SameFold nv)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hinv : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong (R ++ e :: S))
    (hcross : Value.DWCrossAt_m51A D Δ (fun b β => ∃ a, β = some a ∧ Pr b a) Θc root R nv)
    (hΘ : BC.Ctx.Le Θc Θ) (π : Path) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' π := by
  intro S ℓ' b a σ_0 σ u hx hnv hout hP
  obtain ⟨u₀, hx₀, hvis, hout', -, -, hcase⟩ :=
    EnvWrite.sameFoldWrite_back_m110A hl hrn hw hs hnmb hinv hx
  have h₀ := hpre _ ℓ' b a σ_0 σ u₀ hx₀ (fun h => hnv (hvis h)) (hout'.mp hout) hP
  rcases hcase with rfl | ⟨R₁, P₂, hR, -, hr₁, hw₁⟩
  · exact h₀
  · exact hcross R₁ P₂ ℓ' b (some a) σ_0 σ u₀ u hR hr₁ hw₁ ⟨a, rfl, hP⟩ _
      (hΘ.trans (BC.Ctx.Le.kill_self _ _)) h₀

/-- **The kill-steps carry across an outer same-fold rewrite** (the twin of
    `Call.Env.KillStepsCarry.of_norm_m105A` with no fresh subject). -/
theorem Env.KillStepsCarry.of_sameFold_m110A {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root out n nv : Value}
    (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R nv out) (hE : Ω' = Ω.update p out) (hs : n.SameFold nv)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hinv : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong (R ++ e :: S))
    (hto : out.toBC = root.toBC) (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossAt_m51A D Δ (fun b _ => b ∈ L k' ∧ b ∉ Φ k') Θ root R nv)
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
        exact Env.CallerKillStepsBelow.of_sameFold_m110A hk'.toRun hl' hrn hw' hs hnmb hinv
          ((hcross k' hoff).mono (fun b _ hF₀ => Finset.mem_sdiff.mp (hF hF₀))
            (BC.Ctx.Le.refl _))
          (hΘ.trans (Env.hctx_thaw_le_run Ξ Ω)) π'

/-- **The outer-view kill-steps carry across an outer same-fold rewrite** (the twin of
    `Call.Env.KillStepsCarryV.of_norm_m105A`). -/
theorem Env.KillStepsCarryV.of_sameFold_m110A {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root out n nv : Value}
    (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R nv out) (hE : Ω' = Ω.update p out) (hs : n.SameFold nv)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hinv : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong (R ++ e :: S))
    (hto : out.toBC = root.toBC) (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : ∀ k', Env.outOffset (k' + 1) Ω ≤ p →
      Value.DWCrossAt_m51A D Δ
        (fun b β => ∃ a, β = some a ∧ ((b ∈ L k' ∧ b ∉ Φ k') ∨ (a ∈ L k' ∧ a ∉ Φ k'))) Θ root R nv)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' :=
  Env.KillStepsCarryV.of_tracked_m290B fun k' Pr hPr hk' => by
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
    exact Env.CallerKillStepsVBelow.of_sameFold_m110A hk' hl' hrn hw' hs hnmb hinv
      ((hcross k' hoff).mono
        (fun b β ⟨a, ha, hpr⟩ => ⟨a, ha, hPr b a hpr⟩) (BC.Ctx.Le.refl _))
      hΘ π'

/-! ### The covers -/

/-- **`Env.RevealPayload.write` with the forgettability of the ancestors given** (round m110A):
    the same statement, the lowering `nv.toBC ≤ n.toBC` replaced by what the proof reads of it,
    that every node at or above the written path whose BC view is forgettable keeps it so across
    the write below it (`hpre`; `Write.forgettable_pre` from a lowering). -/
theorem Env.RevealPayload.write_pre_m110A {G : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hpre : ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ.toBC G Α inside x.toBC → BC.Forgettable D Δ.toBC G Α inside x'.toBC)
    (hnew : ∀ (x : String) (Q₀ : PathElems) (e : PathElem) (R : PathElems) (y' c' u' : Value),
      (BC.Binder.named x, root') ∈ (Ω.update i root').outFrames.bindings →
      (BC.Binder.named x, root) ∈ Ω.outFrames.bindings →
      root'.VisibleAlong Q₀ → Read root' Q₀ y' → y'.IsContentContainer →
      y'.childAt e = some c' → Read c' R u' → root'.ForgetFreeAlong (Q₀ ++ e :: R) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∈ F) → P <+: Q₀ ++ e :: R →
      (∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC) ∨
      (¬ P <+: Q₀ ∧ ∀ (y c : Value) (RP : PathElems),
        (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → root.VisibleAlong Q₀ →
        Read root Q₀ y → y.IsContentContainer → y.childAt e = some c → Read c RP n →
        root.ForgetFreeAlong (Q₀ ++ e :: RP) → P = Q₀ ++ e :: RP →
        ∃ R₁ R₂ w, RP = R₁ ++ R₂ ∧ Read c R₁ w ∧
          ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC)):
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  -- the tracked nodes at or below the written path
  have hbelow : P <+: Q₀ ++ e :: R → ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro hPZ
    rcases hnew x Q₀ e R y' c' u' hmem hmem₀ hvis hy' hct hyc hu hfree hmb hob hPZ with
      hc | ⟨hnotext, hcovn⟩
    · exact hc
    obtain ⟨S, hZS⟩ := hPZ
    have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
    obtain ⟨y, hy, hct₀⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
      rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S', hZ, -⟩ | ⟨S', -, hS', old, hold, hwo⟩
      · exact ⟨y', hs, hct⟩
      · exact absurd ⟨S', hZ.symm⟩ hnotext
      · cases S' with
        | nil => exact absurd rfl hS'
        | cons e₁ S' => exact ⟨old, hold, (hwo.isContentContainer_cons).mp hct⟩
    have hfreeP : root.ForgetFreeAlong P := by
      have h₁ : root'.ForgetFreeAlong P := by
        have h₂ : root'.ForgetFreeAlong (P ++ S) := by rw [hZS]; exact hfree
        exact h₂.of_append
      exact Write.forgetFreeAlong_back_above hw (fun e' S' h' => by
        have := congrArg List.length h'
        simp at this) h₁
    obtain ⟨RP, hPe, hRS⟩ : ∃ RP, P = Q₀ ++ e :: RP ∧ R = RP ++ S := by
      rcases List.append_eq_append_iff.mp hZS.symm with ⟨a', hQ, hX⟩ | ⟨c'', hQ, hX⟩
      · cases a' with
        | nil =>
            simp only [List.append_nil] at hQ
            exact absurd (hQ ▸ List.prefix_refl Q₀) hnotext
        | cons e' RP =>
            simp only [List.cons_append, List.cons.injEq] at hX
            obtain ⟨rfl, rfl⟩ := hX
            exact ⟨RP, hQ, rfl⟩
      · exact absurd ⟨c'', hQ.symm⟩ hnotext
    subst hPe hRS
    obtain ⟨y₂, hy₂, hrest⟩ := hr.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcn⟩ := Read.cons_iff.mp hrest
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hcovn y₂ c RP hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcn hfreeP rfl
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact ⟨R₁, R₂ ++ S, w', by simp, hw', Α, inside, hf'⟩
  by_cases hPZ : P <+: Q₀ ++ e :: R
  · exact hbelow hPZ
  have hnotext : ¬ P <+: Q₀ := fun h' => hPZ (h'.trans (List.prefix_append _ _))
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  obtain ⟨y, hy, hct₀⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
    rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S, hZ, -⟩ | ⟨S, -, hS, old, hold, hwo⟩
    · exact ⟨y', hs, hct⟩
    · exact absurd ⟨S, hZ.symm⟩ hnotext
    · cases S with
      | nil => exact absurd rfl hS
      | cons e₁ S => exact ⟨old, hold, (hwo.isContentContainer_cons).mp hct⟩
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  rcases hw.read_cases hZ with ⟨hd, hu₀⟩ | ⟨S, hZS, -⟩ | ⟨S, hPS, hS, old, hold, hwo⟩
  · -- the node is off the written path
    obtain ⟨y₂, hy₂, hrest⟩ := hu₀.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hfree₀ := Write.forgetFreeAlong_back_above hw
      (fun e' S hS => hd.1 ⟨e' :: S, hS.symm⟩) hfree
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c u' hmem₀ hvis₀ hy₂ hct₀
      hyc₀ hcu hfree₀ hmb hob
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S hS => hd.1 ⟨e' :: S ++ R₂, by rw [← List.append_assoc, ← hS]; simp⟩)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact ⟨R₁, R₂, w', rfl, hw', Α, inside, hf'⟩
  · exact absurd ⟨S, hZS.symm⟩ hPZ
  · -- a strict ancestor of the written node
    cases S with
    | nil => exact absurd rfl hS
    | cons e₁ S =>
    have hfree₀ := Write.forgetFreeAlong_back_above hw (fun e' S' h' => by
      have := congrArg List.length h'
      rw [hPS] at this
      simp at this) hfree
    obtain ⟨y₂, hy₂, hrest⟩ := hold.split
    obtain rfl : y₂ = y := Read.det hy₂ hy
    obtain ⟨c, hyc₀, hcu⟩ := Read.cons_iff.mp hrest
    have hmb₀ : ∀ ℓ α₀ α τ_p_0 τ_p w, old ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      intro ℓ α₀ α τ_p_0 τ_p w hu'
      obtain ⟨w', rfl⟩ := hwo.mutBorrow_cons hu'
      exact hmb _ _ _ _ _ _ rfl
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := h x root Q₀ e R y₂ c old hmem₀ hvis₀ hy₂
      hct₀ hyc₀ hcu hfree₀ hmb₀ (by
        obtain ⟨a, ha, haF⟩ := hob
        exact ⟨a, hwo.hardInitLfts_cons ▸ ha, haF⟩)
    subst hR
    obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
      (fun e' S' hS' => by
        have := congrArg List.length hS'
        rw [hPS] at this
        simp at this)
      (hy₂.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
    exact ⟨R₁, R₂, w', rfl, hw', Α, inside, hf'⟩

/-- **The covers across a same-fold rewrite** (round m110A): replacing, at an invisible path `P`
    of a named binding, a node `n` (no mutable borrow) by a node `nv` with the same children,
    crossing a forgettability source wherever `n` does and whose hard initial lifetimes are among
    `n`'s, keeps the covers when the forgettable ancestors-or-self of `P` stay forgettable
    (`hpre`): a tracked node strictly below `nv` is the source's, whose cover is kept (below `P`)
    or carried by `hpre` (at or above `P`); `nv` itself is covered by `n`'s cover. -/
theorem Env.RevealPayload.sameFold_m110A {G : BC.LftCtx} {F : Finset Lifetime} {Ω : Env}
    {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hpre : ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ.toBC G Α inside x.toBC → BC.Forgettable D Δ.toBC G Α inside x'.toBC)
    (hch : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts ⊆ n.hardInitLfts)
    (hnmbn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hinvP : ¬ root.VisibleAlong P) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  refine h.write_pre_m110A hl hr hw hpre
    fun x Q₀ e R y' c' u' _ hmem₀ hvis hy' hct hyc hu hfree hmb hob hPZ => ?_
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    exact hinvP ((Write.visibleAlong_iff hw P (fun e' S' h' => by
      have := congrArg List.length h'
      simp at this)).mp hvis.of_append)
  obtain ⟨S, hZS⟩ := hPZ
  have hZ : Read root' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  obtain ⟨y, hy, hct₀⟩ : ∃ y, Read root Q₀ y ∧ y.IsContentContainer := by
    rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S', hZ', -⟩ | ⟨S', -, hS', old, hold, hwo⟩
    · exact ⟨y', hs, hct⟩
    · exact absurd ⟨S', hZ'.symm⟩ hnotext
    · cases S' with
      | nil => exact absurd rfl hS'
      | cons e₁ S' => exact ⟨old, hold, (hwo.isContentContainer_cons).mp hct⟩
  obtain ⟨RP, hPe, hRS⟩ : ∃ RP, P = Q₀ ++ e :: RP ∧ R = RP ++ S := by
    rcases List.append_eq_append_iff.mp hZS.symm with ⟨a', hQ, hX⟩ | ⟨c'', hQ, hX⟩
    · cases a' with
      | nil =>
          simp only [List.append_nil] at hQ
          exact absurd (hQ ▸ List.prefix_refl Q₀) hnotext
      | cons e' RP =>
          simp only [List.cons_append, List.cons.injEq] at hX
          obtain ⟨rfl, rfl⟩ := hX
          exact ⟨RP, hQ, rfl⟩
    · exact absurd ⟨c'', hQ.symm⟩ hnotext
  subst hPe hRS
  obtain ⟨y₂, hy₂, hrest⟩ := hr.split
  obtain rfl : y₂ = y := Read.det hy₂ hy
  obtain ⟨c, hyc₀, hcn⟩ := Read.cons_iff.mp hrest
  have hZ' : Read root' ((Q₀ ++ e :: RP) ++ S) u' := by simpa using hZ
  obtain ⟨m, hm, hmS⟩ := hZ'.split
  obtain rfl : m = nv := Read.det hm hw.readback
  cases S with
  | nil =>
      right
      obtain rfl : u' = m := Read.det hmS (.base rfl rfl)
      obtain ⟨a, ha, haF⟩ := hob
      exact ⟨hnotext, fun y₃ c₃ RP₃ hmem hvis₃ hy₃ hct₃ hyc₃ hcn₃ hfree₃ _ =>
        h x root Q₀ e RP₃ y₃ c₃ n hmem hvis₃ hy₃ hct₃ hyc₃ hcn₃ hfree₃ hnmbn ⟨a, hhard ha, haF⟩⟩
  | cons e₁ S' =>
      left
      have hnu : Read n (e₁ :: S') u' := by
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hmS
        exact Read.cons_iff.mpr ⟨d, by rw [← hch]; exact hd, hdu⟩
      have hu₀ : Read c (RP ++ e₁ :: S') u' := hcn.append hnu
      have hfree' : root'.ForgetFreeAlong ((Q₀ ++ e :: RP) ++ e₁ :: S') := by simpa using hfree
      have h₁ : root.ForgetFreeAlong (Q₀ ++ e :: RP) :=
        Write.forgetFreeAlong_back_above hw (fun e' S'' h' => by
          have := congrArg List.length h'
          simp at this) hfree'.of_append
      have h₂ : m.ForgetFreeAlong (e₁ :: S') := Value.forgetFreeAlong_append_read hfree' hw.readback
      have h₃ : n.ForgetFreeAlong (e₁ :: S') :=
        ⟨hfs e₁ h₂.1, fun d hd => h₂.2 d (by rw [hch]; exact hd)⟩
      have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: (RP ++ e₁ :: S')) := by
        have h₄ := Value.ForgetFreeAlong.append (B := e₁ :: S') h₁ fun w hw' => by
          obtain rfl := Read.det hw' hr
          exact h₃
        simpa using h₄
      obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
        h x root Q₀ e (RP ++ e₁ :: S') y₂ c u' hmem₀ hvis₀ hy hct₀ hyc₀ hu₀ hfree₀ hmb hob
      by_cases hbel : ∃ (e₂ : PathElem) (S₂ : PathElems), R₁ = RP ++ e₂ :: S₂
      · obtain ⟨e₂, S₂, rfl⟩ := hbel
        obtain ⟨m₂, hm₂, hm₂S⟩ := hw₁.split
        obtain rfl : m₂ = n := Read.det hm₂ hcn
        have hnvw : Read m (e₂ :: S₂) w := by
          obtain ⟨d, hd, hdw⟩ := Read.cons_iff.mp hm₂S
          exact Read.cons_iff.mpr ⟨d, by rw [hch]; exact hd, hdw⟩
        have hall : Read root' (Q₀ ++ e :: (RP ++ e₂ :: S₂)) w := by
          have h₅ := hw.readback.append hnvw
          simpa using h₅
        obtain ⟨y₃, hy₃, hrest₃⟩ := hall.split
        obtain rfl : y₃ = y' := Read.det hy₃ hy'
        obtain ⟨c₃, hc₃, hc₃w⟩ := Read.cons_iff.mp hrest₃
        obtain rfl : c₃ = c' := Option.some.inj (hc₃.symm.trans hyc)
        exact ⟨RP ++ e₂ :: S₂, R₂, w, hR, hc₃w, Α, inside, hf⟩
      · obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc (R₁ := R₁)
          (fun e' S'' hS'' => hbel ⟨e', S'', by simpa using hS''⟩)
          (hy.append (Read.cons_iff.mpr ⟨c, hyc₀, hw₁⟩)) hf
        exact ⟨R₁, R₂, w', hR, hw', Α, inside, hf'⟩

/-- **The ancestors-or-self of a path below a content container keep their forgettability**
    when those inside the container's child do (`hkeep`): above the container, the write passes
    through a node whose BC view does not read its child. -/
theorem Value.sameFold_pre_m110A {G : BC.LftCtx} {root K cK nv : Value} {Q P : PathElems}
    {ek : PathElem} (hrK : Read root Q K) (hct : K.IsContentContainer)
    (hKc : K.childAt ek = some cK)
    (hkeep : ∀ (P₁ P₂ : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool),
      P = P₁ ++ P₂ → Read cK P₁ x → Write x P₂ nv x' →
      BC.Forgettable D Δ.toBC G Α inside x.toBC → BC.Forgettable D Δ.toBC G Α inside x'.toBC) :
    ∀ (R T : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool), Q ++ ek :: P = R ++ T →
      Read root R x → Write x T nv x' →
      BC.Forgettable D Δ.toBC G Α inside x.toBC → BC.Forgettable D Δ.toBC G Α inside x'.toBC := by
  intro R T x x' Α inside hRT hx hwx hf
  rcases List.append_eq_append_iff.mp hRT with ⟨a', hR, hT⟩ | ⟨c'', hQ, hT⟩
  · subst hR
    cases a' with
    | nil =>
        simp only [List.append_nil] at hx
        simp only [List.nil_append] at hT
        subst hT
        obtain rfl := Read.det hx hrK
        have he : x'.toBC = x.toBC :=
          Write.toBC_through_deep (T := []) (by simpa using hwx) (.base rfl rfl) hct
        rw [he]
        exact hf
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hT
        obtain ⟨rfl, hP⟩ := hT
        obtain ⟨K₀, hK₀, hKr⟩ := Read.split hx
        obtain rfl := Read.det hK₀ hrK
        obtain ⟨c₁, hc₁, hc₁P⟩ := Read.cons_iff.mp hKr
        rw [hKc, Option.some.injEq] at hc₁
        subst hc₁
        exact hkeep P₁ T x x' Α inside hP hc₁P hwx hf
  · subst hQ hT
    obtain ⟨m, hm, hmK⟩ := Read.split hrK
    obtain rfl := Read.det hm hx
    have he : x'.toBC = m.toBC := Write.toBC_through_deep hwx hmK hct
    rw [he]
    exact hf

/-- **The covers across an outer same-fold rewrite below a content container** (round m110A):
    `Env.RevealPayload.sameFold_m110A` at the binding, at every depth whose frames below the
    current one contain it, given the forgettability of the ancestors-or-self of `n` inside the
    container's child (`hkeep`). -/
theorem Env.RevealCarry.of_sameFold_m110A {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {Q P : PathElems} {root out K cK n nv : Value} {ek : PathElem}
    (hl : Ω.lookup p = some root) (hrK : Read root Q K) (hct : K.IsContentContainer)
    (hKc : K.childAt ek = some cK) (hrc : Read cK P n)
    (hwr : Write root (Q ++ ek :: P) nv out)
    (hW : Env.hctx Ξ.thaw (Ω.update p out) = Env.hctx Ξ.thaw Ω) (hs : n.SameFold nv)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts ⊆ n.hardInitLfts)
    (hnmbn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hkeep : ∀ (P₁ P₂ : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool),
      P = P₁ ++ P₂ → Read cK P₁ x → Write x P₂ nv x' →
      BC.Forgettable D Δ.toBC (Env.hctx Ξ.thaw Ω) Α inside x.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Ξ.thaw Ω) Α inside x'.toBC) :
    Env.RevealCarry D Δ L Ξ Ω Ξ (Ω.update p out) := by
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hpre := Value.sameFold_pre_m110A hrK hct hKc hkeep
  refine Env.RevealCarry.of_write (EnvRead.base (π := ⟨p, Q ++ ek :: P⟩) hl hrn)
    (EnvWrite.base (π := ⟨p, Q ++ ek :: P⟩) hl hwr rfl)
    (by rw [hW]; exact BC.Ctx.Le.refl _) fun k F π' _ hp hq hr' hw' hk => ?_
  refine Env.RevealPayload.envWrite hr' hw' fun root₀ root₀' hl₀ hrd hwr₀ => ?_
  obtain ⟨hl₁, -⟩ := EnvWrite.deadWrap_iterate_m51A hl hrn hwr rfl k hp
  obtain rfl : root₀ = root := Option.some.inj (hl₀.symm.trans hl₁)
  rw [hq] at hrd hwr₀
  exact hk.sameFold_m110A hl₀ hrd hwr₀ hpre hs.child hfs hhard hnmbn
    (Value.container_path_invisible_m110A hrK hct P)

/-! ### The outer forms -/

/-- **An outer same-fold rewrite keeps the outer forms** (the twin of
    `Call.Env.OuterFormsCarry.of_norm_m105A` with no fresh subject): a subject crossed by the
    rewrite below the container is retyped by the crossing fact `hcross`; one crossed above it
    keeps its BC content, the container's view being independent of its child; every other
    subject is the source's. -/
theorem Env.OuterFormsCarry.of_sameFold_m110A {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω : Env} {p : Nat} {root out K K' cK cK' n nv : Value} {Q P : PathElems} {ek : PathElem}
    (hl : Ω.lookup p = some root) (hrK : Read root Q K) (hct : K.IsContentContainer)
    (hKc : K.childAt ek = some cK) (hrc : Read cK P n)
    (hwP : Write cK P nv cK') (hwK : Write K [ek] cK' K') (hwo : Write root Q K' out)
    (hh : (Ω.update p out).hidden = Ω.hidden) (hanc : (Ω.update p out).anchors = Ω.anchors)
    (hs : n.SameFold nv) (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read cK P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ nv w' →
      HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ w τ_p → HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ w' τ_p) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ (Ω.update p out) := by
  have hctx : Env.hctx Ξ.thaw (Ω.update p out) = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [hanc])
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hrAll : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwAll : Write root (Q ++ ek :: P) nv out := Write.append hrK hwKP hwo
  have hwW : EnvWrite Ω ⟨p, Q ++ ek :: P⟩ nv (Ω.update p out) := .base hl hwAll rfl
  have hbc : ∀ (G : BC.LftCtx) (Α : BC.LftSet), BC.Subtype D Δ.toBC G Α K'.toBC K.toBC :=
    fun G Α => by
      rw [Write.toBC_container hct hwK]
      exact BC.Subtype.refl' _
  have hnmbK : ∀ ℓ' β₀ β σ_0 σ u, K ≠ .mutBorrow ℓ' β₀ β σ_0 σ u := by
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
  obtain ⟨u₀, hx₀, -, -, hIFH, -, hcase⟩ := EnvWrite.sameFoldWrite_back_m110A hl hrAll hwW hs
    hnmb (fun e S => Value.container_below_invisible_m110A hrK hct P e S) hq
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q β₀ := fun hi => hex (hchain hIFH hi)
  refine (hf q ℓ' β₀ σ_0 σ u₀ hd₀ hx₀ hex₀ hhid₀).imp (fun ht => ?_)
    fun hz => Finset.union_subset_union subset_rfl hreach hz
  rcases hcase with rfl | ⟨R₁, P₂, hR, rfl, hr₁, hwr⟩
  · exact ht
  rcases List.append_eq_append_iff.mp hR with ⟨a', rfl, hfa⟩ | ⟨c'', hQ, hdc⟩
  · cases a' with
    | nil => exact absurd (Read.det hr₁ (by simpa using hrK)).symm (hnmbK _ _ _ _ _ _)
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨K₀, hK₀, hKr⟩ := Read.split hr₁
        obtain rfl := Read.det hK₀ hrK
        obtain ⟨c₁, hc₁, hc₁P⟩ := Read.cons_iff.mp hKr
        rw [hKc, Option.some.injEq] at hc₁
        subst hc₁
        exact hcross P₁ P₂ ℓ' β₀ none σ_0 σ u₀ u hP hc₁P hwr ht
  · cases c'' with
    | nil =>
        simp only [List.append_nil] at hQ
        subst hQ
        exact absurd (Read.det hr₁ hrK).symm (hnmbK _ _ _ _ _ _)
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
        have hsub := Write.subtype_back_le hw₂ huR (hbc (Env.hctx Ξ.thaw Ω))
        unfold HasType at ht ⊢
        exact (hsub ∅).trans ht

/-- Round m173B: **a content container other than an activated reserved loan, written at `Q`,
    is a leaf of the anchor carry**: it has no visible child and its head is accepted below an
    anchor (`Value.AnchStep_m155I.leaf_m158I`; the folded case is `fold_m158I`). -/
theorem Value.AnchStep_m155I.container_m173B {root out old K' : Value} {Q : PathElems}
    (hr : Read root Q old) (hw : Write root Q K' out) (hct : K'.IsContentContainer)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, K' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c) :
    root.AnchStep_m155I out := by
  refine Value.AnchStep_m155I.leaf_m158I hr hw (fun e => ?_) harl (fun _ _ => ?_)
  · cases K' with
    | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow =>
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]
    | adt T n cons =>
        cases cons with
        | false =>
            cases e with
            | deref | loan | bot | var | cycle | field | ifThenElse =>
                simp [Value.visibleChildAt]
        | true => simp [Value.IsContentContainer] at hct
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | virtualMutLoan
      | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | resLoan
      | cyclicResLoan | box | bot | fnPtr | ifThenElse => simp [Value.IsContentContainer] at hct
  · cases K' with
    | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow | adt =>
        simp [Value.AnchChildOk_m148I]
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | virtualMutLoan
      | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | resLoan
      | cyclicResLoan | box | bot | fnPtr | ifThenElse => simp [Value.IsContentContainer] at hct

/-! ### The assembly -/

/-- **`Call.Env.KillCarry` across an outer same-fold rewrite below a content container** (round
    m110A; the twin of `Call.Env.KillCarry.of_norm_m105A` with no fresh subject): the container
    `K` at `Q` of the binding `root` (at `p`) has the node `n` at the path `P` of its child `cK`
    replaced by `nv` (`Value.SameFold`, neither a mutable borrow). Given
    - `hcross`: the crossing fact of every mutable borrow of `cK` crossed by `P`, in every context
      at least as dead as the thawed hidden extension;
    - `hkeep`: the forgettability of the ancestors-or-self of `n` in `cK`, in the thawed hidden
      extension;
    - the node facts `hfs`, `hhard`,
    the kill-steps and outer-view kill-steps by `Call.Env.KillStepsCarry.of_sameFold_m110A` /
    `Call.Env.KillStepsCarryV.of_sameFold_m110A` (crossing facts: above `K` the BC content is kept,
    `Call.Value.containerCross_m105A`, below it `hcross`), the covers by
    `Call.Env.RevealCarry.of_sameFold_m110A`, the frozen hidden lifetimes by
    `Call.Env.FrzCarry.walk`, the outer forms by `Call.Env.OuterFormsCarry.of_sameFold_m110A`. -/
theorem Env.KillCarry.of_sameFold_m110A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω : Env}
    {p : Nat} {Q P : PathElems} {root out K K' cK cK' n nv : Value} {ek : PathElem}
    (hl : Ω.lookup p = some root) (hrK : Read root Q K)
    (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K')
    (hwo : Write root Q K' out) (hrc : Read cK P n) (hwP : Write cK P nv cK')
    (hh : (Ω.update p out).hidden = Ω.hidden) (hanc : (Ω.update p out).anchors = Ω.anchors)
    (hs : n.SameFold nv) (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none)
    (hhard : nv.hardInitLfts ⊆ n.hardInitLfts)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hnmbn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read cK P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ nv w' →
      ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Ξ.thaw Ω) G →
        HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p)
    (hkeep : ∀ (P₁ P₂ : PathElems) (x x' : Value) (Α : BC.LftSet) (inside : Bool),
      P = P₁ ++ P₂ → Read cK P₁ x → Write x P₂ nv x' →
      BC.Forgettable D Δ.toBC (Env.hctx Ξ.thaw Ω) Α inside x.toBC →
      BC.Forgettable D Δ.toBC (Env.hctx Ξ.thaw Ω) Α inside x'.toBC)
    (hnarl : ∀ a τ_p₁ τ_c₁ β τ_f c, K' ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update p out) := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update p out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [hanc])
  have hwKP : Write K (ek :: P) nv K' := by
    have h := Write.append (Read.cons_iff.mpr ⟨cK, hKc, .base rfl rfl⟩) hwP hwK
    simpa using h
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwr : Write root (Q ++ ek :: P) nv out := Write.append hrK hwKP hwo
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  have hrE : EnvRead Ω ⟨p, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨p, Q⟩ K' (Ω.update p out) := .base hl hwo rfl
  have hct' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  have hinv : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong ((Q ++ ek :: P) ++ e :: S) :=
    fun e S => Value.container_below_invisible_m110A hrK hct P e S
  have hcrossK : ∀ (Tr : Lifetime → Option Lifetime → Prop),
      Value.DWCrossAt_m51A D Δ Tr (Env.hctx Ξ.thaw Ω) root (Q ++ ek :: P) nv := fun Tr =>
    Value.containerCross_m105A hrK hct hKc hwK hwP
      fun P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ _ G hG ht =>
        hcross P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ G hG ht
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.of_sameFold_m110A hl hrn hwr rfl hs hnmb hinv hto (hctx Ξ).symm
        (fun _ _ => hcrossK _) (BC.Ctx.Le.refl _),
      Env.RevealCarry.of_sameFold_m110A hl hrK hct hKc hrc hwr (hctx Ξ.thaw) hs hfs hhard hnmbn
        hkeep,
      Env.FrzCarry.walk hrE hct' hwE (fun q hq => by rw [hanc]; exact hq),
      .ofReal (Env.KillStepsCarryV.of_sameFold_m110A hl hrn hwr rfl hs hnmb hinv hto
        (hctx Ξ.thaw) (fun _ _ => hcrossK _) (BC.Ctx.Le.refl _)),
      Env.AnchCarryP_m155I.of_update_m167B hl
        (fun _ => Value.AnchRootStep_m167B.of_write hrK hwo (le_of_eq (by rw [hto]))
          (le_of_eq (by rw [Value.IsContentContainer.initLfts_eq hct',
            Value.IsContentContainer.initLfts_eq hct]))
          (Value.AnchStep_m155I.container_m173B hrK hwo hct' hnarl))
        (fun q hq => by rw [hanc]; exact hq)⟩
    (Env.OuterFormsCarry.of_sameFold_m110A hl hrK hct hKc hrc hwP hwK hwo hh hanc hs hnmb
      fun P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ ht =>
        hcross P₁ P₂ ℓ' β₀ β σ_0 σ u u' hPe hr₁ hw₁ _ (BC.Ctx.Le.refl _) ht)

end Call

end BorrowCheck.LLBCA

end
