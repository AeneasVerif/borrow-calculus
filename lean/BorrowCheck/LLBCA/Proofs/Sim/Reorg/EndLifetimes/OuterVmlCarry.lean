module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlCases
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RevealCarrySpine

/-!
# The caller carry of an outer VML write (`Env.OuterVmlWrite`, kill-step half)

Round 57. The VML twins of the outer `⊥`-wrap carry lemmas of `Call/Frame/OuterWrap.lean` and
`Call/Frame/OuterFormsTouch.lean`, for a `VML(ρ, ρ, n, τ_N, [])` written over the node `n` at
`Q ++ e :: P` of a named binding, below the child `c` (at `e`) of a content container `u` read
at `Q`. A mutable borrow of the target is the source's one `loan` up (below the VML,
`EnvWrite.insertVml_back`), the source's at a kept position, or a borrow crossed by the write:
strictly above `u` its content keeps its BC view (`Write.toBC_through_deep`), between `c` and
`n` it is retyped by the crossing fact (`Value.VmlCrossFacts`; `Value.vmlCrossTransfer`). Hence
the caller kill-steps (`Call.Env.KillStepsCarry.outerVml`), the outer-view kill-steps
(`Call.Env.KillStepsCarryV.outerVml`) and the outer forms (`Call.Env.OuterFormsCarry.outerVml`);
the frozen hidden lifetimes are kept as the binding's initial lifetimes are. The covers
(`Call.Env.RevealCarry`) are `Call.Env.RevealCarry.outerVml` (the new VML covers itself, round
m18). The VML
insertion kit (`EnvWrite.insertVml_back` and its companions) moved here from `WrapV.lean`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Path.ne_append_cons_self_wrapV (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  have := congrArg List.length h'
  simp at this

/-- Below a VML inserted at `π`, the folded ancestors hiding a lifetime are the source's. -/
theorem EnvWrite.insideFoldedHiding_insertVml {E E' : Env} {π : Path} {n : Value} {ρ : Lifetime}
    {τ_N : BC.Ty} (hr : EnvRead E π n) (hw : EnvWrite E π (.virtualMutLoan ρ ρ n τ_N []) E')
    {T' : PathElems} {a : Lifetime} (hi : E.InsideFoldedHiding (π ++ T') a) :
    E'.InsideFoldedHiding (π ++ (PathElem.loan :: T')) a := by
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, rfl, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π (Path.ne_append_cons_self_wrapV π)).mpr hi).append _
  · have h₀ := Env.InsideFoldedHiding.of_read hw.read_written (a := PathElem.loan :: a') (e := e)
      (S := S) (Read.cons_iff.mpr ⟨n, rfl, hra⟩) hf
    simpa using h₀

/-- Below a VML inserted at `π`, no position is inside a folded value not hiding a lifetime: a
    VML has no child visible up to folded values. -/
theorem EnvWrite.not_insideFoldedNotHiding_insertVml {E E' : Env} {π : Path} {n : Value}
    {ρ : Lifetime} {τ_N : BC.Ty} (hw : EnvWrite E π (.virtualMutLoan ρ ρ n τ_N []) E')
    (T' : PathElems) (a : Lifetime) :
    ¬ E'.InsideFoldedNotHiding (π ++ (PathElem.loan :: T')) a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded (π.projs ++ PathElem.loan :: T') at hvis
  have h' := ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2
  simp [Value.VisibleAlongUpToFolded] at h'

/-- Strictly below a VML no position is revealable. -/
theorem Env.not_revealablePath_below_vml {E : Env} {π : Path} {n : Value} {ρ : Lifetime}
    {τ_N : BC.Ty} (hr : EnvRead E π (.virtualMutLoan ρ ρ n τ_N [])) (e : PathElem)
    (T' : PathElems) : ¬ E.RevealablePath (π ++ (e :: T')) := by
  rintro ⟨x, v, hv, hrv⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[π.pos]? = _ at hv
  have hl' : E.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨c', hc'⟩ := Value.RevealableAlong.child_of_read (P₂ := T') hrv hrd
  simp [Value.revealableChildAt, Value.upToFoldedChildAt] at hc'

/-- **A mutable borrow across a VML insertion** (as `Call.EnvWrite.insertBot_back`): either below
    the VML, the source's borrow one `loan` up (its folded ancestors hiding a lifetime kept,
    inside no folded value not hiding a lifetime), or at a position not strictly below `π`, where
    the source has a mutable borrow with the same signature whose content is the same or, for a
    borrow crossed by `π`, has the VML written below it. -/
theorem EnvWrite.insertVml_back {E E' : Env} {π : Path} {n : Value} {ρ : Lifetime}
    {τ_N : BC.Ty} (hr : EnvRead E π n) (hw : EnvWrite E π (.virtualMutLoan ρ ρ n τ_N []) E')
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ T', q = π ++ (PathElem.loan :: T') ∧
      EnvRead E (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a) ∧
      (∀ a, ¬ E'.InsideFoldedNotHiding q a)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
        Write w P₂ (.virtualMutLoan ρ ρ n τ_N []) w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil => cases Read.det hS (.base rfl rfl)
    | cons e S =>
        obtain ⟨c', hc', hc'S⟩ := Read.cons_iff.mp hS
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc'
            subst hc'
            refine .inl ⟨S, rfl, ?_, fun a hi => EnvWrite.insideFoldedHiding_insertVml hr hw hi,
              fun a => EnvWrite.not_insideFoldedNotHiding_insertVml hw S a⟩
            obtain ⟨p, P⟩ := π
            exact EnvRead.append hr hc'S
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc'
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | bot hv | var hv | derefBox hv | pinnedMutBorrow hv | cyclicMutBorrow hv
          | deadMutBorrow hv | deadShrBorrow hv
          | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | activatedResBorrow hv | resLoan hv
          | activatedResLoan hv | cyclicResLoan hv | ifThenElse hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv =>
              simp_all


/-- A write through a content container keeps the BC view (`Write.toBC_through` at any depth
    below the container). -/
theorem Write.toBC_through_deep {w w' K nv : Value} {T P : PathElems} {e : PathElem}
    (hw : Write w (T ++ e :: P) nv w') (hK : Read w T K) (hct : K.IsContentContainer) :
    w'.toBC = w.toBC := by
  have hw' : Write w ((T ++ [e]) ++ P) nv w' := by simpa using hw
  obtain ⟨v₁, v₁', -, -, hwo⟩ := Write.split hw'
  exact Write.toBC_through hwo hK hct


/-- Proof-only: **the crossing fact of an outer VML write** at `Θ`: every mutable borrow strictly
    between `c` and the written node (at `R` with `P = R ++ .deref :: S`) is retyped from its
    content to the written one in every context at least as dead as `Θ`. -/
def Value.VmlCrossFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (c : Value)
    (P : PathElems) (nv : Value) : Prop :=
  ∀ (R S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty)
    (w w' : Value), P = R ++ .deref :: S → Read c R (.mutBorrow ℓ β₀ β σ_0 σ w) →
    Write w S nv w' → Value.CrossTransfer D Δ Θ w w' σ

/-- **A borrow crossed by a write below a content container** is retyped: strictly above the
    container its content keeps its BC view, between the container's child `c` and the written
    node it is retyped by the crossing fact; the container itself is no mutable borrow. -/
theorem Value.vmlCrossTransfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {r u c nv w w' : Value} {Q P R P₂ : PathElems} {e : PathElem} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hQ : Read r Q u) (hct : u.IsContentContainer) (hc : u.childAt e = some c)
    (hX : Value.VmlCrossFacts D Δ Θ c P nv)
    (hR : Read r R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hπ : Q ++ e :: P = R ++ .deref :: P₂)
    (hwr : Write w P₂ nv w') : Value.CrossTransfer D Δ Θ w w' τ_p := by
  rcases List.append_eq_append_iff.mp hπ with ⟨a', rfl, hfa⟩ | ⟨c', rfl, hdc⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil] at hR
        obtain rfl := Read.det hR hQ
        simp [Value.IsContentContainer] at hct
    | cons e₁ R' =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨m, hm, hmR⟩ := Read.split hR
        obtain rfl := Read.det hm hQ
        obtain ⟨c₁, hc₁, hR'⟩ := Read.cons_iff.mp hmR
        rw [hc, Option.some.injEq] at hc₁
        subst hc₁
        exact hX R' P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hR' hwr
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hQ
        obtain rfl := Read.det hR hQ
        simp [Value.IsContentContainer] at hct
    | cons e₁ Q₂ =>
        simp only [List.cons_append, List.cons.injEq] at hdc
        obtain ⟨rfl, rfl⟩ := hdc
        obtain ⟨m, hm, hmQ⟩ := Read.split hQ
        obtain rfl := Read.det hm hR
        obtain ⟨c₁, hc₁, hQ₂⟩ := Read.cons_iff.mp hmQ
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have he : w'.toBC = w.toBC := Write.toBC_through_deep hwr hQ₂ hct
        intro G _ ht
        unfold HasType at ht ⊢
        rw [he]
        exact ht

/-- Strictly below a content container, no position is visible. -/
theorem Env.not_visiblePath_below_container {E : Env} {p : Nat} {Q : PathElems} {u : Value}
    (hr : EnvRead E ⟨p, Q⟩ u) (hct : u.IsContentContainer) (e : PathElem) (R : PathElems) :
    ¬ E.VisiblePath ⟨p, Q ++ e :: R⟩ := by
  rintro ⟨x, v, hv, hvis⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[p]? = _ at hv
  have hl' : E.lookup p = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlong (Q ++ e :: R) at hvis
  have h' := ((Read.visibleAlong_append hrd _).mp hvis).2
  obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h'
  rw [hct.visibleChildAt_none e] at hc
  cases hc

namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The kill-steps outside the current frame across an outer VML write** (in the run form;
    the twin of `Env.CallerKillStepsBelow.of_wrapAtCT` for every borrow of the environment): a
    borrow below the VML is the source's one `loan` up, invisible (below the container) and
    inside no folded value not hiding a lifetime; any other is the source's at a kept position,
    retyped when crossed (`Value.vmlCrossTransfer`, at `Θ` below the clauses' context). -/
theorem Env.KillStepsOutside.vmlWrite {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {Q P : PathElems} {e : PathElem}
    {u c n : Value} {ρ : Lifetime} {τ_N : BC.Ty} {Θ : BC.LftCtx}
    (h : Env.KillStepsOutside D Δ Γ F X E) (hrK : EnvRead E ⟨p, Q⟩ u)
    (hct : u.IsContentContainer) (hc : u.childAt e = some c)
    (hr : EnvRead E ⟨p, Q ++ e :: P⟩ n)
    (hw : EnvWrite E ⟨p, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) E')
    (hX : Value.VmlCrossFacts D Δ Θ c P (.virtualMutLoan ρ ρ n τ_N []))
    (hΘ : BC.Ctx.Le Θ (Γ.extend X [])) :
    Env.KillStepsOutside D Δ Γ F X E' := by
  have hout : ∀ q, E'.OutsideCurFrame q → E.OutsideCurFrame q := by
    intro q hq
    obtain ⟨-, -, hE⟩ := hw
    unfold Env.OutsideCurFrame at hq ⊢
    rw [hE, Env.curFrame_bindings_length_update] at hq
    exact hq
  intro q ℓ α₀ α τ_p_0 τ_p w hx hnv ho hF hfr hfold
  rcases EnvWrite.insertVml_back hr hw hx with ⟨T, rfl, hx₀, hIFH, hIFNH⟩ |
    ⟨hq, w₀, hx₀, hw₀⟩
  · have hnv₀ : ¬ E.VisiblePath ((⟨p, Q ++ e :: P⟩ : Path) ++ T) := by
      have h₀ := Env.not_visiblePath_below_container hrK hct e (P ++ T)
      change ¬ E.VisiblePath ⟨p, (Q ++ e :: P) ++ T⟩
      rwa [List.append_assoc, List.cons_append]
    have hfold₀ : α = none ∨ ¬ E.InsideFoldedHiding ((⟨p, Q ++ e :: P⟩ : Path) ++ T) α₀ :=
      hfold.imp_right fun hn hi => hn (hIFH α₀ hi)
    obtain ⟨h₁, h₂⟩ := h _ ℓ α₀ α τ_p_0 τ_p w hx₀ hnv₀ (hout _ ho) hF hfr hfold₀
    exact ⟨fun hlp => h₁ (hlp.imp_right fun hi => absurd hi (hIFNH α₀)), h₂⟩
  · obtain ⟨hpi, hph, hpn, -⟩ := Env.posKept_of_write hw q hq
    have hfold₀ : α = none ∨ ¬ E.InsideFoldedHiding q α₀ :=
      hfold.imp_right fun hn hi => hn (hph α₀ hi)
    obtain ⟨h₁, h₂⟩ := h q ℓ α₀ α τ_p_0 τ_p w₀ hx₀ (hpi hnv) (hout q ho) hF hfr hfold₀
    have htr : Value.CrossTransfer D Δ Θ w₀ w τ_p := by
      rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
      · exact fun _ _ h => h
      · obtain ⟨qp, qP⟩ := q
        have hpos : p = qp := congrArg Path.pos hπ
        subst hpos
        have hπP : Q ++ e :: P = qP ++ .deref :: P₂ := congrArg Path.projs hπ
        obtain ⟨hl, hQ⟩ := hrK
        obtain ⟨hl', hR⟩ := hx₀
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        exact Value.vmlCrossTransfer hQ hct hc hX hR hπP hwr
    exact ⟨fun hlp => htr _ hΘ (h₁ (hlp.imp_right (hpn α₀))),
      fun hα => htr _ (hΘ.trans (BC.Ctx.Le.kill_self _ _)) (h₂ hα)⟩

/-- **The outer-view kill-steps across an outer VML write** (the twin of
    `Env.KillStepsOutside.vmlWrite` for `Env.CallerKillStepsV`). -/
theorem Env.CallerKillStepsV.vmlWrite {Pr : Lifetime → Lifetime → Prop} {Ξ : BC.LftCtx}
    {E E' : Env} {p : Nat} {Q P : PathElems} {e : PathElem}
    {u c n : Value} {ρ : Lifetime} {τ_N : BC.Ty} {Θ : BC.LftCtx}
    (h : Env.CallerKillStepsV D Δ Pr Ξ E) (hrK : EnvRead E ⟨p, Q⟩ u)
    (hct : u.IsContentContainer) (hc : u.childAt e = some c)
    (hr : EnvRead E ⟨p, Q ++ e :: P⟩ n)
    (hw : EnvWrite E ⟨p, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) E')
    (hX : Value.VmlCrossFacts D Δ Θ c P (.virtualMutLoan ρ ρ n τ_N []))
    (hΘ : BC.Ctx.Le Θ Ξ) :
    Env.CallerKillStepsV D Δ Pr Ξ E' := by
  have hout : ∀ q, E'.OutsideCurFrame q → E.OutsideCurFrame q := by
    intro q hq
    obtain ⟨-, -, hE⟩ := hw
    unfold Env.OutsideCurFrame at hq ⊢
    rw [hE, Env.curFrame_bindings_length_update] at hq
    exact hq
  intro q ℓ α₀ a τ_p_0 τ_p w hx hnv ho hP
  rcases EnvWrite.insertVml_back hr hw hx with ⟨T, rfl, hx₀, -, -⟩ | ⟨hq, w₀, hx₀, hw₀⟩
  · have hnv₀ : ¬ E.VisiblePath ((⟨p, Q ++ e :: P⟩ : Path) ++ T) := by
      have h₀ := Env.not_visiblePath_below_container hrK hct e (P ++ T)
      change ¬ E.VisiblePath ⟨p, (Q ++ e :: P) ++ T⟩
      rwa [List.append_assoc, List.cons_append]
    exact h _ ℓ α₀ a τ_p_0 τ_p w hx₀ hnv₀ (hout _ ho) hP
  · obtain ⟨hpi, -, -, -⟩ := Env.posKept_of_write hw q hq
    have h₀ := h q ℓ α₀ a τ_p_0 τ_p w₀ hx₀ (hpi hnv) (hout q ho) hP
    rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
    · exact h₀
    · obtain ⟨qp, qP⟩ := q
      have hpos : p = qp := congrArg Path.pos hπ
      subst hpos
      have hπP : Q ++ e :: P = qP ++ .deref :: P₂ := congrArg Path.projs hπ
      obtain ⟨hl, hQ⟩ := hrK
      obtain ⟨hl', hR⟩ := hx₀
      obtain rfl := Option.some.inj (hl.symm.trans hl')
      exact Value.vmlCrossTransfer hQ hct hc hX hR hπP hwr _
        (hΘ.trans (BC.Ctx.Le.kill_self _ _)) h₀

/-- **The kill-steps carry across an outer VML write** (any frame; the twin of
    `Env.KillStepsCarry.outerWrapAtCT`): at each depth, the frames below the current one are the
    source's or written by the same VML write (`EnvWrite.iterate_outFrames_offset`), whose
    clauses are `Env.KillStepsOutside.vmlWrite`. -/
theorem Env.KillStepsCarry.outerVml {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {Q P : PathElems} {e : PathElem} {u u' c n : Value}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hrK : EnvRead Ω ⟨i, Q⟩ u) (hwK : EnvWrite Ω ⟨i, Q⟩ u' Ω')
    (hct : u.IsContentContainer) (hc : u.childAt e = some c)
    (hr : EnvRead Ω ⟨i, Q ++ e :: P⟩ n)
    (hw : EnvWrite Ω ⟨i, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) Ω')
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hX : Value.VmlCrossFacts D Δ Θ c P (.virtualMutLoan ρ ρ n τ_N []))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := fun k F _ hk => by
  refine Env.KillStepsOutside.ofRun hK ?_
  have hk' := hk.toRun
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hk'
  · obtain ⟨p', P'⟩ := π'
    change P' = Q ++ e :: P at hq
    subst hq
    obtain ⟨hrK', -⟩ := EnvWrite.iterate_outFrames_at hrK hwK k (π' := ⟨p', Q⟩) hp rfl
    exact Env.KillStepsOutside.vmlWrite hk' hrK' hct hc hr' hw' hX
      (hΘ.trans (Env.hctx_thaw_le_run Ξ Ω))

/-- **The outer-view kill-steps carry across an outer VML write** (any frame). -/
theorem Env.KillStepsCarryV.outerVml {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {Q P : PathElems} {e : PathElem} {u u' c n : Value}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hrK : EnvRead Ω ⟨i, Q⟩ u) (hwK : EnvWrite Ω ⟨i, Q⟩ u' Ω')
    (hct : u.IsContentContainer) (hc : u.childAt e = some c)
    (hr : EnvRead Ω ⟨i, Q ++ e :: P⟩ n)
    (hw : EnvWrite Ω ⟨i, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) Ω')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hX : Value.VmlCrossFacts D Δ Θ c P (.virtualMutLoan ρ ρ n τ_N []))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk => by
  rw [hW]
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact hk
  · obtain ⟨p', P'⟩ := π'
    change P' = Q ++ e :: P at hq
    subst hq
    obtain ⟨hrK', -⟩ := EnvWrite.iterate_outFrames_at hrK hwK k (π' := ⟨p', Q⟩) hp rfl
    exact hk.vmlWrite hrK' hct hc hr' hw' hX hΘ

/-- **The outer forms across an outer VML write** (the twin of
    `Env.OuterFormsCarry.outerWrapAt_oftCT`): a subject below the VML is the source's one `loan`
    shallower; one off the written path is the source's; one crossed by the write is retyped
    (`Value.vmlCrossTransfer`). The hidden lifetimes and the anchor pairs are kept. -/
theorem Env.OuterFormsCarry.outerVml {L : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {Q P : PathElems} {e : PathElem} {u c n : Value}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hrK : EnvRead Ω ⟨i, Q⟩ u) (hct : u.IsContentContainer) (hc : u.childAt e = some c)
    (hr : EnvRead Ω ⟨i, Q ++ e :: P⟩ n)
    (hw : EnvWrite Ω ⟨i, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hX : Value.VmlCrossFacts D Δ Θ c P (.virtualMutLoan ρ ρ n τ_N []))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) ha hu
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun q => (ha q).symm)
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → Ω'.InsideFoldedHidingChain q' α₀ := fun hT hi =>
    Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro k' F _ hf
  rw [hctx]
  have hreach : Ω.reach F ⊆ Ω'.reach F :=
    Env.reach_mono_of_anchors subset_rfl fun q hq => (ha q).mpr hq
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k' + 1 ≤ Ω.frameDepth q.pos := by rwa [hw.frameDepth_oe2] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := by rwa [hh] at hhid
  rcases EnvWrite.insertVml_back hr hw hq with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne, w₀, hx₀, hcase⟩
  · exact (hf ((⟨i, Q ++ e :: P⟩ : Path) ++ T') ℓ α₀ τ_p_0 τ_p w hd₀ hx₀
      (fun hi => hex (hchain hIFH hi)) hhid₀).imp_right
      fun hz => Finset.union_subset_union subset_rfl hreach hz
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
    hex (hchain (fun β => (hw.insideFoldedHiding_iff q hne).mpr) hi)
  refine (hf q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hx₀ hex₀ hhid₀).imp (fun ht => ?_)
    fun hz => Finset.union_subset_union subset_rfl hreach hz
  rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
  · exact ht
  obtain ⟨qp, qP⟩ := q
  have hpos : i = qp := congrArg Path.pos hπ
  subst hpos
  have hπP : Q ++ e :: P = qP ++ .deref :: P₂ := congrArg Path.projs hπ
  obtain ⟨hl, hQ⟩ := hrK
  obtain ⟨hl', hR⟩ := hx₀
  obtain rfl := Option.some.inj (hl.symm.trans hl')
  exact Value.vmlCrossTransfer hQ hct hc hX hR hπP hwr _ hΘ ht

/-- **`Env.KillCarry` across an outer VML write, given the covers** (round 57): the kill-steps,
    the outer-view kill-steps and the outer forms by the twins above (the crossing fact at
    `Env.hctx Γ Ω`, below the thawed context, `Env.hctx_le_thaw`), the frozen hidden lifetimes
    by `Env.FrzCarry.of_write` (the binding's initial lifetimes are kept, the anchors too: the
    VML has the folds of `n`); the covers are `hrev`. Round m173B: the anchor carry by
    `Value.AnchStep_m155I.leaf_m158I` (the VML has no visible child; its anchor lifetime `ρ` is in
    the root's BC view, `hρB`, which the write keeps, `hto`). -/
theorem Env.KillCarry.outerVml {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {root out u c n : Value} {Q P : PathElems} {e : PathElem}
    {ρ : Lifetime} {τ_N : BC.Ty}
    (hl : Ω.lookup i = some root) (hQ : Read root Q u) (hct : u.IsContentContainer)
    (hc : u.childAt e = some c) (hrc : Read c P n)
    (hwr : Write root (Q ++ e :: P) (.virtualMutLoan ρ ρ n τ_N []) out)
    (hin : out.initLfts = root.initLfts) (hΩ' : Ω' = Ω.update i out)
    (hX : Value.VmlCrossFacts D Δ (Env.hctx Γ Ω) c P (.virtualMutLoan ρ ρ n τ_N []))
    (hrev : Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω')
    (hto : out.toBC = root.toBC) (hρB : ρ ∈ root.toBC.lifetimes) :
    Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hr : EnvRead Ω ⟨i, Q ++ e :: P⟩ n :=
    .base hl (hQ.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩))
  have hw : EnvWrite Ω ⟨i, Q ++ e :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) Ω' := .base hl hwr hΩ'
  obtain ⟨m, m', hm, -, hwo⟩ := Write.split hwr
  obtain rfl := Read.det hm hQ
  have hrK : EnvRead Ω ⟨i, Q⟩ m := .base hl hQ
  have hwK : EnvWrite Ω ⟨i, Q⟩ m' Ω' := .base hl hwo hΩ'
  have hh : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp only [Value.folds])
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    rw [hΩ']
    rfl
  have hK : Env.hctx Γ Ω = Env.hctx Γ Ω' :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => (ha q).symm) hu.symm
  have hW : Env.hctx Γ.thaw Ω' = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) ha hu
  have hΘ := Env.hctx_le_thaw Γ Ω
  /- the anchor carry (round m173B): the VML is a leaf (no visible child, not an activated loan),
     its anchor lifetime `ρ` in the root's BC view, which the write keeps -/
  have hanch : Env.AnchCarryP_m155I L Ω Ω' := by
    subst hΩ'
    refine Env.AnchCarryP_m155I.of_update_m167B hl (fun _ => ⟨le_of_eq (by rw [hto, hin]), ?_⟩)
      fun q hq => (ha q).mpr hq
    exact Value.AnchStep_m155I.leaf_m158I (hQ.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩)) hwr
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
      (fun _ _ _ _ _ _ he => by cases he)
      (fun _ hG => hG (Finset.mem_union_left _ (by rw [hto]; exact hρB)))
  refine Env.KillCarry.ofOld ⟨Env.KillStepsCarry.outerVml hrK hwK hct hc hr hw hK hX hΘ, hrev,
    Env.FrzCarry.of_write (π := ⟨i, []⟩) (.base hl (.base rfl rfl)) (.base hl (.base rfl rfl) hΩ')
      (by rw [hin]) fun q hq => (ha q).mpr hq,
    .ofReal (Env.KillStepsCarryV.outerVml hrK hwK hct hc hr hw hW hX hΘ), hanch⟩
    (Env.OuterFormsCarry.outerVml hrK hct hc hr hw hh ha hX hΘ)

/-! ### The covers across an outer VML write along a loan spine (round 58) -/

/-- A content container is no forgettability source. -/
theorem _root_.BorrowCheck.LLBCA.Value.IsContentContainer.forgetSourceAt_none {K : Value}
    (h : K.IsContentContainer) (e : PathElem) : K.forgetSourceAt e = none := by
  cases K with
  | bot | cyclicResLoan | virtualMutLoan | resLoan | deadMutBorrow | deadShrBorrow =>
      simp [Value.IsContentContainer] at h
  | _ => cases e with | _ => simp [Value.forgetSourceAt]

/-- A content container has no hard initial lifetime. -/
theorem _root_.BorrowCheck.LLBCA.Value.IsContentContainer.hardInitLfts_eq {K : Value}
    (h : K.IsContentContainer) : K.hardInitLfts = ∅ := by
  cases K with
  | mutLoan | virtualMutLoan | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.IsContentContainer] at h
  | _ => simp [Value.hardInitLfts]

private theorem singleton_prefix_eq {a b : PathElem} (h : [a] <+: [b]) : a = b := by
  obtain ⟨S, hS⟩ := h
  cases S with
  | nil => simpa using hS
  | cons s S => simp at hS

/-- The children of a node rewritten at one child `e`: `e` reads the new child, every other
    child is the source's. -/
theorem Write.childAt_one {K K' c' d : Value} {e e₁ : PathElem} (hw : Write K [e] c' K')
    (hd : K'.childAt e₁ = some d) : (e₁ = e ∧ d = c') ∨ (e₁ ≠ e ∧ K.childAt e₁ = some d) := by
  have hr : Read K' [e₁] d := Read.cons_iff.mpr ⟨d, hd, .base rfl rfl⟩
  rcases hw.read_cases hr with ⟨hdis, h'⟩ | ⟨S, hS, h'⟩ | ⟨S, hS, hSne, -⟩
  · refine .inr ⟨fun he => hdis.1 (by rw [he]), ?_⟩
    obtain ⟨d', hd', hd'r⟩ := Read.cons_iff.mp h'
    rw [Read.det hd'r (.base rfl rfl)]
    exact hd'
  · cases S with
    | nil =>
        simp only [List.append_nil, List.cons.injEq, and_true] at hS
        exact .inl ⟨hS, Read.det h' (.base rfl rfl)⟩
    | cons s S => simp at hS
  · cases S with
    | nil => exact absurd rfl hSne
    | cons s S => simp at hS

/-- A child other than the rewritten one is kept. -/
theorem Write.childAt_other {K K' c' d : Value} {e e₁ : PathElem} (hw : Write K [e] c' K')
    (hne : e₁ ≠ e) (hd : K.childAt e₁ = some d) : K'.childAt e₁ = some d := by
  have hr : Read K [e₁] d := Read.cons_iff.mpr ⟨d, hd, .base rfl rfl⟩
  have hdis : PathElems.Disjoint [e] [e₁] :=
    ⟨fun h => hne (singleton_prefix_eq h).symm, fun h => hne (singleton_prefix_eq h)⟩
  obtain ⟨d', hd', hd'r⟩ := Read.cons_iff.mp ((hw.read_disjoint_value hdis).mpr hr)
  rw [Read.det hd'r (.base rfl rfl)]
  exact hd'

/-- **The covers of the tracked nodes across a rewrite of a child of a content container** (the
    generalisation of `Env.RevealPayload.fieldRewrite` to any content container `K` and child
    `ek`): `K`'s child `cK` becomes `cK'`, whose tracked nodes (`hfield`) are nodes of `cK` at the
    same path, each ancestor-or-self cover of which has a forgettable counterpart in `cK'`, or
    (round m18) have an ancestor-or-self cover in `cK'` itself. The other children and the nodes at
    or above `K` keep their covers (`K`'s BC view is kept). -/
theorem Env.RevealPayload.childRewrite {G : BC.LftCtx} {F : Finset Lifetime} {E : Env} {i : Nat}
    {root root' K K' cK cK' : Value} {Q : PathElems} {ek : PathElem}
    (hp : Env.RevealPayload D Δ G F E) (hl : E.lookup i = some root)
    (hrK : Read root Q K) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hw : Write root Q K' root')
    (hfield : ∀ {T' : PathElems} {u : Value}, Read cK' T' u → cK'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (Read cK T' u ∧ cK.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read cK R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read cK' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC) ∨
        ∃ R₁ R₂ w, T' = R₁ ++ R₂ ∧ Read cK' R₁ w ∧
          ∃ (Α : BC.LftSet) (inside : Bool), BC.Forgettable D Δ.toBC G Α inside w.toBC) :
    Env.RevealPayload D Δ G F (E.update i root') := by
  have hQ' := hw.readback
  have hctK' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  have hsub : ∀ Α, BC.SubtypeM D Δ.toBC G Α .regular K'.toBC K.toBC := fun _ => by
    rw [Write.toBC_container hct hwK]
    exact BC.Subtype.refl' _
  have hpre := Write.forgettable_pre_or hrK hsub (.inr (Write.toBC_container hct hwK))
  have hK'e : K'.childAt ek = some cK' := by
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hwK.readback
    rw [Read.det hdr (.base rfl rfl)]
    exact hd
  have hnode : ∀ {T₀ : PathElems} {u : Value}, Read root' (Q ++ T₀) u →
      root'.ForgetFreeAlong (Q ++ T₀) → (∃ a ∈ u.hardInitLfts, a ∈ F) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ ej T' v v', T₀ = ej :: T' ∧ K.childAt ej = some v ∧ K'.childAt ej = some v' ∧
        Read v T' u ∧ v.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read v R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read v' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC) ∨
        ∃ ej T' v', T₀ = ej :: T' ∧ K'.childAt ej = some v' ∧
          ∃ R₁ R₂ w, T' = R₁ ++ R₂ ∧ Read v' R₁ w ∧
            ∃ (Α : BC.LftSet) (inside : Bool), BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro T₀ u hu hff hob hmb
    obtain ⟨m, hm, hmT⟩ := Read.split hu
    have hmK : K' = m := (Read.det hm hQ').symm
    subst hmK
    have hK' := Value.forgetFreeAlong_append_read hff hQ'
    cases T₀ with
    | nil =>
        have huK : u = K' := Read.det hmT (.base rfl rfl)
        obtain ⟨a, ha, -⟩ := hob
        rw [huK, hctK'.hardInitLfts_eq] at ha
        exact absurd ha (Finset.notMem_empty a)
    | cons ej T' =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        have hcf : c.ForgetFreeAlong T' := hK'.2 c hc
        rcases Write.childAt_one hwK hc with ⟨rfl, rfl⟩ | ⟨hne, hc₀⟩
        · rcases hfield hcT hcf hob hmb with ⟨hrd, hff', hcov⟩ | hdir
          · exact .inl ⟨ej, T', cK, c, rfl, hKc, hc, hrd, hff', hcov⟩
          · exact .inr ⟨ej, T', c, rfl, hc, hdir⟩
        · exact .inl ⟨ej, T', c, c, rfl, hc₀, hc, hcT, hcf, fun R₁ w Α inside hR hw₁ hf =>
            ⟨R₁, w, List.prefix_refl _, hR, hw₁, Α, inside, hf⟩⟩
  have hffback : ∀ {ej : PathElem} {T' : PathElems} {v : Value}, K.childAt ej = some v →
      v.ForgetFreeAlong T' → root'.ForgetFreeAlong (Q ++ ej :: T') →
      root.ForgetFreeAlong (Q ++ ej :: T') := by
    intro ej T' v hv hvf hff
    refine Value.ForgetFreeAlong.append (Write.forgetFreeAlong_back_above hw (fun e S h' => by
      have := congrArg List.length h'
      simp at this) hff.of_append) fun u hu => ?_
    obtain rfl := Read.det hu hrK
    refine ⟨hct.forgetSourceAt_none ej, fun c hc => ?_⟩
    rw [hv, Option.some.injEq] at hc
    subst hc
    exact hvf
  refine hp.write hl (.inr (Write.toBC_container hct hwK)) hrK hw hsub ?_
  intro x Q₀ e R y' c' u' _ hmem₀ hvis hy' hct' hyc hu hfree hmb hob hPZ
  left
  obtain ⟨T₀, hZ⟩ := hPZ
  have hZu : Read root' (Q ++ T₀) u' := by
    rw [hZ]
    exact hy'.append (Read.cons_iff.mpr ⟨c', hyc, hu⟩)
  rcases hnode hZu (by rw [hZ]; exact hfree) hob hmb with hnd |
    ⟨ej, T', v', rfl, hvj', R₁, R₂, w, rfl, hw₁, Α, inside, hf⟩
  swap
  · -- the node is covered in the new child itself
    rcases List.append_eq_append_iff.mp hZ with ⟨a', hQ₀, hS⟩ | ⟨c₀, hQ, hS⟩
    · cases a' with
      | nil =>
          simp only [List.append_nil] at hQ₀
          subst hQ₀
          simp only [List.nil_append, List.cons.injEq] at hS
          obtain ⟨rfl, rfl⟩ := hS
          obtain rfl := Read.det hy' hQ'
          rw [hvj'] at hyc
          cases hyc
          exact ⟨R₁, R₂, w, rfl, hw₁, Α, inside, hf⟩
      | cons e₁ a'' =>
          exfalso
          subst hQ₀
          have h' := ((Read.visibleAlong_append hQ' _).mp hvis).2
          obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h'
          rw [hctK'.visibleChildAt_none] at hd
          cases hd
    · cases c₀ with
      | nil =>
          simp only [List.append_nil] at hQ
          subst hQ
          simp only [List.nil_append, List.cons.injEq] at hS
          obtain ⟨rfl, rfl⟩ := hS
          obtain rfl := Read.det hy' hQ'
          rw [hvj'] at hyc
          cases hyc
          exact ⟨R₁, R₂, w, rfl, hw₁, Α, inside, hf⟩
      | cons e₁ W =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, rfl⟩ := hS
          subst hQ
          obtain ⟨y, y₁', -, hwy, hwQ₀⟩ := Write.split hw
          obtain rfl := Read.det hy' hwQ₀.readback
          obtain ⟨c, c₁, -, hwc, hwe⟩ := Write.split (π₀ := [e]) hwy
          obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hwe.readback
          obtain rfl := Read.det hc₂r (.base rfl rfl)
          obtain rfl := Option.some.inj (hc₂.symm.trans hyc)
          exact ⟨W ++ ej :: R₁, R₂, w, by simp,
            hwc.readback.append (Read.cons_iff.mpr ⟨v', hvj', hw₁⟩), Α, inside, hf⟩
  obtain ⟨ej, T', v, v', rfl, hvj, hvj', hvu, hvf, hcov⟩ := hnd
  have hffQ := hffback hvj hvf (by rw [hZ]; exact hfree)
  have hatK : Q₀ = Q → ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
      ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro hQ₀
    subst hQ₀
    obtain rfl := Read.det hy' hQ'
    simp only [List.append_cancel_left_eq, List.cons.injEq] at hZ
    obtain ⟨rfl, rfl⟩ := hZ
    rw [hvj'] at hyc
    cases hyc
    obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hp x root _ ej T' _ _ u' hmem₀
      ((Write.visibleAlong_iff hw Q₀ fun e S h' => by
        have := congrArg List.length h'
        simp at this).mp hvis) hrK hct hvj hvu hffQ hmb hob
    obtain ⟨R₁', w', -, ⟨R₂', hR₂'⟩, hw', hf'⟩ := hcov R₁ w Α inside ⟨R₂, hR.symm⟩ hw₁ hf
    exact ⟨R₁', R₂', w', hR₂'.symm, hw', hf'⟩
  rcases List.append_eq_append_iff.mp hZ with ⟨a', hQ₀, hS⟩ | ⟨c₀, hQ, hS⟩
  · cases a' with
    | nil => exact hatK (by simpa using hQ₀)
    | cons e₁ a'' =>
        exfalso
        subst hQ₀
        have h' := ((Read.visibleAlong_append hQ' _).mp hvis).2
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h'
        rw [hctK'.visibleChildAt_none] at hd
        cases hd
  · cases c₀ with
    | nil => exact hatK (by simpa using hQ.symm)
    | cons e₁ W =>
        simp only [List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, rfl⟩ := hS
        subst hQ
        obtain ⟨y, y₁', hy, hwy, hwQ₀⟩ := Write.split hw
        obtain rfl := Read.det hy' hwQ₀.readback
        obtain ⟨c, c₁, hc, hwc, hwe⟩ := Write.split (π₀ := [e]) hwy
        obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hwe.readback
        obtain rfl := Read.det hc₂r (.base rfl rfl)
        obtain rfl := Option.some.inj (hc₂.symm.trans hyc)
        obtain ⟨c₃, hyc₀, hc₃⟩ := Read.cons_iff.mp hc
        obtain rfl := Read.det hc₃ (.base rfl rfl)
        have hcty : y.IsContentContainer := (hwy.isContentContainer_cons).mp hct'
        obtain ⟨y₂, hy₂, hrest⟩ := (show Read root (Q₀ ++ e :: W) _ from hrK).split
        obtain rfl := Read.det hy hy₂
        obtain ⟨c₄, hc₄, hcK⟩ := Read.cons_iff.mp hrest
        obtain rfl := Option.some.inj (hc₄.symm.trans hyc₀)
        have hu₀ : Read c₄ (W ++ ej :: T') u' :=
          hcK.append (Read.cons_iff.mpr ⟨v, hvj, hvu⟩)
        have hvis₀ : root.VisibleAlong Q₀ :=
          (Write.visibleAlong_iff hw Q₀ fun e' S h' => by
            have := congrArg List.length h'
            simp at this).mp hvis
        obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ := hp x root Q₀ e (W ++ ej :: T') y c₄
          u' hmem₀ hvis₀ hy hcty hyc₀ hu₀ (by simpa using hffQ) hmb hob
        by_cases hstrict : ∃ e' S', R₁ = W ++ e' :: S'
        · obtain ⟨e', S', rfl⟩ := hstrict
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq] at hR
          obtain ⟨rfl, hT'⟩ := hR
          obtain ⟨m, hm, hmS⟩ := Read.split hw₁
          obtain rfl := Read.det hm hcK
          obtain ⟨v₁, hv₁, hv₁S⟩ := Read.cons_iff.mp hmS
          obtain rfl := Option.some.inj (hv₁.symm.trans hvj)
          obtain ⟨S'', w', -, ⟨R₂', hR₂'⟩, hw', hf'⟩ := hcov S' w Α inside ⟨R₂, hT'.symm⟩ hv₁S hf
          exact ⟨W ++ ej :: S'', R₂', w', by simp [← hR₂'],
            hwc.readback.append (Read.cons_iff.mpr ⟨v', hvj', hw'⟩), hf'⟩
        · obtain ⟨w', hw', hf'⟩ := Write.cover_fwd hw hpre hy' hyc
            (fun e' S h' => hstrict ⟨e', S, by
              simp only [List.append_assoc, List.cons_append] at h'
              exact (List.cons.inj (List.append_cancel_left h')).2⟩)
            (hy.append (Read.cons_iff.mpr ⟨c₄, hyc₀, hw₁⟩)) hf
          exact ⟨R₁, R₂, w', hR, hw', Α, inside, hf'⟩

/-- **The tracked nodes of a content child rewritten by a VML along a loan spine**
    (`Value.wrapAt_trackedNodes_lsp` with a VML leaf): the new VML node covers itself (its BC view
    is forgettable, `hvf`; round m18: its `ρ` may be tracked); below it no path is free of
    forgettability sources; the other nodes are the source's, their covers re-chosen at the branch
    point. -/
theorem Value.vmlAt_trackedNodes_lsp {G : BC.LftCtx} {F : Finset Lifetime} {f n f' : Value}
    {P : PathElems} {ρ : Lifetime} {τ_N : BC.Ty} (hD : D.WellFormed)
    (hwfv : f.WeakWellFormed D Δ) (hP : f.LoanSpineAlong false P) (hrc : Read f P n)
    (hwP : Write f P (.virtualMutLoan ρ ρ n τ_N []) f')
    (hvf : ∃ (Α : BC.LftSet) (inside : Bool),
      BC.Forgettable D Δ.toBC G Α inside (Value.virtualMutLoan ρ ρ n τ_N []).toBC)
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC) ∨
        ∃ R₁ R₂ w, T' = R₁ ++ R₂ ∧ Read f' R₁ w ∧
          ∃ (Α : BC.LftSet) (inside : Bool), BC.Forgettable D Δ.toBC G Α inside w.toBC := by
  intro T' u hu hff hob _
  have hkk : ∀ e c', (Value.virtualMutLoan ρ ρ n τ_N []).childAt e = some c' →
      e = .loan ∧ c' = n := by
    intro e c' he
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at he
        exact ⟨rfl, he.symm⟩
    | _ => simp [Value.childAt] at he
  rcases Write.read_back_insert hwP hkk hrc hu with ⟨rfl, rfl⟩ | ⟨T, rfl, -⟩ |
    ⟨hPT, x, hx, hxu⟩
  · exact .inr ⟨_, [], _, (List.append_nil _).symm, hwP.readback, hvf⟩
  · exfalso
    have hb := Value.forgetFreeAlong_append_read hff hwP.readback
    simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb
  · have hffs : f.ForgetFreeAlong T' :=
      Write.forgetFreeAlong_back_above hwP (fun e S h' => hPT ⟨e :: S, h'.symm⟩) hff
    rcases hxu with rfl | ⟨T, hT, hPe, hwx⟩
    · have hTP : ¬ T' <+: P := by
        rintro ⟨S, hS⟩
        cases S with
        | nil => exact hPT ⟨[], by simpa using hS.symm⟩
        | cons e S =>
            obtain ⟨a, ha, haF⟩ := hob
            exact hcrossF T' (e :: S) u hS.symm (List.cons_ne_nil _ _) hx hffs a ha haF
      refine .inl ⟨hx, hffs, ?_⟩
      intro R₁ w Α inside hR hw₁ hf
      by_cases hRP : R₁ <+: P
      · obtain ⟨Pr, rfl⟩ := hRP
        obtain ⟨Tr, rfl⟩ := hR
        obtain ⟨w₀, w₀', hw₀, hwT, hwR⟩ := Write.split hwP
        obtain rfl := Read.det hw₀ hw₁
        obtain ⟨m, hm, hmT⟩ := Read.split hx
        obtain rfl := Read.det hm hw₁
        obtain ⟨R, w', -, hRT, -, hr', hcov⟩ := Value.forgettable_branch_lsp hD Pr
          (Value.LoanSpineAlong.read_suffix R₁ hP hw₁) (hwfv.read hw₁) hwT hmT
          (fun h' => hPT ((List.prefix_append_right_inj R₁).mpr h'))
          (fun h' => hTP ((List.prefix_append_right_inj R₁).mpr h')) hf
        exact ⟨R₁ ++ R, w', List.prefix_append _ _, (List.prefix_append_right_inj R₁).mpr hRT,
          hwR.readback.append hr', hcov⟩
      · have hPR : ¬ P <+: R₁ := fun h' => hPT (h'.trans hR)
        exact ⟨R₁, w, List.prefix_refl _, hR, (Write.read_disjoint_value hwP ⟨hPR, hRP⟩).mpr hw₁,
          Α, inside, hf⟩
    · exfalso
      obtain ⟨a, ha, haF⟩ := hob
      obtain ⟨e, S, rfl⟩ : ∃ e S, T = e :: S := by
        cases T with
        | nil => exact absurd rfl hT
        | cons e S => exact ⟨e, S, rfl⟩
      rw [Write.hardInitLfts_cons hwx] at ha
      exact hcrossF T' (e :: S) x hPe (List.cons_ne_nil _ _) hx hffs a ha haF

/-- **`Env.RevealCarry` across an outer VML write along a loan spine** (round 58; the twin of
    `Env.RevealCarry.outerWrapAt_lsp` for any content container): the covers of the tracked nodes
    are kept, given that the new VML's BC view is forgettable (`hvf`, the VML covers itself; round
    m18) and the crossed nodes above it (`hcrossF`) have no hard initial lifetime tracked at a
    depth whose frames contain the binding. -/
theorem Env.RevealCarry.outerVml {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {Q P : PathElems} {ek : PathElem} {u u' c c' n : Value}
    {ρ : Lifetime} {τ_N : BC.Ty} (hD : D.WellFormed)
    (hrK : EnvRead Ω ⟨i, Q⟩ u) (hct : u.IsContentContainer) (hc : u.childAt ek = some c)
    (hwu : Write u [ek] c' u') (hwK : EnvWrite Ω ⟨i, Q⟩ u' Ω')
    (hwfc : c.WeakWellFormed D Δ) (hP : c.LoanSpineAlong false P) (hrc : Read c P n)
    (hwc : Write c P (.virtualMutLoan ρ ρ n τ_N []) c')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hvf : ∃ (Α : BC.LftSet) (inside : Bool), BC.Forgettable D Δ.toBC (Env.hctx Ξ.thaw Ω) Α inside
      (Value.virtualMutLoan ρ ρ n τ_N []).toBC)
    (hcrossF : ∀ (d : Nat), Env.outOffset d Ω ≤ i → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read c P' y → c.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L d) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hrK hwK (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun d _ _ hF hp' _ _ _ hp => Env.RevealPayload.envWrite ‹_› ‹_›
      fun _ _ hl hrd hwr => hp.childRewrite hl hrd hct hc hwu hwr
        (Value.vmlAt_trackedNodes_lsp hD hwfc hP hrc hwc hvf
          fun P' S y hS hSn hy hff a ha haF =>
            hcrossF d (by have := hp'; simp only at this; omega) P' S y hS hSn hy hff a ha
              (hF haF))

end Call

end BorrowCheck.LLBCA
