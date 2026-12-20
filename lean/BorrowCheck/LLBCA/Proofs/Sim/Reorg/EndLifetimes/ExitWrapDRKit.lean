module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite
public import BorrowCheck.BC.Proofs.DeadRightAlongF
public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlShapes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DrCrossGoodHeader

/-!
# The dead-wrap kit (WRAP-DR's leaf, round m51)

`Value.DeadWrapOf` and the insertion lemmas of a dead wrap (moved from `ExitWrapDR.lean`,
round m51), and the dead-wrap twins of the caller-carry kit of the `⊥`-wrap at depth: the
caller kill-steps (`Call.Env.CallerKillStepsBelow.of_deadWrap_m51A`,
`Call.Env.CallerKillStepsVBelow.of_deadWrap_m51A`, `Call.Env.KillStepsCarry.of_deadWrap_m51A`,
`Call.Env.KillStepsCarryV.of_deadWrap_m51A`), the covers (`Call.Env.RevealCarry.of_deadWrap_m51A`),
the outer forms (`Call.Env.OuterFormsCarry.of_deadWrap_m51A`) and their assembly
(`Call.Env.KillCarry.of_deadWrap_m51A`). They are stated for any content container above the
wrapped node, so they serve both arms of WRAP-DR (a folded value's field, an activated node's
content). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/- `Value.DeadWrapOf` moved unchanged to `Reorg/FoldPassActDefs.lean` (round m185B). -/

/-- **A dead-borrow wrap keeps the peeled per-root form of `outer_anchor`** (round m166A): the
    written dead borrow is a leaf for visibility, not an anchor, and not loan-like. -/
theorem Value.AnchStep_m155I.deadWrap_m166A {root out n d : Value} {W : PathElems}
    (hr : Read root W n) (hw : Write root W d out) (hd : d.DeadWrapOf n) :
    root.AnchStep_m155I out := by
  rcases hd with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
  · refine Value.AnchStep_m155I.leaf_m158I hr hw (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ => trivial)
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]
  · refine Value.AnchStep_m155I.leaf_m158I hr hw (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ => trivial)
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]


/-- The nodes of a dead borrow retaining `m`: the dead borrow itself, or nodes of `m` (through
    its retained-value edge `.bot`). -/
theorem Read.of_deadMutBorrow_wdr {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} {m x : Value}
    {R : PathElems} (hr : Read (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some m)) R x) :
    x = .deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some m) ∨ ∃ R', Read m R' x := by
  cases R with
  | nil => exact .inl (Read.det hr (.base rfl rfl))
  | cons e R' =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨R', hcr⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- The nodes of a dead wrap of `n`: itself, or nodes of `n`. -/
theorem Value.DeadWrapOf.read {d n x : Value} {R : PathElems} (hd : d.DeadWrapOf n)
    (hr : Read d R x) : x = d ∨ ∃ R', Read n R' x := by
  rcases hd with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
  · exact Read.of_deadMutBorrow_wdr hr
  · cases R with
    | nil => exact .inl (Read.det hr (.base rfl rfl))
    | cons e R' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact .inr ⟨R', hcr⟩
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc


/-- A dead wrap is a forgettability-source node with no hard initial lifetime. -/
theorem Value.DeadWrapOf.forgetSource {d n : Value} (hd : d.DeadWrapOf n) :
    d.IsForgetSourceNode ∧ d.hardInitLfts = ∅ := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact ⟨.inr ⟨.bot, n, rfl⟩, by simp [Value.hardInitLfts]⟩
  · exact ⟨.inr ⟨.bot, n, rfl⟩, by simp [Value.hardInitLfts]⟩


/-- The retained-value edge of a dead wrap. -/
theorem Value.DeadWrapOf.childAt {d n c : Value} (hd : d.DeadWrapOf n) {e : PathElem}
    (h : d.childAt e = some c) : e = .bot ∧ c = n := by
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at h
        exact ⟨rfl, h.symm⟩
    | _ => simp [Value.childAt] at h
  · cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at h
        exact ⟨rfl, h.symm⟩
    | _ => simp [Value.childAt] at h

/-- Below a dead wrap inserted at `π`, the folded ancestors hiding a lifetime are the source's
    (the twin of `Call.EnvWrite.insideFoldedHiding_insertBot`). -/
theorem EnvWrite.insideFoldedHiding_insertDW {E E' : Env} {π : Path} {n d : Value}
    (hdw : d.DeadWrapOf n) (hr : EnvRead E π n) (hw : EnvWrite E π d E') {T' : PathElems}
    {a : Lifetime} (hi : E.InsideFoldedHiding (π ++ T') a) :
    E'.InsideFoldedHiding (π ++ (PathElem.bot :: T')) a := by
  have hne : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S h
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
    have := congrArg List.length h'
    simp at this
  have hdb : d.childAt .bot = some n := by
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · rfl
    · rfl
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, rfl, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π hne).mpr hi).append _
  · have h₀ := Env.InsideFoldedHiding.of_read hw.read_written (a := PathElem.bot :: a') (e := e)
      (S := S) (Read.cons_iff.mpr ⟨n, hdb, hra⟩) hf
    simpa using h₀

/-- Below a dead wrap inserted at `π`, no position is inside a folded value not hiding a
    lifetime (the twin of `Call.EnvWrite.not_insideFoldedNotHiding_insertBot`). -/
theorem EnvWrite.not_insideFoldedNotHiding_insertDW {E E' : Env} {π : Path} {n d : Value}
    (hdw : d.DeadWrapOf n) (hw : EnvWrite E π d E') (T' : PathElems) (a : Lifetime) :
    ¬ E'.InsideFoldedNotHiding (π ++ (PathElem.bot :: T')) a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded (π.projs ++ PathElem.bot :: T') at hvis
  have h' := ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2
  rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · simp [Value.VisibleAlongUpToFolded] at h'
  · simp [Value.VisibleAlongUpToFolded] at h'

/-- No revealable position below a dead wrap (the twin of `Env.not_revealablePath_below_bot`). -/
theorem Env.not_revealablePath_below_deadWrap {E : Env} {π : Path} {n d : Value}
    (hdw : d.DeadWrapOf n) (hr : EnvRead E π d) (e : PathElem) (T' : PathElems) :
    ¬ E.RevealablePath (π ++ (e :: T')) := by
  rintro ⟨x, v, hv, hrv⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[π.pos]? = _ at hv
  have hl' : E.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨c', hc'⟩ := Value.RevealableAlong.child_of_read (P₂ := T') hrv hrd
  rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · simp [Value.revealableChildAt, Value.upToFoldedChildAt] at hc'
  · simp [Value.revealableChildAt, Value.upToFoldedChildAt] at hc'

/-- **A mutable borrow across a dead-wrap insertion** (the twin of
    `Call.EnvWrite.insertBot_back`): below the new dead borrow, one of the source one `.bot`
    shallower (folded ancestors hiding a lifetime kept, inside no folded value not hiding one); or
    at a position not strictly below `π`, a borrow of the source with the same lifetimes and promise
    whose content is the same or, for a borrow crossed by `π`, has the dead wrap written below it. -/
theorem EnvWrite.insertDW_back {E E' : Env} {π : Path} {n d : Value} (hdw : d.DeadWrapOf n)
    (hr : EnvRead E π n) (hw : EnvWrite E π d E')
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ T', q = π ++ (PathElem.bot :: T') ∧
      EnvRead E (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a) ∧
      (∀ a, ¬ E'.InsideFoldedNotHiding q a)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ d w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil =>
        rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · cases Read.det hS (.base rfl rfl)
        · cases Read.det hS (.base rfl rfl)
    | cons e S =>
        obtain ⟨c', hc', hc'S⟩ := Read.cons_iff.mp hS
        obtain ⟨rfl, rfl⟩ := hdw.childAt hc'
        refine .inl ⟨S, rfl, ?_, fun a hi => EnvWrite.insideFoldedHiding_insertDW hdw hr hw hi,
          fun a => EnvWrite.not_insideFoldedNotHiding_insertDW hdw hw S a⟩
        obtain ⟨p, P⟩ := π
        exact EnvRead.append hr hc'S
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
          | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
          | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
          | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants
          | ifThenElse => simp_all


namespace Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The dead-wrap kit (round m51, worker A)

The twins of the `⊥`-wrap kit (`Env.CallerKillStepsBelow.of_wrapAtCT`,
`Env.CallerKillStepsVBelow.of_wrapAtCT`, `Env.KillStepsCarry.outerWrapAtCT`,
`Env.KillStepsCarryV.outerWrapAtCT`, `Env.RevealCarry.outerWrapAt_lsp`,
`Env.OuterFormsCarry.outerWrapAt_oftCT`) for a **dead wrap** `d` (`Value.DeadWrapOf d n`: the
dead borrow keeps `n` under its `.bot` edge). They are stated for one write of `d` at a path `R`
of a binding `root`, whatever the content container above it (a folded value's field or an
activated node's content), so they serve both arms of WRAP-DR. The crossing premise
(`Call.Value.DWCrossAt_m51A`) is value-level on `root`, as in the `⊥` kit, and covers every
mutable borrow crossed by `R` (above the container as well). Round m137A: the kit lemmas take
the crossing fact in its K-form (`Call.Value.DWCrossK_m133A`, moved here from
`ExitActWrapKit.lean`), in the killed contexts of the carried context only — the contexts they
read it at, as m133A found for the `⊥` kit; this is what WRAP-DR's good-header gate gives
(`Env.ExitWrapDRGate.crossK_m137A`). -/

/-- Proof-only (round m51): **the crossing fact of a dead wrap** written at `R` in `root`: each
    mutable borrow crossed by `R` whose lifetimes satisfy `Tr` keeps its content typed, in the
    contexts at least as dead as `Θ`, when the dead wrap is written below it. -/
def Value.DWCrossAt_m51A (D : BC.DeclCtx) (Δ : TyVarCtx) (Tr : Lifetime → Option Lifetime → Prop)
    (Θ : BC.LftCtx) (root : Value) (R : PathElems) (d : Value) : Prop :=
  ∀ (R₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), R = R₁ ++ .deref :: P₂ → Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write w P₂ d w' → Tr α₀ α → ∀ G : BC.LftCtx, BC.Ctx.Le Θ G →
      HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- Fewer tracked borrows and a deader context keep the crossing fact. -/
theorem Value.DWCrossAt_m51A.mono {Tr Tr' : Lifetime → Option Lifetime → Prop}
    {Θ Θ' : BC.LftCtx} {root d : Value} {R : PathElems}
    (h : Value.DWCrossAt_m51A D Δ Tr Θ root R d) (hT : ∀ a α, Tr' a α → Tr a α)
    (hΘ : BC.Ctx.Le Θ Θ') : Value.DWCrossAt_m51A D Δ Tr' Θ' root R d :=
  fun R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ ht G hG =>
    h R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ (hT α₀ α ht) G (hΘ.trans hG)

/-- Proof-only (round m133A, design KEEP; moved here from `ExitActWrapKit.lean` in round m137A):
    **the crossing fact in the killed contexts of `Θ`** —
    `Call.Value.DWCrossAt_m51A` with its contexts restricted to the killed contexts of `Θ` (what
    the keep lemmas give, `Env.ActCrossKeptT_m131A`): each mutable borrow crossed by `R` whose
    lifetimes satisfy `Tr` keeps its content typed in every `Θ.killOpt b` when `d` is written below
    it. -/
def Value.DWCrossK_m133A (D : BC.DeclCtx) (Δ : TyVarCtx) (Tr : Lifetime → Option Lifetime → Prop)
    (Θ : BC.LftCtx) (root : Value) (R : PathElems) (d : Value) : Prop :=
  ∀ (R₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), R = R₁ ++ .deref :: P₂ → Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write w P₂ d w' → Tr α₀ α → ∀ b : Option Lifetime,
      HasType D Δ (Θ.killOpt b) ∅ w τ_p → HasType D Δ (Θ.killOpt b) ∅ w' τ_p

/-- A typing kept in every killed context of `Θ` is kept in every killed context of a context
    equivalent to `Θ` (round m133A). -/
theorem HasType.keepK_m133A {Θ G : BC.LftCtx} (h₁ : BC.Ctx.Le Θ G) (h₂ : BC.Ctx.Le G Θ)
    {w w' : Value} {τ : BC.Ty}
    (hk : ∀ b : Option Lifetime, HasType D Δ (Θ.killOpt b) ∅ w τ →
      HasType D Δ (Θ.killOpt b) ∅ w' τ) (b : Option Lifetime)
    (ht : HasType D Δ (G.killOpt b) ∅ w τ) : HasType D Δ (G.killOpt b) ∅ w' τ :=
  HasType.mono (h₁.kill b) (hk b (HasType.mono (h₂.kill b) ht))

/-- The K-form for every crossed borrow gives it for any family (round m137A). -/
theorem Value.DWCrossK_m133A.any_m137A {Θ : BC.LftCtx} {root d : Value} {R : PathElems}
    (h : Value.DWCrossK_m133A D Δ (fun _ _ => True) Θ root R d)
    (Tr : Lifetime → Option Lifetime → Prop) : Value.DWCrossK_m133A D Δ Tr Θ root R d :=
  fun R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ _ =>
    h R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR h₁ h₂ trivial

/-- **A mutable borrow not visible across a dead-wrap insertion at `⟨p, R⟩`** (the dead-wrap,
    container-agnostic twin of `Call.EnvWrite.wrapAt_back`): one of the source at a position
    of the same binding, not visible, as far out of the current frame, whose folded ancestors
    hiding a lifetime remain, inside a folded value not hiding a lifetime only if the source is;
    its content is the source's or, if `R` crosses it, the source's with the dead wrap written
    below. `R` itself is not visible (`hnvR`). -/
theorem EnvWrite.deadWrap_back_m51A {E E' : Env} {p : Nat} {R : PathElems} {root n d : Value}
    (hdw : d.DeadWrapOf n) (hl : E.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite E ⟨p, R⟩ d E') (hnvR : ¬ root.VisibleAlong R)
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ E'.VisiblePath q) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      ¬ E.VisiblePath q₀ ∧ (E'.OutsideCurFrame q → E.OutsideCurFrame q₀) ∧
      (∀ a, E.InsideFoldedHiding q₀ a → E'.InsideFoldedHiding q a) ∧
      (∀ a, E'.InsideFoldedNotHiding q a → E.InsideFoldedNotHiding q₀ a) ∧
      (w = w₀ ∨ ∃ R₁ P₂, R = R₁ ++ .deref :: P₂ ∧
        Read root R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ Write w₀ P₂ d w) := by
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hout : ∀ ρ ρ' : Path, ρ'.pos = ρ.pos → E'.OutsideCurFrame ρ → E.OutsideCurFrame ρ' := by
    intro ρ ρ' hp ho
    unfold Env.OutsideCurFrame at ho ⊢
    rw [hlen] at ho
    rw [hp]
    exact ho
  rcases EnvWrite.insertDW_back hdw (.base hl hrn) hw hx with ⟨T', rfl, hx₀, hIFH, hIFNH⟩ |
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

/-- **The clauses below any path after a dead wrap** (the dead-wrap twin of
    `Call.Env.CallerKillStepsBelow.of_wrapAtCT`), from the source's (`EnvWrite.deadWrap_back_m51A`):
    a borrow crossed by the wrap is retyped by the crossing fact (`hcross`; round m137A: the
    K-form, in the killed contexts of `Θ`), `Θ` equivalent to the clauses' context (`hΘ`,
    `hΘ'`). -/
theorem Env.CallerKillStepsBelow.of_deadWrap_m51A {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {p : Nat} {R : PathElems} {root n d : Value}
    {Θ : BC.LftCtx} (hdw : d.DeadWrapOf n) (hpre : Env.KillStepsOutside D Δ Γ F X E)
    (hl : E.lookup p = some root) (hrn : Read root R n) (hw : EnvWrite E ⟨p, R⟩ d E')
    (hnvR : ¬ root.VisibleAlong R)
    (hcross : Value.DWCrossK_m133A D Δ (fun α₀ _ => α₀ ∈ F) Θ root R d)
    (hΘ : BC.Ctx.Le Θ (Γ.extend X [])) (hΘ' : BC.Ctx.Le (Γ.extend X []) Θ) (π : Path) :
    Env.CallerKillStepsBelow D Δ Γ F X E' π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF hfr hfold
  obtain ⟨q₀, w₀, hx₀, hnv₀, hout₀, hIFH, hIFNH, hcase⟩ :=
    EnvWrite.deadWrap_back_m51A hdw hl hrn hw hnvR hx hnv
  obtain ⟨hlive, hkill⟩ := hpre q₀ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  have htr : ∀ b : Option Lifetime, HasType D Δ ((Γ.extend X []).killOpt b) ∅ w₀ τ_p →
      HasType D Δ ((Γ.extend X []).killOpt b) ∅ w τ_p := by
    rcases hcase with rfl | ⟨R₁, P₂, hR, hr₁, hw₁⟩
    · exact fun _ h => h
    · exact HasType.keepK_m133A hΘ hΘ' (hcross R₁ P₂ ℓ α₀ α τ_p_0 τ_p w₀ w hR hr₁ hw₁ hF)
  exact ⟨fun hc => htr none (hlive (hc.imp_right (hIFNH α₀))),
    fun ha => htr (some α₀) (hkill ha)⟩

/-- **The outer-view clauses below any path after a dead wrap** (the dead-wrap twin of
    `Call.Env.CallerKillStepsVBelow.of_wrapAtCT`), the crossing fact in the killed contexts of the
    clauses' context `Θ` (round m137A: the K-form). -/
theorem Env.CallerKillStepsVBelow.of_deadWrap_m51A {Pr : Lifetime → Lifetime → Prop}
    {Θ : BC.LftCtx} {E E' : Env} {p : Nat} {R : PathElems} {root n d : Value}
    (hdw : d.DeadWrapOf n) (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hl : E.lookup p = some root) (hrn : Read root R n) (hw : EnvWrite E ⟨p, R⟩ d E')
    (hnvR : ¬ root.VisibleAlong R)
    (hcross : Value.DWCrossK_m133A D Δ (fun α₀ α => ∃ a, α = some a ∧ Pr α₀ a) Θ root R d)
    (π : Path) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnv hout hP
  obtain ⟨q₀, w₀, hx₀, hnv₀, hout₀, -, -, hcase⟩ :=
    EnvWrite.deadWrap_back_m51A hdw hl hrn hw hnvR hx hnv
  have h₀ := hpre q₀ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨R₁, P₂, hR, hr₁, hw₁⟩
  · exact h₀
  · exact hcross R₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w₀ w hR hr₁ hw₁ ⟨a, rfl, hP⟩ (some a) h₀

/-- The binding `root` written at depth `k`: the frames at depth `k` read `root` at the shifted
    position and write the dead wrap there. -/
theorem EnvWrite.deadWrap_iterate_m51A {Ω Ω' : Env} {p : Nat} {R : PathElems}
    {root n d out : Value} (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R d out) (hE : Ω' = Ω.update p out) (k : Nat) {π' : Path}
    (hp : π'.pos + Env.outOffset k Ω = p) :
    (Env.outFrames^[k] Ω).lookup π'.pos = some root ∧
      EnvWrite (Env.outFrames^[k] Ω) ⟨π'.pos, R⟩ d (Env.outFrames^[k] Ω') := by
  obtain ⟨hr₀, -⟩ := EnvWrite.iterate_outFrames_at (π := ⟨p, []⟩) (π' := ⟨π'.pos, []⟩)
    (.base hl (.base rfl rfl)) (.base hl (.base rfl rfl) hE) k hp rfl
  obtain ⟨-, hw'⟩ := EnvWrite.iterate_outFrames_at (π := ⟨p, R⟩) (π' := ⟨π'.pos, R⟩)
    (.base hl hrn) (.base hl hwr hE) k hp rfl
  obtain ⟨hl₀, hr₀'⟩ := hr₀
  obtain rfl := Read.det hr₀' (.base rfl rfl)
  exact ⟨hl₀, hw'⟩

/-- **The kill-steps carry across an outer dead wrap** (the dead-wrap twin of
    `Call.Env.KillStepsCarry.outerWrapAtCT`): the binding keeps its BC view (`hto`), so
    `Env.KillStepsCarry.one_write` at the binding reduces the carry to the clauses below it,
    `Env.CallerKillStepsBelow.of_deadWrap_m51A` at each depth whose frames below the current one
    contain the binding. -/
theorem Env.KillStepsCarry.of_deadWrap_m51A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root n d out : Value} {Tr : Lifetime → Prop}
    (hdw : d.DeadWrapOf n) (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R d out) (hE : Ω' = Ω.update p out) (hto : out.toBC = root.toBC)
    (hnvR : ¬ root.VisibleAlong R) (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : Value.DWCrossK_m133A D Δ (fun α₀ _ => Tr α₀) (Env.hctx Ξ.thaw Ω) root R d)
    (hL : ∀ k' a, a ∈ L k' → Env.outOffset (k' + 1) Ω ≤ p → Tr a) :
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
        exact Env.CallerKillStepsBelow.of_deadWrap_m51A hdw hk'.toRun hl' hrn hw' hnvR
          (fun R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ hF₀ =>
            hcross R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁
              (hL k' α₀ (Finset.mem_sdiff.mp (hF hF₀)).1 hoff))
          (Env.hctx_thaw_le_run Ξ Ω) (Env.hctx_run_le_thaw rfl) π'

/-- **The outer-view kill-steps carry across an outer dead wrap** (the dead-wrap twin of
    `Call.Env.KillStepsCarryV.outerWrapAtCT`). -/
theorem Env.KillStepsCarryV.of_deadWrap_m51A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root n d out : Value} {Tr : Lifetime → Prop}
    (hdw : d.DeadWrapOf n) (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hwr : Write root R d out) (hE : Ω' = Ω.update p out) (hto : out.toBC = root.toBC)
    (hnvR : ¬ root.VisibleAlong R) (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : Value.DWCrossK_m133A D Δ (fun α₀ α => Tr α₀ ∨ ∃ b, α = some b ∧ Tr b)
      (Env.hctx Ξ.thaw Ω) root R d)
    (hL : ∀ k' a, a ∈ L k' → Env.outOffset (k' + 1) Ω ≤ p → Tr a) :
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
    exact Env.CallerKillStepsVBelow.of_deadWrap_m51A hdw hk' hl' hrn hw' hnvR
      (fun R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁ ⟨a, ha, hpr⟩ =>
        hcross R₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hR hr₁ hw₁
          ((hPr α₀ a hpr).imp (fun h => hL k' α₀ h.1 hoff) fun h => ⟨a, ha, hL k' a h.1 hoff⟩)) π'

/-- `Value.wrapAt_trackedNodes_lsp` for a dead wrap (round m51): the tracked nodes of the
    rewritten content are nodes of the source at the same path, and each ancestor cover there has
    a forgettable counterpart. The dead wrap has no hard initial lifetime and is a
    forgettability source, so no tracked node is at or below it. -/
theorem Value.deadWrap_trackedNodes_m51A {G : BC.LftCtx} {F : Finset Lifetime} {f c f' d : Value}
    {P : PathElems} (hD : D.WellFormed) (hwfv : f.WeakWellFormed D Δ)
    (hP : f.LoanSpineAlong false P) (hrc : Read f P c) (hdw : d.DeadWrapOf c)
    (hwP : Write f P d f')
    (hcrossF : ∀ P' S y, P = P' ++ S → S ≠ [] → Read f P' y → f.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ F) :
    ∀ {T' : PathElems} {u : Value}, Read f' T' u → f'.ForgetFreeAlong T' →
      (∃ a ∈ u.hardInitLfts, a ∈ F) → (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read f T' u ∧ f.ForgetFreeAlong T' ∧
        ∀ (R₁ : PathElems) (w : Value) (Α : BC.LftSet) (inside : Bool), R₁ <+: T' →
          Read f R₁ w → BC.Forgettable D Δ.toBC G Α inside w.toBC →
          ∃ R₁' w', R₁ <+: R₁' ∧ R₁' <+: T' ∧ Read f' R₁' w' ∧
            ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ.toBC G Α' inside' w'.toBC := by
  intro T' u hu hff hob _
  have hkk : ∀ e c', d.childAt e = some c' → e = .bot ∧ c' = c := fun _ _ he => hdw.childAt he
  rcases Write.read_back_insert hwP hkk hrc hu with ⟨rfl, rfl⟩ | ⟨T, rfl, -⟩ |
    ⟨hPT, x, hx, hxu⟩
  · obtain ⟨a, ha, -⟩ := hob
    rw [hdw.forgetSource.2] at ha
    exact absurd ha (Finset.notMem_empty a)
  · exfalso
    have hb := Value.forgetFreeAlong_append_read hff hwP.readback
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb
    · simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at hb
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
      refine ⟨hx, hffs, ?_⟩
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

/-- **The covers across an outer dead wrap below a content container** (the dead-wrap,
    container-agnostic twin of `Call.Env.RevealCarry.outerWrapAt_lsp`): the container `K` at
    `⟨p, Q⟩` (a folded value or an activated node) has its child `cK` at `ek` rewritten into
    `cK'`, the dead wrap written at a loan-spine path `P` of `cK`
    (`Env.RevealPayload.childRewrite`, `Value.deadWrap_trackedNodes_m51A`), given that the
    crossed nodes above the wrapped one have no hard initial lifetime tracked at a depth whose
    frames contain the binding (`hcrossF`). -/
theorem Env.RevealCarry.of_deadWrap_m51A {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {K K' cK cK' n d : Value} {ek : PathElem}
    (hD : D.WellFormed) (hr : EnvRead Ω ⟨p, Q⟩ K) (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω')
    (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK) (hwK : Write K [ek] cK' K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P)
    (hrc : Read cK P n) (hdw : d.DeadWrapOf n) (hwP : Write cK P d cK')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcrossF : ∀ (k : Nat), Env.outOffset k Ω ≤ p → ∀ (P' S : PathElems) (y : Value),
      P = P' ++ S → S ≠ [] → Read cK P' y → cK.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∉ L k) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.RevealCarry.of_write hr hw (by rw [hW]; exact BC.Ctx.Le.refl _)
    fun k _ _ hF hp' _ hr' hw' hp => Env.RevealPayload.envWrite hr' hw'
      fun _ _ hl hrd hwr => hp.childRewrite hl hrd hct hKc hwK hwr
        fun hu hff hob hmb => .inl (Value.deadWrap_trackedNodes_m51A hD hwfv hP hrc hdw hwP
          (fun P' S y hS hSn hy hff' a ha haF =>
            hcrossF k (by have := hp'; simp only at this; omega) P' S y hS hSn hy hff' a ha
              (hF haF)) hu hff hob hmb)

/-- **The outer forms across an outer dead wrap** (the dead-wrap, container-agnostic twin of
    `Call.Env.OuterFormsCarry.outerWrapAt_oftCT`): a subject below the new dead borrow is the
    source's one `.bot` shallower (`EnvWrite.insertDW_back`); a subject off the wrapped path is
    the source's; a subject crossed by the wrap is retyped by the crossing fact `hcross` (at
    forms' context `Γ.thaw^Ω`; round m137A: the K-form, read at the unkilled context). The hidden
    lifetimes and the anchor pairs are kept. -/
theorem Env.OuterFormsCarry.of_deadWrap_m51A {L : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {R : PathElems} {root n d : Value}
    (hdw : d.DeadWrapOf n) (hl : Ω.lookup p = some root) (hrn : Read root R n)
    (hw : EnvWrite Ω ⟨p, R⟩ d Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcross : Value.DWCrossK_m133A D Δ (fun α₀ α => α = none ∧ α₀ ∈ Ω.hidden) (Env.hctx Ξ.thaw Ω)
      root R d) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]) hu
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [ha])
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → Ω'.InsideFoldedHidingChain q' α₀ := fun hT hi =>
    Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro k' F _ hf
  rw [hctx]
  have hreach : Ω.reach F ⊆ Ω'.reach F :=
    Env.reach_mono_of_anchors subset_rfl fun q hq => by rw [ha]; exact hq
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k' + 1 ≤ Ω.frameDepth q.pos := by rwa [hw.frameDepth_oe2] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := by rwa [hh] at hhid
  rcases EnvWrite.insertDW_back hdw (.base hl hrn) hw hq with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne, w₀, hx₀, hcase⟩
  · exact (hf ((⟨p, R⟩ : Path) ++ T') ℓ α₀ τ_p_0 τ_p w hd₀ hx₀
      (fun hi => hex (hchain hIFH hi)) hhid₀).imp_right
      fun hz => Finset.union_subset_union subset_rfl hreach hz
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
    hex (hchain (fun β => (hw.insideFoldedHiding_iff q hne).mpr) hi)
  refine (hf q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hx₀ hex₀ hhid₀).imp (fun ht => ?_)
    fun hz => Finset.union_subset_union subset_rfl hreach hz
  rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
  · exact ht
  obtain ⟨qp, R₁⟩ := q
  have hpos : p = qp := congrArg Path.pos hπ
  subst hpos
  have hR : R = R₁ ++ .deref :: P₂ := congrArg Path.projs hπ
  obtain ⟨hl₀, hr₀⟩ := hx₀
  obtain rfl := Option.some.inj (hl₀.symm.trans hl)
  exact hcross R₁ P₂ ℓ α₀ none τ_p_0 τ_p w₀ w hR hr₀ hwr ⟨rfl, hhid₀⟩ none ht

/-- **`Call.Env.KillCarry` across an outer dead wrap below a content container** (round m51;
    round m137A: any crossing, given its K-form): the container `K` at `Q` of the binding `root`
    keeps its BC view, its child `cK` at `ek` is rewritten into `cK'` by the dead wrap `d` of
    the node `n` at the loan-spine path `P` of `cK`, no node strictly above `n` in `cK` has a
    hard initial lifetime (`hhi`), and every crossed borrow keeps, with its new content, its
    typings in the killed contexts of the carried context `Ξ.thaw^Ω` (`hcrossK`; round m51 asked
    the crossed BC contents unchanged, `Value.DWCrossKeep_m51A`, deleted in round m137A). The
    kill-steps and the outer-view kill-steps by `Env.KillStepsCarry.of_deadWrap_m51A` /
    `Env.KillStepsCarryV.of_deadWrap_m51A`, the covers by `Env.RevealCarry.of_deadWrap_m51A`,
    the frozen hidden lifetimes by `Env.FrzCarry.walk`, the outer forms by
    `Env.OuterFormsCarry.of_deadWrap_m51A`. -/
theorem Env.KillCarry.of_deadWrap_m51A {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω : Env}
    {p : Nat} {Q P : PathElems} {root out K K' cK cK' n d : Value} {ek : PathElem}
    (hD : D.WellFormed) (hl : Ω.lookup p = some root) (hrK : Read root Q K)
    (hwRoot : Write root Q K' out) (hct : K.IsContentContainer) (hKc : K.childAt ek = some cK)
    (hwK : Write K [ek] cK' K') (hwKP : Write K (ek :: P) d K')
    (hwfv : cK.WeakWellFormed D Δ) (hP : cK.LoanSpineAlong false P) (hrc : Read cK P n)
    (hdw : d.DeadWrapOf n) (hwP : Write cK P d cK')
    (hnvR : ¬ root.VisibleAlong (Q ++ ek :: P))
    (hh : (Ω.update p out).hidden = Ω.hidden) (ha : (Ω.update p out).anchors = Ω.anchors)
    (hhi : ∀ P' S y, P = P' ++ S → Read cK P' y → y.hardInitLfts = ∅)
    (hcrossK : Value.DWCrossK_m133A D Δ (fun _ _ => True) (Env.hctx Ξ.thaw Ω) root
      (Q ++ ek :: P) d) :
    Env.KillCarry D Δ L Φ Ξ Ω Ξ (Ω.update p out) := by
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update p out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hrn : Read root (Q ++ ek :: P) n := hrK.append (Read.cons_iff.mpr ⟨cK, hKc, hrc⟩)
  have hwr : Write root (Q ++ ek :: P) d out := Write.append hrK hwKP hwRoot
  have hto : out.toBC = root.toBC := Write.toBC_through_deep hwr hrK hct
  have hrE : EnvRead Ω ⟨p, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨p, Q⟩ K' (Ω.update p out) := .base hl hwRoot rfl
  have hwN : EnvWrite Ω ⟨p, Q ++ ek :: P⟩ d (Ω.update p out) := .base hl hwr rfl
  have hct' : K'.IsContentContainer := (hwK.isContentContainer_cons).mpr hct
  exact Env.KillCarry.ofOld
    ⟨Env.KillStepsCarry.of_deadWrap_m51A (Tr := fun _ => True) hdw hl hrn hwr rfl hto hnvR
        (hctx Ξ).symm (hcrossK.any_m137A _) (fun _ _ _ _ => trivial),
      Env.RevealCarry.of_deadWrap_m51A hD hrE hwE hct hKc hwK hwfv hP hrc hdw hwP (hctx Ξ.thaw)
        (fun _ _ P' S y hS _ hy _ a ha' => by
          rw [hhi P' S y hS hy] at ha'
          exact absurd ha' (Finset.notMem_empty a)),
      Env.FrzCarry.walk hrE hct' hwE (fun q hq => by rw [ha]; exact hq),
      .ofReal (Env.KillStepsCarryV.of_deadWrap_m51A (Tr := fun _ => True) hdw hl hrn hwr rfl hto
        hnvR (hctx Ξ.thaw) (hcrossK.any_m137A _) (fun _ _ _ _ => trivial)),
      Env.AnchCarryP_m155I.of_update_m167B hl (fun _ => by
          rcases hdw with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
          · exact Value.AnchRootStep_m167B.of_write hrn hwr (by rw [hto])
              (by simp [Value.initLfts]) (Value.AnchStep_m155I.leaf_m158I hrn hwr
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial))
          · exact Value.AnchRootStep_m167B.of_write hrn hwr (by rw [hto])
              (by simp [Value.initLfts]) (Value.AnchStep_m155I.leaf_m158I hrn hwr
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial)))
        (fun q hq => by rw [ha]; exact hq)⟩
    (Env.OuterFormsCarry.of_deadWrap_m51A hdw hl hrn hwN hh ha (hcrossK.any_m137A _))

end Call

end BorrowCheck.LLBCA

end
