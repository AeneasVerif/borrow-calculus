module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR

/-!
# The End exit's activated W-DR candidate (round m157A)

The W-DR twin of `ExitLiveCand.lean` (round m150D's activated WRAP candidate), a second
mechanized slice of the residue row `Env.ActOtherOpen.rest`:

* `Env.DrCrossGoodAt_wdr.of_hasType_m157A`: **the good case of the W-DR gate is the plain
  crossing typing** — `Env.DrCrossGoodAt_wdr` is an existential over the re-checked value it is
  read from, and the crossed borrow itself, read at `[]` and compared with `&α mut(τ_p | τ_p)` at
  the empty index, is a witness as soon as its new content is typed at its promise (and the
  borrow's view is well formed). So `Env.ExitWrapDRGate` is no good-header restriction: it is the
  K-form crossing fact in the killed contexts of `Γ^Ω` (the converse of
  `Env.ExitWrapDRGate.crossK_m137A`).
* `Env.ExitWrapDRGate.of_actKept_m157A`: **(K) gives the gate** for the dead wrap of a node at a
  loan-spine path of an activated node's content: a crossed borrow whose BC content changes is
  strictly above the wrapped node in the content (`EnvWrite.mutBorrow_notKept_cases`; the borrows
  of the dead wrap are the wrapped node's, which has no `⊥` child), where (K) keeps its typings.
* `Env.ActWDRCand_m157A`, `Env.ActHasWDRCandAt_m157A`: the W-DR candidate (the data of an
  `Env.ExitWrapDRStepAct` that the activated context does not give, with (K)); the intended
  instance is a dead-imaged forgettable crossed borrow on the violator's path (crate KG-A's `X1`,
  `reports/bc3-wI-m134.md`).
* `Env.ExitWrapDRStepAct.of_wdrCand_m157A`: a candidate is an `Env.ExitWrapDRStepAct`; with (K)
  it is gated (`Env.ExitWrapDRStepG`), the walk's sixth outcome (assembled in `ExitLive.lean`,
  `Env.exitLiveWalk_actWDRCand_m157A`).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The good case of the W-DR gate is the crossing typing** (round m157A): the crossed borrow
    itself, read at `[]` in itself, re-checked against `&α mut(τ_p | τ_p)` at the empty index
    (Subtype-MutableBorrow with the new content typed at the promise), is a witness of
    `Env.DrCrossGoodAt_wdr`: structural path `[]`, good header `τ_p ≤ τ_p`, no Dead-Right crossing
    (the congruence's premises hold), empty filtered index. -/
theorem Env.DrCrossGoodAt_wdr.of_hasType_m157A {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {G : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC)
    (ht : HasType D Δ G ∅ w τ_p) : Env.DrCrossGoodAt_wdr D Δ G α τ_p w := by
  have hto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    simp [Value.toBC]
  have hwf' := hwf
  rw [hto] at hwf'
  obtain ⟨-, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwf'
  have htf : BC.SubtypeTF D Δ.toBC G (BC.LftSet.filterLe G α ∅) w.toBC τ_p := by
    rw [BC.LftSet.filterLe_empty]
    exact BC.Subtype.toTransFree hD hwc ht
  have hsub : BC.SubtypeTF D Δ.toBC G ∅ (.mutBorrow α τ_p w.toBC) (.mutBorrow α τ_p τ_p) :=
    .mutBorrow rfl rfl .refl (.refl rfl) htf hwp
  refine ⟨G, ∅, .mutBorrow ℓ α₀ α τ_p_0 τ_p w, .mutBorrow α τ_p τ_p, [], ℓ, α₀, τ_p_0,
    BC.Ctx.Le.refl G, hwf, by rw [hto]; exact hsub.toSubtype, .base rfl rfl, trivial,
    ⟨α, τ_p, τ_p, .nil, (BC.SubtypeTF.refl rfl).toSubtype⟩, ?_, ?_⟩
  · rw [hto]
    rintro ⟨Q₁, Q₂, a, b, p, c, p', c', hQ, h₁, h₂, -, hn⟩
    have hQ₁ : Q₁ = [] := by
      cases Q₁ with
      | nil => rfl
      | cons e Q₁ =>
          simp only [PathElems.toBCS, List.nil_append, List.cons_append, List.cons.injEq] at hQ
          obtain ⟨-, hQ⟩ := hQ
          exact absurd hQ.symm (by simp)
    subst hQ₁
    have e₁ := h₁.det .nil
    have e₂ := h₂.det .nil
    simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at e₁ e₂
    obtain ⟨rfl, rfl, rfl⟩ := e₁
    obtain ⟨rfl, rfl, rfl⟩ := e₂
    exact hn ⟨.refl, .refl rfl, by simpa only [BC.Ty.alphaS] using htf, hwp⟩
  · intro x hx
    rw [hto] at hx
    simp only [BC.Ty.alphaS, PathElems.toBCS, BC.LftSet.filterLe_empty] at hx
    simp at hx

/-- **(K) gives the W-DR gate** (round m157A; the W-DR twin of `Env.fksFresh_actWrapKept_m150D`'s
    crossed-borrow case): the dead wrap `d` of the node `n` at the path `P` of the content `c` of
    the activated node `u` read at `Q` in the binding `i`. A mutable borrow of the new environment
    whose BC content changed (`EnvWrite.mutBorrow_notKept_cases`) is either in the dead wrap —
    impossible: its borrows are `n`'s, below `.bot`, and `n` has no `⊥` child (`hcb`), so no
    borrow was read at that position before — or strictly above `n` in `c`, crossed by `P`, where
    (K) keeps its typing in every killed context of `Γ^Ω`; the good case is then the degenerate
    witness `Env.DrCrossGoodAt_wdr.of_hasType_m157A`. -/
theorem Env.ExitWrapDRGate.of_actKept_m157A {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root out u c c' n d : Value} {Q P : PathElems} {τ_s : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hrc : Read c P n) (hwP : Write c P d c')
    (hdw : d.DeadWrapOf n) (hcb : n.childAt .bot = none)
    (hwfo : ∀ (S : PathElems) (v : Value), Read out S v → v.WeakWellFormed D Δ)
    (hkT : Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) :
    Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out) := by
  intro π₀ n₀ d₀ _ _ _ q ℓ α₀ α τ_p_0 τ_p w w₀ P₂ hr' hr₀ _ _ hne b ht
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : u.IsContentContainer := (Value.actStored_contentContainer hs c').1
  have hwE : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ d (Ω.update i out) := .base hl hwAll rfl
  have hget₁ : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget₁]
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := P) rfl hrK hctK hr'
      hne with ⟨S, rfl, hn⟩ | ⟨hqpos, -, S, S', hSne, hproj, hq'⟩
  · /- in the dead wrap: below its `.bot` edge, at a position `n` does not have -/
    exfalso
    cases S with
    | nil =>
        have he := Read.det hn (.base rfl rfl)
        rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
        · cases he
        · cases he
    | cons e T =>
        obtain ⟨y, hy, -⟩ := Read.cons_iff.mp hn
        have he : e = .bot := by
          rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
          · cases e with
            | bot => rfl
            | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hy
          · cases e with
            | bot => rfl
            | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hy
        subst he
        cases hr₀ with
        | base hl' hr'' =>
            simp only [Path.append_pos, Path.append_projs] at hl' hr''
            rw [hl] at hl'
            cases hl'
            obtain ⟨y', hy', hy'r⟩ := Read.split hr''
            cases Read.det hy' hrAll
            obtain ⟨z, hz, -⟩ := Read.cons_iff.mp hy'r
            rw [hcb] at hz
            cases hz
  · /- strictly above `n` in `c`: kept by (K) -/
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hproj hq'
    subst hqpos hq'
    have hPS : P = S' ++ S := by
      simp only [List.append_assoc, List.cons_append] at hproj
      exact (List.cons.inj (List.append_cancel_left hproj)).2
    have hrq : Read root (Q ++ .loan :: S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
      cases hr₀ with
      | base hl' hr'' =>
          rw [hl] at hl'
          cases hl'
          exact hr''
    have hrq' : Read out (Q ++ .loan :: S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      cases hr' with
      | base hl' hr'' =>
          rw [hl₁] at hl'
          cases hl'
          exact hr''
    have hcS : Read c S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
      obtain ⟨y, hy, hyr⟩ := hrq.split
      cases Read.det hy hrK
      obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
      rw [hc] at hc₁
      cases hc₁
      exact hcr
    rw [hPS] at hwAll
    have hwAll' : Write root ((Q ++ .loan :: S') ++ S) d out := by
      simpa only [List.append_assoc, List.cons_append] using hwAll
    obtain ⟨v₁, v₁', hr₁, hw₁, hw₂⟩ := Write.split hwAll'
    cases Read.det hr₁ hrq
    cases Read.det (Write.readback hw₂) hrq'
    obtain ⟨e, S₂, rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨u₁, hu₁, hww, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    simp only [Value.mutBorrow.injEq] at hu₁
    obtain ⟨-, -, -, -, -, rfl⟩ := hu₁
    have hcS' : Read c' S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      Read.write_cross_m133A hcS (hPS ▸ hwP) hww
    exact Env.DrCrossGoodAt_wdr.of_hasType_m157A hD (hwfo _ _ hrq').toBCWF
      (hkT S' S₂ ℓ α₀ α τ_p_0 τ_p w₀ w hPS hcS hcS' trivial b ht)

/-- Proof-only (round m157A): **one W-DR candidate** of the End exit's activated content (the
    W-DR twin of `Env.ActWrapCand_m147D`): the dead wrap `d` of the node `n` at the loan-spine path
    `P` of the content `c` of the activated node read at `Q` in `root` (stored type `τ_s`), with
    the LLBCα leaf (`n ≤ d`, Subtype-MutableBorrow/SharedBorrow-Dead-Right), `d` well formed and
    valid, the test (R) — the activated node's re-check after the wrap —, no hard initial
    lifetime on the path (the wrapped node included), and (K) — every mutable borrow crossed by
    `P` keeps its typings in every killed context of `Γ^Ω`. The intended instance is a
    dead-imaged forgettable crossed borrow on the violator's path (crate KG-A's `X1`,
    `reports/bc3-wI-m134.md`). -/
def Env.ActWDRCand_m157A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (c : Value) (τ_s : BC.Ty) (P : PathElems) (n d c' : Value) :
    Prop :=
  c.LoanSpineAlong false P ∧ Read c P n ∧ d.DeadWrapOf n ∧ Write c P d c' ∧
  (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
    (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Λ n d) ∧
  d.WellFormed D Δ (Env.hctx Γ Ω)
    (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
  d.AllValidLifetimes (Env.hctx Γ Ω) ∧
  /- (R) -/
  BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
  (∀ P' S y, P = P' ++ S → Read c P' y → y.hardInitLfts = ∅) ∧
  /- (K) -/
  Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P

/-- Proof-only (round m157A): **some prefix of the violator's path `P'` carries a W-DR
    candidate**. Its negation is the hypothesis `hncd` of the residue row
    `Env.ActOtherOpen.rest`. -/
def Env.ActHasWDRCandAt_m157A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (u c : Value) (P' : PathElems) : Prop :=
  ∃ (P S : PathElems) (τ_s : BC.Ty) (n d c' : Value),
    P' = P ++ S ∧ u.actStored = some τ_s ∧ Env.ActWDRCand_m157A D Δ Γ Ω root Q c τ_s P n d c'

/-- **A W-DR candidate is a gated `Env.ExitWrapDRStepAct`** (round m157A): the candidate's data,
    the activated node's context and a mutable borrow held by `n` off a `⊥` (the measure) give
    the step; (K) gives its gate (`Env.ExitWrapDRGate.of_actKept_m157A`, the values of the new
    binding well formed by `Env.ExitWrapDRStepAct.reorg`). Round m243A: the step records the kept
    form (K) as its current-frame clause; the result is the step with its gate (the walk wraps it
    into `Env.ExitWrapDRStepG`, the fold pass reads the gate). -/
theorem Env.ExitWrapDRStepG.of_wdrCand_m157A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) {i : Nat} {x : String}
    {root out : Value} {Q : PathElems} {u c c' : Value} {τ_s : BC.Ty} {P : PathElems}
    {n d : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hcand : Env.ActWDRCand_m157A D Δ Γ Ω root Q c τ_s P n d c')
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    Env.ExitWrapDRStep D Δ Γ Ω (Ω.update i out) ∧ Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hP, hrc, hdw, hwP, hleaf, hdwf, hdal, hre, hhf, hkT⟩ := hcand
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hstep : Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hdw,
      hwP, hleaf, hdwf, hdal, hre, hhf, hmb, fun _ => .inl hkT, rfl⟩
  obtain ⟨-, hwf', -, -, -, -, -, -⟩ :=
    hstep.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  have hget₁ : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hmem₁ : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget₁
  have hwfo : ∀ (S : PathElems) (v : Value), Read out S v → v.WeakWellFormed D Δ :=
    fun S v hr => ((hwf'.bindingsWf _ hmem₁).weak hD).read hr
  obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, -⟩ := hmb
  exact ⟨.inl hstep, Env.ExitWrapDRGate.of_actKept_m157A hD hget hrK hwK hs hc hrc hwP hdw
    (Value.not_bot_of_read_mutBorrow hR hbR) hwfo hkT⟩

/-! ### Round m243A (CUR-5): the W-DR gate asked in outer frames only -/

/-- A dead wrap is not the node it wraps. -/
theorem Value.DeadWrapOf.ne_m243A {d n : Value} (hd : d.DeadWrapOf n) : d ≠ n := by
  rcases hd with ⟨β, p, c, rfl⟩ | ⟨β, p, rfl⟩
  · intro h
    have h₁ := congrArg sizeOf h
    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at h₁
    omega
  · intro h
    have h₁ := congrArg sizeOf h
    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at h₁
    omega

/-- **The binding of a dead-wrap write** (round m243A): a dead wrap reaching `Ω.update i out` from
    `Ω` writes in the binding `i`: any other binding is unchanged by the update, and a dead wrap
    written in an unchanged binding would read back the node it wraps. -/
theorem EnvWrite.deadWrap_pos_m243A {Ω : Env} {i : Nat} {out : Value} {π : Path} {n d : Value}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π d (Ω.update i out)) (hdw : d.DeadWrapOf n) :
    π.pos = i := by
  by_contra hne
  obtain ⟨hl, hW, he⟩ := hw
  obtain ⟨hl₀, hr₀⟩ := hr
  rw [hl] at hl₀
  cases hl₀
  have h₁ : (Ω.update i out).lookup π.pos = Ω.lookup π.pos := Env.lookup_update_ne (Ne.symm hne)
  rw [he, Env.lookup_update_self hl, hl] at h₁
  cases h₁
  exact hdw.ne_m243A (Read.det hW.readback hr₀)

/-- **The frame split of a W-DR step** (round m243A, CUR-5): a W-DR step is gated, or it is a
    current-frame step with (CF) at its position (`Env.ExitWrapDRCurW_m243A`), or every dead-wrap
    write reaching its target is in an outer frame. In the current frame the step's recorded
    clause gives (K), hence the gate (`Env.ExitWrapDRGate.of_actKept_m157A`), or (CF). -/
theorem Env.ExitWrapDRStep.gateOrCur_m243A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
    Env.ExitWrapDRGate D Δ Γ Ω Ω' ∨ Env.ExitWrapDRCurW_m243A Γ Ω Ω' ∨
      ∀ (π : Path) (n d : Value), EnvRead Ω π n → EnvWrite Ω π d Ω' → d.DeadWrapOf n →
        Ω.OutsideCurFrame π := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, hwf', -⟩ := h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, -,
      hrM, hdw, hwP, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, -⟩, hcl, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, -, hrK, hwK,
      -, -, hrM, hdw, hwP, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, -⟩, hcl, rfl⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    by_cases hi : Ω.curFrame.bindings.length ≤ i
    · refine .inr (.inr fun π n₀ d₀ hr hw hdw₀ => ?_)
      unfold Env.OutsideCurFrame
      rw [EnvWrite.deadWrap_pos_m243A hr hw hdw₀]
      exact hi
    rcases hcl hi with hkT | hcf
    · have hget₁ : (Ω.update i out).bindings[i]? = some (.named x, out) := by
        rw [Env.bindings_update Ω i out hget]
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
      have hmem₁ := List.mem_of_getElem? hget₁
      exact .inl (Env.ExitWrapDRGate.of_actKept_m157A hD hget hrK hwK hs hc hrM hwP hdw
        (Value.not_bot_of_read_mutBorrow hR hbR)
        (fun S y hr => ((hwf'.bindingsWf _ hmem₁).weak hD).read hr) hkT)
    · refine .inr (.inl ⟨⟨i, Q ++ .loan :: P⟩, n, d, .base hl hrAll, .base hl hwAll rfl, hdw,
        Value.not_bot_of_read_mutBorrow hR hbR, fun ⟨x', v', hv', hvis⟩ => ?_, hi, hcf⟩)
      change Ω.bindings[i]? = _ at hv'
      rw [hget] at hv'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
      change root.VisibleAlong (Q ++ .loan :: P) at hvis
      have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
      cases u with
      | activatedResBorrow => simp [Value.VisibleAlong] at hu
      | activatedResLoan => simp [Value.VisibleAlong] at hu
      | _ => simp [Value.actStored] at hs
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
    have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) d
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      .fieldAdt rfl hget' rfl rfl hwP
    have hrK₁ : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) m :=
      .fieldAdt rfl hget' rfl hrM
    by_cases hi : Ω.curFrame.bindings.length ≤ i
    · refine .inr (.inr fun π n₀ d₀ hr hw hdw₀ => ?_)
      unfold Env.OutsideCurFrame
      rw [EnvWrite.deadWrap_pos_m243A hr hw hdw₀]
      exact hi
    refine .inr (.inl ⟨⟨i, Q ++ .field k :: P⟩, m, d, .base hl (hrK.append hrK₁),
      .base hl (Write.append hrK hwK₁ hwK) rfl, hdw, Value.not_bot_of_read_mutBorrow hR hbR,
      fun ⟨x', v', hv', hvis⟩ => ?_, hi, hcl hi⟩)
    change Ω.bindings[i]? = _ at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    change root.VisibleAlong (Q ++ .field k :: P) at hvis
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    simp [Value.VisibleAlong] at hu

end BorrowCheck.LLBCA

end
