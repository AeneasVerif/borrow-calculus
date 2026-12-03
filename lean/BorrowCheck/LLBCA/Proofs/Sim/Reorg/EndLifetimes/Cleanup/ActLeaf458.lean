module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterVmlCarry

/-!
# The leaf of AWc: a dead wrap, WRAP-V-RES or DEMOTE (round m458B)

Design `reports/bc3-wI-m452.md` cp. 3–4 (the leaf `Value.ActLeaf_m452I`), corrected by
`reports/bc3-wC-m455.md` cp. 1 (R1 and R2 merged: every reader of the leaf gets the new branches in
the same round; `Value.DeadWrapOf.child_m418B` is false for DEMOTE, its reader takes the
disjunctive form; `measure` restated per leaf). The AWc step (`Env.PostWalkStepAWc_m419I`) writes
at a loan spine of an activated node's content, in place of the node `n`, a leaf `d` with
`d.ActLeaf_m452I n` (`Cleanup/PostWalk.lean`):

* a dead wrap `DMB(…, some n)` / `DSB(…, some n)` (the leaf of rounds m332A–m434B);
* WRAP-V-RES, a virtual mutable loan `VML(ρ, ρ, n, τ_N, [])` over the live reservation `n`
  (LLBCα Subtype-VirtualMutableLoan-Right);
* DEMOTE, the de-reservation `RL(true) ↦ RL(false)` of the live reservation `n`, its content kept
  (LLBCα `Subtype.dresKept_m339A`).

The new leaves are written only in the content of an activated reserved BORROW
(`Value.ActLeafC_m458B`): there an `RL(true)` of the content is never one an activated reserved
loan holds, so DEMOTE lowers the walk measure's second component.

This file proves the leaf-generic facts every reader of the AWc step reads: the nodes and
borrows of the leaf (`.read`, `.borrows`), its anchors (`.acKept`), its unreserved loans
(`Write.resKept_actLeaf_m458B`), its children (`.childOr`, `.notRb`, `.leaf_m211B`), the
variable payloads and the BC view of the written binding (`Env.actLeaf_writeAt_m458B`), and the
position transport of a mutable borrow of the written environment back to the source
(`EnvWrite.insertActLeaf_back_m458B`). Proof-only; no rule or invariant is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The leaf -/

theorem Value.ActLeaf_m452I.dw {d n : Value} (h : d.DeadWrapOf n) : d.ActLeaf_m452I n := .inl h

theorem Value.ActLeafC_m458B.dw {u d n : Value} (h : d.DeadWrapOf n) : Value.ActLeafC_m458B u d n :=
  ⟨.inl h, .inl h⟩

/-- **The nodes of a leaf**: itself, or nodes of the replaced node `n`. -/
theorem Value.ActLeaf_m452I.read {d n x : Value} {R : PathElems} (hd : d.ActLeaf_m452I n)
    (hr : Read d R x) : x = d ∨ ∃ R', Read n R' x := by
  rcases hd with hdw | ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact hdw.read hr
  · cases R with
    | nil => exact .inl (Read.det hr (.base rfl rfl))
    | cons e R' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact .inr ⟨R', hcr⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · cases R with
    | nil => exact .inl (Read.det hr (.base rfl rfl))
    | cons e R' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
        rw [Value.childAt_dresKept_m339A (α := α) (vis := vis) e] at hc
        exact .inr ⟨e :: R', Read.cons_iff.mpr ⟨c, hc, hcr⟩⟩

/-- A leaf is not a variable binding. -/
theorem Value.ActLeaf_m452I.ne_var {d n : Value} (hd : d.ActLeaf_m452I n) (name : String)
    (w : Value) : d ≠ .var name w := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact fun he => by cases he
  · exact fun he => by cases he
  · exact fun he => by cases he
  · exact fun he => by cases he

/-- A leaf is not a borrow. -/
theorem Value.ActLeaf_m452I.not_borrow {d n : Value} (hd : d.ActLeaf_m452I n) :
    (∀ ℓ a₀ a p0 p w, d ≠ .mutBorrow ℓ a₀ a p0 p w) ∧ (∀ ℓ a₀ t₀ a t, d ≠ .shrBorrow ℓ a₀ t₀ a t) := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩

/-- The borrows of a leaf are `n`'s. -/
theorem Value.ActLeaf_m452I.borrows {d n : Value} (hd : d.ActLeaf_m452I n) {R : PathElems}
    {y : Value} (hr : Read d R y) :
    ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read n R' y := by
  rcases hd.read hr with rfl | h
  · exact .inl hd.not_borrow
  · exact .inr h

/-- **A leaf keeps the dead and contained fold anchors** of `n` (a VML checks `n`'s anchors dead
    in `kill ρ`: dead anchors stay dead in a kill). -/
theorem Value.ActLeaf_m452I.acKept {d n : Value} (hd : d.ActLeaf_m452I n) : n.ACKept d := by
  rcases hd with hdw | ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact Value.ACKept.of_anchors hdw.anchors
  · intro Γa hd
    exact ⟨hd, fun hc => ⟨hd.kill (some ρ), hc⟩⟩
  · intro Γa hd
    exact ⟨hd, fun hc => hc⟩

/-- **A leaf keeps the unreserved loans** (DEMOTE adds the de-reserved one). -/
theorem Value.ActLeaf_m452I.resKept {d n : Value} (hd : d.ActLeaf_m452I n) : n.ResKept d := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · intro r hr
    simpa [Value.resFalseLoans] using hr
  · intro r hr
    simpa [Value.resFalseLoans] using hr
  · intro r hr
    simpa [Value.resFalseLoans] using hr
  · exact Value.resKept_dresKept_m339A

/-- A write of a leaf keeps the unreserved loans (`Write.resKept_deadWrap`'s twin). -/
theorem Write.resKept_actLeaf_m458B {w w' n d : Value} {P : PathElems} (hdw : d.ActLeaf_m452I n)
    (hw : Write w P d w') (hr : Read w P n) : w.ResKept w' :=
  hw.resKept_of fun r hr' => by
    obtain rfl := hr'.det hr
    exact hdw.resKept

/-- **The children of a leaf**: `n` itself (a dead wrap's `.bot` child, a VML's `.loan` child) or
    a child of `n` at the same edge (DEMOTE keeps the content). -/
theorem Value.ActLeaf_m452I.childOr {d n : Value} (hd : d.ActLeaf_m452I n) :
    ∀ e c, d.childAt e = some c → c = n ∨ n.childAt e = some c := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · intro e c he
    cases e with
    | bot => exact .inl (by simpa [Value.childAt, eq_comm] using he)
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he
  · intro e c he
    cases e with
    | bot => exact .inl (by simpa [Value.childAt, eq_comm] using he)
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he
  · intro e c he
    cases e with
    | loan => exact .inl (by simpa [Value.childAt, eq_comm] using he)
    | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at he
  · intro e c he
    rw [Value.childAt_dresKept_m339A (α := α) (vis := vis) e] at he
    exact .inr he

/-- A leaf is not a reserved borrow. -/
theorem Value.ActLeaf_m452I.notRb {d n : Value} (hd : d.ActLeaf_m452I n) :
    ∀ res ℓ a₀ α τ_p τs b₀ β g f, d ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f := by
  intro _ _ _ _ _ _ _ _ _ _ he
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · cases he
  · cases he
  · cases he
  · cases he

/-- **A leaf has no visible child and is not an activated reserved loan** (CurAnchWalk211's
    reader). -/
theorem Value.ActLeaf_m452I.leaf_m211B {d n : Value} (hd : d.ActLeaf_m452I n) :
    (∀ e, d.visibleChildAt e = none) ∧
      ∀ a τ_p₁ τ_c₁ β τ_f c, d ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact ⟨fun e => by simp [Value.visibleChildAt], fun _ _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun e => by simp [Value.visibleChildAt], fun _ _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun e => by simp [Value.visibleChildAt], fun _ _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun e => by simp [Value.visibleChildAt], fun _ _ _ _ _ _ he => by cases he⟩

/-- A leaf folds what `n` folds. -/
theorem Value.ActLeaf_m452I.folds {d n : Value} (hd : d.ActLeaf_m452I n) : d.folds = n.folds := by
  rcases hd with hdw | ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact hdw.folds
  · simp [Value.folds]
  · simp [Value.folds]

/-- **The End-exit kit across a leaf** (`Env.ExitKitRest.deadWrapWrite` for any leaf): the leaf's
    pinned borrows and folded values are `n`'s, its dead anchors `n`'s. -/
theorem Env.ExitKitRest.actLeafWrite_m458B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitKitRest D Δ Γ Ω) {π : Path} {n d : Value} (hdw : d.ActLeaf_m452I n)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π d Ω') : Env.ExitKitRest D Δ Γ Ω' := by
  have hpc := h.pmbAnchorsHidden.envRead hr
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr (by rw [hw.hctx_eq hr hdw.folds]) ?_
      (fun _ hd => (hdw.acKept hd).1), Env.PhiFoldExists.envWrite_reads h.phiFoldExists hw ?_⟩
  · intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hq hα
    rcases hdw.read hq with he | ⟨Q', hQ'⟩
    · rcases hdw with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
        ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β', τ_f, τs, rfl, rfl⟩
      · cases he
      · cases he
      · cases he
      · cases he
    · exact hpc Q' ℓ α₀ β τ_p_0 τ_p τ_c u hQ' hα
  · intro Q T m cons hdr τs vs ηs ζ hq
    rcases hdw.read hq with he | ⟨Q', hQ'⟩
    · rcases hdw with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl, -⟩ |
        ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β', τ_f, τs', rfl, rfl⟩
      · cases he
      · cases he
      · cases he
      · cases he
    · cases hr with
      | base hl hrc => exact h.phiFoldExists (π := π ++ Q') (.base hl (hrc.append hQ'))

/-! ### The written binding -/

/-- **The write of a leaf through a content container** (`Env.exitWrapDR_writeAt` for any leaf):
    the BC view of the binding is kept, the outer frames are transported, and every variable
    payload of the new environment was one of the old (the leaf's nodes are itself or `n`'s). -/
theorem Env.actLeaf_writeAt_m458B {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {K K' : Value} {e₀ : PathElem} {P : PathElems} {c old f' d : Value}
    (hdw : d.ActLeaf_m452I old)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q K) (hwK : Write root Q K' out) (hctK : K.IsContentContainer)
    (hctK' : K'.IsContentContainer) (he₀ : e₀ ≠ .var)
    (hKc : K.childAt e₀ = some c)
    (hwK₁ : Write K (e₀ :: P) d K')
    (hwK₀ : Write K [e₀] f' K') (hPf : c.FoldedSpineAlong P) (hrc : Read c P old) :
    out.toBC = root.toBC ∧ Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      ∀ {ρ : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q ++ e₀ :: P) d out := Write.append hrK hwK₁ hwK
  have hrAll : Read root (Q ++ e₀ :: P) old :=
    hrK.append (Read.cons_iff.mpr ⟨c, hKc, hrc⟩)
  have hvar : PathElem.var ∉ Q ++ e₀ :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, Ne.symm he₀, hPf.var_not_mem⟩
  have hwe : Write root (Q ++ [e₀]) f' out := Write.append hrK hwK₀ hwK
  have hto : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  refine ⟨hto, (Call.FrameTransport.of_update hl hto hin).outFrames, fun {ρ name w} hx => ?_⟩
  have hew : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ d (Ω.update i out) := .base hl hwAll rfl
  rcases hew.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u, -, hwu⟩
  · exact ⟨_, hx₀⟩
  · rcases hdw.read hn with he | ⟨R, hR⟩
    · exact absurd he.symm (hdw.ne_var name w)
    · exact ⟨⟨i, (Q ++ e₀ :: P) ++ R⟩, .base hl (hrAll.append hR)⟩
  · exfalso
    cases S with
    | nil => exact hSne rfl
    | cons e S =>
        have he := Write.var_head hwu
        subst he
        apply hvar
        have hp := congrArg Path.projs hS
        simp only [Path.append_projs] at hp
        rw [hp]
        simp

/-! ### Positions of the written environment -/

/-- Below a de-reservation written at `π`, the folded ancestors are the source's. -/
theorem EnvWrite.insideFoldedHiding_dres_m458B {E E' : Env} {π : Path} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    {vis : Bool} (hr : EnvRead E π (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hw : EnvWrite E π (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) E')
    {T' : PathElems} {a : Lifetime} (hi : E.InsideFoldedHiding (π ++ T') a) :
    E'.InsideFoldedHiding (π ++ T') a := by
  have hne : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S h
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
    have := congrArg List.length h'
    simp at this
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, rfl, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π hne).mpr hi).append _
  · cases a' with
    | nil =>
        cases Read.det hra (.base rfl rfl)
        obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := hf
        cases he
    | cons e₁ a'' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hra
        rw [← Value.childAt_dresKept_m339A (α := α) (vis := vis) e₁] at hc
        exact Env.InsideFoldedHiding.of_read hw.read_written (Read.cons_iff.mpr ⟨c, hc, hcr⟩) hf

/-- **A mutable borrow of the environment written with a leaf, back in the source** (the twins
    `EnvWrite.insertDW_back` / `EnvWrite.insertVml_back`, and the same-position case of DEMOTE):
    strictly below the leaf it is one of `n`'s, at a source position extending `π` whose hiding
    folds it keeps; elsewhere it is the source's, possibly with the leaf written below it. -/
theorem EnvWrite.insertActLeaf_back_m458B {E E' : Env} {π : Path} {n d : Value}
    (hdw : d.ActLeaf_m452I n) (hr : EnvRead E π n) (hw : EnvWrite E π d E')
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ T T' : PathElems, q = π ++ T ∧ T ≠ [] ∧ EnvRead E (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ d w')) := by
  rcases hdw with hdw | ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · rcases EnvWrite.insertDW_back hdw hr hw hx with ⟨T', rfl, hx₀, hIFH, -⟩ | h
    · exact .inl ⟨.bot :: T', T', rfl, List.cons_ne_nil _ _, hx₀, hIFH⟩
    · exact .inr h
  · rcases EnvWrite.insertVml_back hr hw hx with ⟨T', rfl, hx₀, hIFH, -⟩ | h
    · exact .inl ⟨.loan :: T', T', rfl, List.cons_ne_nil _ _, hx₀, hIFH⟩
    · exact .inr h
  · rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
      ⟨S, hπ, hne, old, hold, hwo⟩
    · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
      subst hq
      exact ⟨rfl, List.prefix_append _ _⟩
    · cases S with
      | nil => cases Read.det hS (.base rfl rfl)
      | cons e S =>
          obtain ⟨c', hc', hc'S⟩ := Read.cons_iff.mp hS
          have hc'' := hc'
          rw [Value.childAt_dresKept_m339A (α := α') (vis := vis) e] at hc''
          refine .inl ⟨e :: S, e :: S, rfl, List.cons_ne_nil _ _, ?_,
            fun a hi => EnvWrite.insideFoldedHiding_dres_m458B hr hw hi⟩
          obtain ⟨p, P⟩ := π
          exact EnvRead.append hr (Read.cons_iff.mpr ⟨c', hc'', hc'S⟩)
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
            | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | ifThenElse => simp_all

end BorrowCheck.LLBCA

end
