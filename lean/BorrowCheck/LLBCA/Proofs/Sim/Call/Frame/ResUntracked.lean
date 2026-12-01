module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RevealCarrySpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EntryFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerLandedCarry

/-!
# RES-0: no live outer reservation has a tracked hard initial lifetime (round m244B)

Port of investigator m241I's kernel-checked scratch (`reports/bc3-wI-m241.md` cp. 4, plan P1a;
`Tests/M241IKRESScratch.lean` of tree `int`), additive, no user yet:
- the carried fact `Call.Env.ResUntracked_m241I L Φ Ω` (RES-0): a live reservation `RL(true)` of
  a binding of the frames read at depth `d` has no hard initial lifetime (`α₀`, `β₀`) in
  `L d \ Φ d`; a family fact exactly like P3-X / P3-N, to be threaded next to it (m241's P1b);
- its per-depth form (`Call.Env.ResUntracked_m241I.iff_depth_m244B`: depth `d` reads the bindings
  of `Env.outFrames^[d + 1] Ω` only) and combinators: `mono`, the entry points (top level
  `of_subset`; call entry, depth 0, from the avoidance built into `Φ_b 0`,
  `Call.Env.resUntracked_depth0_of_avoidsHard_m241I`), the two frame shifts (call entry from depth
  1 on, `callEntry_m244B`; return, `callBodyReturn_m244B`), `of_outFrames_eq_m244B`;
- the `⊥`-wrap carry of the `reveal` field from it (`Call.Env.RevealCarry.outerWrapAt_res_m241I`)
  and the alternative step clause (NT) (`Call.Env.WalkSpineUntracked_m241I`,
  `Call.Env.RevealCarry.outerWrapAt_nt_m241I`, `Call.Env.ResUntracked_m241I.walkSpineUntracked`);
- the walk-typed form RES-T (`Call.Env.ResTypedUntracked_m241I`, implied by RES-0);
- **RES-L** (`Call.Env.ResLanded_m245I`, `reports/bc3-wI-m245.md`): RES-0 and RES-T are FALSE at
  reachable states as carried premises (crates KHR, KGB, KGX of m245I); the carrier is RES-L — a
  live reservation of the frames read at depth `d` with a hard initial lifetime in `L d \ Φ d` is
  landed (`Value.LandedAt`). Sources: RES-0 (`toLanded_m245I`), the per-depth `loans_landed`
  (`resLanded_of_outerLoansLandedD_m245I`), the entry landing carry `hLand_e` formerly of
  `Call/ExecutionStep.lean` (deleted in round m430A) (`resLanded_of_callerLanded_m245I`, `resLanded_callEntry_m245I`: the
  call-entry gap is closed with no new conjunct or row); `mono`, `of_subset`.
The `⊥`-leaf case of row `Env.WalkOpen.walkCarry_m139A` from RES-0 is
`Env.PostWalkStepW.revealCarry_botLeaf_m241I`, from RES-L and the step clause (NL)
`Env.RevealCarry.outerWrapAt_resL_m245I` (`Cleanup/WalkCarry191.lean`). The corrected row is
m245I's `WalkCarryRowNL_m245I` (RES-L + (NL)), not the RES-0 form; it is not restated yet.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck BorrowCheck.BC BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

/-! ### The carried fact -/

/-- **RES-0** (round m241I; proof-side, a family fact carried like P3): a live reservation
    `RL(true)` of a binding of the frames read at depth `d` (the frames below the current one of
    `Env.outFrames^[d] Ω`) has no hard initial lifetime tracked at depth `d`. -/
def Env.ResUntracked_m241I (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (d p : Nat) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (ts : List BC.Ty),
    Env.outOffset (d + 1) Ω ≤ p → Ω.lookup p = some root →
    Read root P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts) →
    ∀ a, a = α₀ ∨ a = β₀ → a ∈ L d → a ∈ Φ d

/-- The per-environment body of RES-0 (round m244B): a live reservation of ANY binding of `E`
    has no hard initial lifetime in `L \ Φ`. Depth `d` of RES-0 is this at
    `Env.outFrames^[d + 1] Ω`. -/
def Env.ResAll_m244B (L Φ : Finset Lifetime) (E : Env) : Prop :=
  ∀ (q : Nat) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (ts : List BC.Ty),
    E.lookup q = some root →
    Read root P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts) →
    ∀ a, a = α₀ ∨ a = β₀ → a ∈ L → a ∈ Φ

/-- A lookup in the frames at depth `k` is a lookup in `Ω`, shifted by the offset. -/
theorem Env.lookup_iterate_outFrames_m244B (k : Nat) (Ω : Env) (q : Nat) :
    (Env.outFrames^[k] Ω).lookup q = Ω.lookup (Env.outOffset k Ω + q) := by
  simp only [LLBCA.Env.lookup, LLBCA.Env.iterate_outFrames_getElem?]

/-- **RES-0, per depth**: depth `d` reads the bindings of `Env.outFrames^[d + 1] Ω` only. -/
theorem Env.ResUntracked_m241I.iff_depth_m244B {L Φ : Nat → Finset Lifetime} {Ω : Env} :
    Env.ResUntracked_m241I L Φ Ω ↔
      ∀ d, Env.ResAll_m244B (L d) (Φ d) (Env.outFrames^[d + 1] Ω) := by
  constructor
  · intro hres d q root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hl hrd a ha haL
    rw [Env.lookup_iterate_outFrames_m244B] at hl
    exact hres d _ root P ℓ α₀ α τ_p c vis β₀ β τ_f ts (Nat.le_add_right _ _) hl hrd a ha haL
  · intro hall d p root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hl hrd a ha haL
    have hl' : (Env.outFrames^[d + 1] Ω).lookup (p - Env.outOffset (d + 1) Ω) = some root := by
      rw [Env.lookup_iterate_outFrames_m244B, Nat.add_sub_cancel' hd]
      exact hl
    exact hall d _ root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hl' hrd a ha haL

/-- Fewer tracked lifetimes. -/
theorem Env.ResUntracked_m241I.mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.ResUntracked_m241I L Φ Ω)
    (hm : ∀ k a, a ∈ L' k → a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) :
    Env.ResUntracked_m241I L' Φ' Ω := by
  intro d p root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hl hrd a ha haL
  by_contra hn
  obtain ⟨h₁, h₂⟩ := hm d a haL hn
  exact h₂ (h d p root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hl hrd a ha h₁)

/-- **Nothing tracked, nothing owed** (the top-level family `Φ = fun _ => Γ.frozen`,
    `L ⊆ Γ.frozen`). -/
theorem Env.ResUntracked_m241I.of_subset {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k, L k ⊆ Φ k) : Env.ResUntracked_m241I L Φ Ω :=
  fun d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ haL => h d haL

/-- RES-0 depends only on the frames below the current one (round m244B). -/
theorem Env.ResUntracked_m241I.of_outFrames_eq_m244B {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.ResUntracked_m241I L Φ Ω) (hout : Ω'.outFrames = Ω.outFrames) :
    Env.ResUntracked_m241I L Φ Ω' := by
  refine Env.ResUntracked_m241I.iff_depth_m244B.mpr fun d => ?_
  have h' := Env.ResUntracked_m241I.iff_depth_m244B.mp h d
  rw [Function.iterate_succ_apply] at h' ⊢
  rw [hout]
  exact h'

/-- **The depth-0 clause at a call entry**: the lifetimes tracked at depth 0 avoid the hard heads
    of the outer frames (`Φ_b 0` of `Call/ExecutionStep.lean`). -/
theorem Env.resUntracked_depth0_of_avoidsHard_m241I {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hav : ∀ a ∈ L 0, a ∉ Φ 0 → Ω.outFrames.AvoidsHard a)
    {p : Nat} {root : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Ty} {c : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Ty} {ts : List BC.Ty}
    (hd : Env.outOffset (0 + 1) Ω ≤ p) (hl : Ω.lookup p = some root)
    (hrd : Read root P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts))
    {a : Lifetime} (ha : a = α₀ ∨ a = β₀) (haL : a ∈ L 0) : a ∈ Φ 0 := by
  by_contra hn
  have hout : Ω.OutsideCurFrame ⟨p, P⟩ := by
    simpa [Env.outOffset, Env.OutsideCurFrame] using hd
  have h := ((hav a haL hn).envRead_outside (π := ⟨p, P⟩) (.base hl hrd) hout [] _
    (.base rfl rfl)).1
  rcases ha with rfl | rfl
  · simp [Value.hardInitLfts] at h
  · simp [Value.hardInitLfts] at h

/-- **RES-0 at the entry of a call body** (round m244B; the twin of
    `Env.TrackedUnexposed.callEntry`): depths `k + 1` from the caller's depth `k` (the body's
    frames at depth `k + 1` are the caller's at depth `k`, `hargs_out`, `he_out`), depth 0 the
    premise `h₀` (from `Call.Env.resUntracked_depth0_of_avoidsHard_m241I`). -/
theorem Env.ResUntracked_m241I.callEntry_m244B {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω Ω_args Ω_e : Env} (hcaller : Env.ResUntracked_m241I L Φ Ω)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (h₀ : ∀ (p : Nat) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p : BC.Ty) (c : Value) (vis : Bool) (β₀ : Lifetime)
      (β : Option Lifetime) (τ_f : BC.Ty) (ts : List BC.Ty),
      Env.outOffset (0 + 1) Ω_e ≤ p → Ω_e.lookup p = some root →
      Read root P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts) →
      ∀ a, a = α₀ ∨ a = β₀ → a ∈ L_b 0 → a ∈ Φ_b 0) :
    Env.ResUntracked_m241I L_b Φ_b Ω_e := by
  intro d
  cases d with
  | zero => exact h₀
  | succ d =>
      have hc := Env.ResUntracked_m241I.iff_depth_m244B.mp hcaller d
      have hit : Env.outFrames^[d + 1 + 1] Ω_e = Env.outFrames^[d + 1] Ω := by
        rw [Function.iterate_succ_apply, he_out, Function.iterate_succ_apply,
          Function.iterate_succ_apply, hargs_out]
      have hb : Env.ResAll_m244B (L_b (d + 1)) (Φ_b (d + 1)) (Env.outFrames^[d + 1 + 1] Ω_e) := by
        rw [hit]
        intro q root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hl hrd a ha haL
        by_contra hn
        obtain ⟨h₁, h₂⟩ := hentry d a haL hn
        exact h₂ (hc q root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hl hrd a ha h₁)
      intro p root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hl hrd a ha haL
      have hl' : (Env.outFrames^[d + 1 + 1] Ω_e).lookup
          (p - Env.outOffset (d + 1 + 1) Ω_e) = some root := by
        rw [Env.lookup_iterate_outFrames_m244B, Nat.add_sub_cancel' hd]
        exact hl
      exact hb _ root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hl' hrd a ha haL

/-- **RES-0 across the return of a call body** (round m244B; the twin of
    `Env.TrackedUnexposed.callBodyReturn`): the caller's depth `k` is the body's depth `k + 1`. -/
theorem Env.ResUntracked_m241I.callBodyReturn_m244B {L L_b Φ Φ_b : Nat → Finset Lifetime}
    {Ω_b₀ Ω'' : Env} (hbody : Env.ResUntracked_m241I L_b Φ_b Ω_b₀)
    (hfin : Ω''.outFrames = Ω_b₀.outFrames.outFrames) (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k) :
    Env.ResUntracked_m241I L Φ Ω'' := by
  refine Env.ResUntracked_m241I.iff_depth_m244B.mpr fun d => ?_
  have hb := Env.ResUntracked_m241I.iff_depth_m244B.mp hbody (d + 1)
  have hit : Env.outFrames^[d + 1 + 1] Ω_b₀ = Env.outFrames^[d + 1] Ω'' := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      hfin]
  rw [hit] at hb
  intro q root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hl hrd a ha haL
  exact (hshiftΦ d a haL).mp (hb q root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hl hrd a ha
    (hshift d haL))

/-! ### The `⊥`-wrap carry of the `reveal` field from RES-0 -/

/-- **Row `walkCarry_m139A`, `⊥` leaf without chain, from RES-0**: the `reveal` carry across an
    outer `⊥`-wrap along a loan spine of a fold's field, at the family `L \ Φ`. -/
theorem Env.RevealCarry.outerWrapAt_res_m241I {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value} (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hres : Env.ResUntracked_m241I L Φ Ω) :
    Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ Ω' :=
  Env.RevealCarry.outerWrapAt_lsp hD hk hr hw hwfv hP hrc hwP hW
    fun d hd P' S y hS hSn hy _ a ha hmem => by
      obtain ⟨ℓ, α₀, α, τ_p, c', vis, β₀, β, τ_f, ts, rfl, hor⟩ :=
        Value.LoanSpineAlong.hardInitLfts_m83I (hS ▸ hP) hSn hy a ha
      obtain ⟨hl, hrd⟩ := hr
      have hread := hrd.append (π₁ := .field k :: P')
        (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hy⟩)
      exact (Finset.mem_sdiff.mp hmem).2
        (hres d p _ _ ℓ α₀ α τ_p c' vis β₀ β τ_f ts hd hl hread a hor (Finset.mem_sdiff.mp hmem).1)

/-! ### The step clause (NT), and the walk-typed form of the carried fact -/

/-- **(NT)** (round m241I): the clause that could be added to `Env.PostWalkStepW`, next to (S)
    `Env.WalkSpineOkS_m30w3`: at a depth `d` whose outer frames hold the binding, no node on a
    forget-free strict prefix of the written path has a hard initial lifetime tracked by the walk's
    gate. Not used: m241I prefers the row form (the walk is chosen before the family). -/
def Env.WalkSpineUntracked_m241I (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (K : Value)
    (P : PathElems) : Prop :=
  ∀ d, Env.outOffset (d + 1) Ω ≤ i → ∀ P' S y, P = P' ++ S → S ≠ [] → Read K P' y →
    K.ForgetFreeAlong P' → ∀ a ∈ y.hardInitLfts, ¬ Tr d a

/-- **The `⊥` leaf's `reveal` carry from (NT)** and the tie of the row. -/
theorem Env.RevealCarry.outerWrapAt_nt_m241I {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hD : D.WellFormed)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a)
    (hnt : Env.WalkSpineUntracked_m241I Tr Ω p (.adt T n false h τs vs ηs ζ φ) (.field k :: P)) :
    Env.RevealCarry D Δ (fun k => L k \ Φ k) Ξ Ω Ξ Ω' :=
  Env.RevealCarry.outerWrapAt_lsp hD hk hr hw hwfv hP hrc hwP hW
    fun d hd P' S y hS hSn hy hff a ha hmem =>
      hnt d hd (.field k :: P') S y (by rw [hS]; rfl) hSn
        (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hy⟩)
        ⟨rfl, fun c' hc => by
          simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
          exact hc ▸ hff⟩ a ha
        (hTr d a (Finset.mem_sdiff.mp hmem).1 (Finset.mem_sdiff.mp hmem).2)

/-- **(NT) from RES-0** at the gate of a family, along a loan spine of a field of the anchor. -/
theorem Env.ResUntracked_m241I.walkSpineUntracked {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {p : Nat} {Q P : PathElems} (hres : Env.ResUntracked_m241I L Φ Ω) (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P) :
    Env.WalkSpineUntracked_m241I (fun d a => a ∈ L d ∧ a ∉ Φ d) Ω p
      (.adt T n false h τs vs ηs ζ φ) (.field k :: P) := by
  intro d hd P' S y hS hSn hy _ a ha ⟨haL, haΦ⟩
  obtain ⟨hl, hrd⟩ := hr
  cases P' with
  | nil =>
      obtain rfl := Read.det hy (.base rfl rfl)
      simp [Value.hardInitLfts] at ha
  | cons e P'' =>
      simp only [List.cons_append, List.cons.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      obtain ⟨c', hc, hy'⟩ := Read.cons_iff.mp hy
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      obtain ⟨ℓ, α₀, α, τ_p, c'', vis, β₀, β, τ_f, ts, rfl, hor⟩ :=
        Value.LoanSpineAlong.hardInitLfts_m83I hP hSn hy' a ha
      exact haΦ (hres d p _ _ ℓ α₀ α τ_p c'' vis β₀ β τ_f ts hd hl (hrd.append hy) a hor haL)

/-- **RES-T** (round m241I; the walk-typed form, the candidate for the carried fact when a
    revealed live reservation can sit, buried, in an outer frame): a live reservation of the
    frames read at depth `d` that a landing walk from a typing anchor reads at a reserved-loan type
    has no tracked hard initial lifetime. -/
def Env.ResTypedUntracked_m241I (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (d p : Nat) (root v : Value) (Q S : PathElems) (τ : BC.Ty) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (ts : List BC.Ty) (α' β' : BC.LftVar)
    (τ'_p τ'_c τ'_f : BC.Ty),
    Env.outOffset (d + 1) Ω ≤ p → Ω.lookup p = some root → root.TypeAnchor D Q v τ →
    Value.StructAtD D true v τ S (.resLoan α' τ'_p τ'_c β' τ'_f) →
    Read v S (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts) →
    ∀ a, a = α₀ ∨ a = β₀ → a ∈ L d → a ∈ Φ d

/-- RES-0 gives RES-T. -/
theorem Env.ResUntracked_m241I.toTyped {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hres : Env.ResUntracked_m241I L Φ Ω) : Env.ResTypedUntracked_m241I D L Φ Ω := by
  intro d p root v Q S τ ℓ α₀ α τ_p c vis β₀ β τ_f ts α' β' τ'_p τ'_c τ'_f hd hl hanc _ hrd a ha
    haL
  obtain ⟨Q₀, -, hrv, -⟩ := hanc
  exact hres d p root _ ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hl (hrv.append hrd) a ha haL

/-! ### RES-L, the carrier that holds at the reachable states (m245I)

Round m244B, port of `Tests/M245IValsScratch.lean` (tree `int`, `reports/bc3-wI-m245.md`): RES-0
above is FALSE at reachable states as a carried premise (crates KHR, KGB, KGX); the carrier is
RES-L. RES-0 implies it (`toLanded_m245I`), so the RES-0 entry lemmas stay useful as sources. -/

/-- **RES-L**: a live reservation of a named binding of the frames read at depth `d` with a hard
    initial lifetime tracked at `d` is LANDED (`Value.LandedAt`: off every folded spine, deep
    below a `⊥`, in activated content, or inside a fold hiding a lifetime of its chain). The
    reservation slice, at the tracked lifetimes, of `Env.OuterLoansLandedD`. -/
def Env.ResLanded_m245I (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (d p : Nat) (x : String) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (ts : List BC.Ty),
    Env.outOffset (d + 1) Ω ≤ p → Ω.bindings[p]? = some (.named x, root) →
    Read root P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts) →
    ∀ a, a = α₀ ∨ a = β₀ → a ∈ L d → a ∉ Φ d → root.LandedAt D Ω P a

/-- RES-0 gives RES-L (vacuously). -/
theorem Env.ResUntracked_m241I.toLanded_m245I {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.ResUntracked_m241I L Φ Ω) : Env.ResLanded_m245I D L Φ Ω :=
  fun d p _ root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hb hrd a ha haL haΦ =>
    absurd (h d p root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd (by simp [Env.lookup, hb]) hrd a ha haL)
      haΦ

/-- **RES-L is a slice of the per-depth `loans_landed`** (`Env.OuterLoansLandedD`, the landing
    half of the bundle `Env.P3D`): a live reservation is a hard landing subject. -/
theorem Env.resLanded_of_outerLoansLandedD_m245I {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterLoansLandedD D Φ Ω) : Env.ResLanded_m245I D L Φ Ω :=
  fun _ _ _ _ _ ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hb hrd _ ha _ haΦ =>
    h.at_tuD hd hb (.inl (.inr ⟨ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, ts, hrd, ha⟩)) haΦ

/-- Fewer tracked lifetimes (the family combinator of P3, `hm`). -/
theorem Env.ResLanded_m245I.mono {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.ResLanded_m245I D L Φ Ω)
    (hm : ∀ k a, a ∈ L' k → a ∉ Φ' k → a ∈ L k ∧ a ∉ Φ k) : Env.ResLanded_m245I D L' Φ' Ω :=
  fun d p x root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hb hrd a ha haL haΦ => by
    obtain ⟨h1, h2⟩ := hm d a haL haΦ
    exact h d p x root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hb hrd a ha h1 h2

/-- Nothing tracked, nothing owed (the top-level family). -/
theorem Env.ResLanded_m245I.of_subset {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k, L k ⊆ Φ k) : Env.ResLanded_m245I D L Φ Ω :=
  fun d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ haL haΦ => absurd (h d haL) haΦ

/-- **The call-entry gap is closed by a fact the build already has at the entry**
    (`hLand_e : Env.CallerLandedCarry_m21w3 D Γ.live Γ.frozen Ω_e`, formerly in `Call/ExecutionStep.lean`,
    deleted in round m430A with `Env.CallerLandedCarry.entry_m21w3`;
    from the caller's STORED `loans_landed`): a live reservation of a frame below the caller's
    whose lifetime is not frozen in the caller is landed, at every depth `≥ 1`. -/
theorem Env.resLanded_of_callerLanded_m245I {Lc F : Finset Lifetime} {Ω : Env}
    (h : Env.CallerLandedCarry_m21w3 D Lc F Ω) {p : Nat} {x : String} {root : Value}
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {c : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty} {ts : List BC.Ty}
    (hp : Env.outOffset (1 + 1) Ω ≤ p) (hb : Ω.bindings[p]? = some (.named x, root))
    (hrd : Read root P (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f ts)) {a : Lifetime}
    (ha : a = α₀ ∨ a = β₀) (hF : a ∉ F) : root.LandedAt D Ω P a := by
  have h2 : Env.outOffset (1 + 1) Ω =
      Ω.curFrame.bindings.length + (Ω.outFrames.curFrame.bindings.length + 0) := rfl
  obtain ⟨hc, -⟩ := h
  refine hc (LLBCA.Path.mk (p - Ω.curFrame.bindings.length) P) x root a ?_ ?_
    (.inl (.inr ⟨ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, ts, hrd, ha⟩)) hF
  · show Ω.outFrames.curFrame.bindings.length ≤ p - Ω.curFrame.bindings.length
    omega
  · have h1 := Env.iterate_outFrames_getElem? 1 Ω (p - Ω.curFrame.bindings.length)
    have h3 : Env.outOffset 1 Ω = Ω.curFrame.bindings.length + 0 := rfl
    simp only [Function.iterate_one, h3] at h1
    rw [h1, show p - Ω.curFrame.bindings.length + (Ω.curFrame.bindings.length + 0) = p by omega]
    exact hb

theorem Env.outOffset_two_le_m245I (Ω : Env) :
    ∀ d, Env.outOffset (1 + 1) Ω ≤ Env.outOffset (d + 1 + 1) Ω
  | 0 => le_rfl
  | d + 1 => by
      have ih := Env.outOffset_two_le_m245I Ω d
      have := Env.outOffset_succ_iterate (d + 1 + 1) Ω
      omega

/-- **RES-L at a call entry, assembled**: depth 0 by avoidance (m241's
    `Env.resUntracked_depth0_of_avoidsHard_m241I`), depth `≥ 1` for the lifetimes not frozen in
    the caller by the entry landing carry, depth `≥ 1` for the caller-frozen tracked lifetimes by
    a hypothesis `hfr` (the caller's own RES-L one frame down: the frame shift, not done here). -/
theorem Env.resLanded_callEntry_m245I {Lc F : Finset Lifetime} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} (hav : ∀ a ∈ L 0, a ∉ Φ 0 → Ω.outFrames.AvoidsHard a)
    (hland : Env.CallerLandedCarry_m21w3 D Lc F Ω)
    (hfr : Env.ResLanded_m245I D (fun k => if k = 0 then ∅ else L k ∩ F) Φ Ω) :
    Env.ResLanded_m245I D L Φ Ω := by
  intro d p x root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hb hrd a ha haL haΦ
  cases d with
  | zero =>
      exact absurd (Env.resUntracked_depth0_of_avoidsHard_m241I (Φ := Φ) hav hd
        (by simp [Env.lookup, hb]) hrd ha haL) haΦ
  | succ d =>
      by_cases hF : a ∈ F
      · exact hfr (d + 1) p x root P ℓ α₀ α τ_p c vis β₀ β τ_f ts hd hb hrd a ha
          (by simpa using ⟨haL, hF⟩) haΦ
      · refine Env.resLanded_of_callerLanded_m245I hland ?_ hb hrd ha hF
        have hmono := Env.outOffset_two_le_m245I Ω d
        omega

end BorrowCheck.LLBCA.Call

end
