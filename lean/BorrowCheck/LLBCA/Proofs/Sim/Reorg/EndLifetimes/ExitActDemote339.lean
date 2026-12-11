module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitDemote

/-!
# ActDEMOTE: de-reserving a live reservation held by an activated reserved node (round m339A)

`reports/bc3-wI-m334.md` (R8a, class A0 of (R-c′); crate KW-RC): an activated reserved loan or
borrow `u` whose content `c` holds, at the end of a holder chain `P` (shared loans, fake mutable
loans and conditionals only, `Value.HoldChainTo_m334I`), a live reservation `RL(true, …, v_c, …)`
whose current `v_c` is forgettable and below its promise at `∅` (m334I's
`actDemote_core_m334I`: what the node's re-check gives when the activation's filter is empty).
**ActDEMOTE** (`Env.ActDemoteStep_m334I`, m334I's name) de-reserves it with the content KEPT
(LLBCα Subtype-ReservedLoan with `res' = false`, `α' = ∅`, `vis' = true`:
`Subtype.dresKept_m339A`), `u`'s header kept (Subtype-ActivatedReservedBorrow / -Loan, the new
content re-checked against `u`'s stored type, the premise). `u`'s BC view is its header, so the
binding's BC view is unchanged; the holder chain crosses no mutable borrow, so no crossing is
owed; the live reservations drop by one (`Value.rlTrueCount`). In an outer frame the step records
P-DEMOTE's outer clauses: the reservation's hard initial lifetimes frozen or hidden (for the
covers) and the forgettability of its strict ancestors in `c` kept (for the caller kill carry,
`Value.ForgetKeptAbove_m110A`).
Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m339A): the child a holder chain enters — the content of a shared loan or
    of a fake mutable loan, the active branch of a conditional. -/
def Value.holdChildAt_m339A : Value → PathElem → Option Value
  | .shrLoan _ _ _ m, .loan => some m
  | .fakeMutLoan _ m, .loan => some m
  | .ifThenElse _ _ m _ _, .ifThenElse => some m
  | _, _ => none

/-- Proof-only (m334I; round m339A: stated through `Value.holdChildAt_m339A`): `P` goes from `c`
    to a live reservation through shared loans, fake mutable loans and conditionals only
    (`Value.HoldsLiveResW`'s chain). -/
def Value.HoldChainTo_m334I : Value → PathElems → Prop
  | v, [] => v.IsLiveRes
  | v, e :: P => ∃ m, v.holdChildAt_m339A e = some m ∧ m.HoldChainTo_m334I P

/-- What a holder step is: a child (for reads, pins and visibility), a loan-spine step, a node
    with no hard initial lifetime, no forgettability source, no mutable borrow, no activated
    reserved node, and no folded value. -/
theorem Value.holdChildAt_m339A.facts {v m : Value} {e : PathElem}
    (h : v.holdChildAt_m339A e = some m) :
    v.childAt e = some m ∧ v.pinChildAt e = some m ∧ v.visibleChildAt e = some m ∧
      (∀ P, m.LoanSpineAlong false P → v.LoanSpineAlong false (e :: P)) ∧
      v.hardInitLfts = ∅ ∧
      (∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (∀ a τ_p₁ τ_c₁ β τ_f c, v ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c) ∧
      (∀ a τ_p₁ β τ_f c, v ≠ .activatedResBorrow a τ_p₁ β τ_f c) := by
  unfold Value.holdChildAt_m339A at h
  split at h
  next =>
    cases h
    exact ⟨rfl, rfl, rfl, fun _ hP => hP, rfl, (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he)⟩
  next =>
    cases h
    exact ⟨rfl, rfl, rfl, fun _ hP => hP, rfl, (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he)⟩
  next =>
    cases h
    exact ⟨rfl, rfl, rfl, fun _ hP => hP, rfl, (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he)⟩
  next => cases h

/-- A holder chain is a loan spine crossing no activated node. -/
theorem Value.HoldChainTo_m334I.loanSpine : ∀ (P : PathElems) {c : Value},
    c.HoldChainTo_m334I P → c.LoanSpineAlong false P
  | [], _, _ => trivial
  | _ :: P, _, ⟨_, hm, h⟩ => (Value.holdChildAt_m339A.facts hm).2.2.2.1 P
      (Value.HoldChainTo_m334I.loanSpine P h)

/-- A holder chain is a pin path. -/
theorem Value.HoldChainTo_m334I.pinAlong : ∀ (P : PathElems) {c : Value},
    c.HoldChainTo_m334I P → c.PinAlong P
  | [], _, _ => trivial
  | _ :: P, _, ⟨m, hm, h⟩ =>
      ⟨m, (Value.holdChildAt_m339A.facts hm).2.1, Value.HoldChainTo_m334I.pinAlong P h⟩

/-- A holder chain is a visible path. -/
theorem Value.HoldChainTo_m334I.visibleAlong : ∀ (P : PathElems) {c : Value},
    c.HoldChainTo_m334I P → c.VisibleAlong P
  | [], c, _ => Value.visibleAlong_nil c
  | _ :: P, _, ⟨m, hm, h⟩ => Value.visibleAlong_cons.mpr
      ⟨m, (Value.holdChildAt_m339A.facts hm).2.2.1, Value.HoldChainTo_m334I.visibleAlong P h⟩

/-- The rest of a holder chain from a node read on it is a holder chain. -/
theorem Value.HoldChainTo_m334I.read_suffix : ∀ (P₁ : PathElems) {P₂ : PathElems} {c y : Value},
    c.HoldChainTo_m334I (P₁ ++ P₂) → Read c P₁ y → y.HoldChainTo_m334I P₂
  | [], _, c, y, h, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      simpa using h
  | e :: P₁, P₂, c, y, h, hr => by
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      obtain ⟨m, hm, h'⟩ := h
      rw [(Value.holdChildAt_m339A.facts hm).1] at hd
      cases hd
      exact Value.HoldChainTo_m334I.read_suffix P₁ h' hdr

/-- The end of a holder chain is a live reservation. -/
theorem Value.HoldChainTo_m334I.read_end {c y : Value} {P : PathElems}
    (h : c.HoldChainTo_m334I P) (hr : Read c P y) : y.IsLiveRes := by
  have h' := Value.HoldChainTo_m334I.read_suffix (P₂ := []) P (by simpa using h) hr
  exact h'

/-- A node strictly inside a holder chain is a shared loan, a fake mutable loan or a conditional:
    no mutable borrow. -/
theorem Value.HoldChainTo_m334I.not_mutBorrow {y : Value} {e : PathElem} {S : PathElems}
    (h : y.HoldChainTo_m334I (e :: S)) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) : y ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  obtain ⟨m, hm, -⟩ := h
  exact (Value.holdChildAt_m339A.facts hm).2.2.2.2.2.1 ℓ α₀ α τ_p_0 τ_p w

/-- **No mutable borrow strictly above the end of a holder chain.** -/
theorem Value.HoldChainTo_m334I.noMbAbove {c y : Value} {P S' S : PathElems}
    (h : c.HoldChainTo_m334I P) (hP : P = S' ++ S) (hS : S ≠ []) (hr : Read c S' y)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    y ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  subst hP
  obtain ⟨e, T, rfl⟩ := List.exists_cons_of_ne_nil hS
  exact (Value.HoldChainTo_m334I.read_suffix S' h hr).not_mutBorrow ℓ α₀ α τ_p_0 τ_p w

/-- **The LLBCα leaf of ActDEMOTE** (m334I's `Subtype.dresKept_m334I`, with `vis' = true` as
    P-DEMOTE writes): Subtype-ReservedLoan with `res' = false`, `α' = ∅`, the content `v_c` KEPT,
    from `v_c` forgettable inside and below the promise, at `∅`. -/
theorem Subtype.dresKept_m339A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs) (hf : Forgettable D Δ Γ ∅ true v_c)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p) :
    Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) :=
  .resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.reflOld rfl) (.refl rfl)
    (List.prefix_refl _) hseq (fun _ => .emptyDead rfl) (fun _ => hf) (fun _ => hsub)
    (fun h => by cases h)

/-- **The de-reserved loan is well formed** given the `res = false` premises (as
    `Value.WellFormed.demoted`). -/
theorem Value.WellFormed.dresKept_m339A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool}
    (hwf : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed D Δ Γ Α ad)
    (hty : HasType D Δ Γ ∅ v_c τ_p) (hfl : Forgettable D Δ Γ ∅ true v_c) :
    (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).WellFormed D Δ Γ Α ad := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -, -, h10, h11, h12⟩ := hwf
  exact ⟨.deadLe (.emptyDead rfl), h2, h3, h4, h5, h6, h7, fun _ => ⟨(.emptyDead rfl), hty, hfl⟩,
    fun h => absurd h (by decide), h10, h11, h12⟩

/-- `Value.AnchStored_m151D.write_noCfgG_m158I` with (C1′) of the written node derived from that of
    the overwritten one (round m339A: ActDEMOTE rewrites `RL(true)` into `RL(false)`, same `α₀`). -/
theorem Value.AnchStored_m151D.write_noCfgG_m339A {G : Finset Lifetime} {root out old nt : Value}
    {W : PathElems} (h : root.AnchStored_m151D G) (hr : Read root W old)
    (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hdir : old.AnchChildOk_m148I (· ∈ G) → nt.AnchChildOk_m148I (· ∈ G)) :
    out.AnchStored_m151D G := by
  refine ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis' hrQ => ?_,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hrQ hR hrM => ?_⟩
  · obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := Value.anchor_back_noCfg_m154D hr hw hvis harl hvis' hrQ
    have hd := h.child Q₀ a τ_p₁ τ_c₁ β τ_f c₀ hv₀ hr₀
    rcases hrel with rfl | ⟨Z, hWZ, hwc⟩
    · exact hd
    · cases Z with
      | nil =>
          have hc : nt = c := Read.det hwc.readback (.base rfl rfl)
          rw [← hc]
          subst hWZ
          obtain ⟨m, hm, hmo⟩ := Read.split hr
          obtain rfl := Read.det hm hr₀
          obtain ⟨d, hd', hdo⟩ := Read.cons_iff.mp hmo
          simp only [Value.childAt, Option.some.injEq] at hd'
          subst hd'
          obtain rfl := Read.det hdo (.base rfl rfl)
          exact hdir hd
      | cons e Z => exact Write.anchChildOk_of_cons_m154D hwc _ hd
  · obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := Value.anchor_back_noCfg_m154D hr hw hvis harl hvis' hrQ
    rcases hrel with rfl | ⟨Z, -, hwc⟩
    · exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR hrM
    · cases Z with
      | nil =>
          have hc : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
          exact absurd hc (hfml γ v)
      | cons e Z =>
          obtain ⟨v₀, rfl, hwv, -⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
          rcases hwv.read_cases hrM with ⟨hdisj, hr₁⟩ | ⟨S, rfl, hnS⟩ |
            ⟨S, hZS, hSne, m, hm, hwm⟩
          · have hR₀ : v₀.StructAlong R :=
              (hwv.structAlong_iff_m637 R fun e S he => hdisj.left ⟨e :: S, he.symm⟩).mp
                hR
            exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR₀ hr₁
          · cases S with
            | nil =>
                exact absurd (Read.det (.base rfl rfl) hnS) (hmb ℓ α₀ α τ_p_0 τ_p w)
            | cons e' S =>
                have hvz := (Read.visibleAlong_append hwv.readback (e' :: S)).mp
                  hR.visibleAlong_m151D
                obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvz.right
                have he' := (hvis e' c' hc').left
                rcases hR.edges_m151D e' (List.mem_append_right Z List.mem_cons_self) with
                  h1 | ⟨i, h1⟩
                · rw [he'] at h1
                  cases h1
                · rw [he'] at h1
                  cases h1
          · cases S with
            | nil => exact absurd rfl hSne
            | cons e' S =>
                obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwm
                have hR₀ : v₀.StructAlong R :=
                  (hwv.structAlong_iff_m637 R fun e'' S'' he => by
                    have := congrArg List.length he
                    rw [hZS] at this
                    simp at this).mp hR
                exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hv₀ hr₀ hR₀ hm

/-- **A leaf write keeps the peeled per-root form** (round m339A: `write_leaf_m158I` with (C1′) of
    the written node's peel derived from that of the overwritten node's peel). -/
theorem Value.AnchStoredP_m155I.write_leaf_m339A {G : Finset Lifetime}
    {root out old nt : Value} {W : PathElems} (h : root.AnchStoredP_m155I G)
    (hw : Write root W nt out) (hr : Read root W old)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hdir : ∀ S : Lifetime → Prop, old.peelW_m155I.AnchChildOk_m148I S →
      nt.peelW_m155I.AnchChildOk_m148I S) : out.AnchStoredP_m155I G := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  have hv' := Value.leaf_peelW_vis_m160A hv
  obtain ⟨hsl, hite⟩ := Value.leaf_not_wrapper_m160A hv
  obtain ⟨harl', -, -, -⟩ := Value.head_peelW_m160A hsl hite
  unfold Value.AnchStoredP_m155I at h ⊢
  refine h.write_noCfgG_m339A (hr' old hr) hw' (fun e c hc => ?_) (harl' harl)
    (fun γ v he => ?_) (fun ℓ α₀ α τ_p_0 τ_p w he => ?_) (hdir _)
  · rw [hv' e] at hc
    cases hc
  · have := hv' .loan
    rw [he] at this
    simp [Value.visibleChildAt] at this
  · have := hv' .deref
    rw [he] at this
    simp [Value.visibleChildAt] at this

/-- **AnchStep of a leaf rewrite keeping (C1′)** (round m339A). -/
theorem Value.AnchStep_m155I.leafKeep_m339A {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hdir : ∀ S : Lifetime → Prop, old.peelW_m155I.AnchChildOk_m148I S →
      nt.peelW_m155I.AnchChildOk_m148I S) :
    root.AnchStep_m155I out :=
  fun _ _ h => h.write_leaf_m339A hw hr hv harl hdir

/-- **ActDEMOTE's write keeps the peeled per-root form's step** (an `RL(true)` rewritten into an
    `RL(false)` with the same `α₀`). -/
theorem Value.AnchStep_m155I.dresKept_m339A {root out : Value} {W : PathElems} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    {vis : Bool} (hr : Read root W (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hw : Write root W (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) out) :
    root.AnchStep_m155I out :=
  Value.AnchStep_m155I.leafKeep_m339A hr hw
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he)
    (fun _ h => by simpa [Value.peelW_m155I, Value.AnchChildOk_m148I] using h)

/-- Proof-only (round m339A): **ActDEMOTE's outer-frame clauses** (P-DEMOTE's): in an outer
    frame, the de-reserved loan's hard initial lifetimes `α₀ β₀` are frozen or hidden (read by the
    covers) and the strict ancestors of the reservation in `c` keep their forgettability across
    the de-reservation in the thawed hidden extension (read by the caller kill carry). -/
def Env.ActDemoteOuter_m339A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (α₀ β₀ : Lifetime) (c : Value) (P : PathElems) (nv : Value) : Prop :=
  Ω.curFrame.bindings.length ≤ i →
    (α₀ ∈ Γ.frozen ∨ α₀ ∈ Ω.hidden) ∧ (β₀ ∈ Γ.frozen ∨ β₀ ∈ Ω.hidden) ∧
      Value.ForgetKeptAbove_m110A D Δ (Env.hctx Γ.thaw Ω) c P nv

/-- **ActDEMOTE** (round m339A; m334I's `Env.ActDemoteStep_m334I`, the de-reserved loan written with
    `vis = true` as P-DEMOTE does): in the named binding `i`, in any frame, the activated reserved node `u` read at `Q` along a folded spine holds, at
    the end of a holder chain `P` of its content `c` (`Value.HoldChainTo_m334I`: no mutable borrow
    crossed between `u` and the reservation), a live reservation whose current `v_c` is forgettable
    and below its promise at `∅`; it is de-reserved with `v_c` KEPT (`Subtype.dresKept_m339A`),
    and the new content re-checks against `u`'s stored type. `u`'s header is unchanged (BC view
    kept); the live reservations drop by one. In an outer frame, P-DEMOTE's outer clauses
    (`Env.ActDemoteOuter_m339A`). -/
def Env.ActDemoteStep_m334I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.HoldChainTo_m334I P ∧
    Read c P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∧
    Write c P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c' ∧
    (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    Env.ActDemoteOuter_m339A D Δ Γ Ω i α₀ β₀ c P
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) ∧
    Ω' = Ω.update i out

/-- The de-reserved loan has the children of the live reservation. -/
theorem Value.childAt_dresKept_m339A {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool} (e : PathElem) :
    (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).childAt e =
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).childAt e := by
  cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- A de-reservation keeps the unreserved loans (it adds the de-reserved one). -/
theorem Value.resKept_dresKept_m339A {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool} :
    (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).ResKept
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) := by
  intro r hr
  simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.singleton_append, List.mem_cons] at hr ⊢
  exact .inr hr

/-- **One ActDEMOTE is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.ActNormStep.reorg`, with the leaf Subtype-ReservedLoan). -/
theorem Env.ActDemoteStep_m334I.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActDemoteStep_m334I D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hQ,
    hrK, hwK, hs, hc, hwfK, hP, hrc, hwP, hwfn, hfl, hsub, hre, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hPl : c.LoanSpineAlong false P := Value.HoldChainTo_m334I.loanSpine P hP
  -- the leaf: the live reservation's well-formedness at its index
  have hseq := hwfn.2.2.2.2.2.2.1
  -- the content: LLBCα subtyping and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hPl (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ => Subtype.dresKept_m339A hseq hfl hsub
  have hnwf : (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK c P) := hwfn.dresKept_m339A hsub hfl
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hnwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  -- the root
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := halRoot.read hrAll
    exact ⟨h1, by simp, h3, h4, h5, h6, h7, h8⟩)
  -- linkage
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :=
    .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_sameChildren Value.childAt_dresKept_m339A
        (fun _ _ _ _ _ _ h => by cases h) (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_sameChildren Value.childAt_dresKept_m339A
        (fun _ _ _ _ _ h => by cases h) (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨id, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **ActDEMOTE, retarget data**: in the current frame `Env.RetargetFacts.updateCur`; in an outer
    frame `Env.RetargetFacts.updateAny`, the covers by the walk of the write (the holder nodes have
    no hard initial lifetime, the reservation's are frozen or hidden by the outer clause) and the
    anchor step `Value.AnchStep_m155I.dresKept_m339A`. -/
theorem Env.RetargetFacts.actDemoteStep_m339A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActDemoteStep_m334I D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
    hrK, hwK, hs, hc, -, hP, hrc, hwP, -, -, -, -, hout, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll Value.resKept_dresKept_m339A
  by_cases hfr : Ω.curFrame.bindings.length ≤ i
  · obtain ⟨hα₀, hβ₀, -⟩ := hout hfr
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hin' : out.initLfts = root.initLfts :=
      Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
        Value.IsContentContainer.initLfts_eq hctK'])
    have hleaf : Nonempty {t : Value.WalkTree (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
        (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) // t.SpineGood []} :=
      ⟨⟨.stop (.inr ⟨.loan, v_c, rfl⟩) (by simp [Value.hardInitLfts]),
        fun _ _ hcr _ => by
          cases hcr
          exact .inr ⟨[], rfl⟩⟩⟩
    obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleaf P
      (Value.HoldChainTo_m334I.loanSpine P hP) hrc hwP
    have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
      refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
        hctK hc hwe t (fun P' y hcr hy _ a' ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
      rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
      · rw [h0] at ha'
        exact absurd ha' (Finset.notMem_empty a')
      · cases S with
        | nil =>
            simp only [List.append_nil] at hS
            subst hS
            obtain rfl := Read.det hy hrc
            simp only [Value.hardInitLfts, if_true, Finset.mem_insert,
              Finset.mem_singleton] at ha'
            rcases ha' with rfl | rfl
            · exact hα₀
            · exact hβ₀
        | cons e S =>
            have hyh := Value.HoldChainTo_m334I.read_suffix P' (hS ▸ hP) hy
            obtain ⟨m, hm, -⟩ := hyh
            rw [(Value.holdChildAt_m339A.facts hm).2.2.2.2.1] at ha'
            exact absurd ha' (Finset.notMem_empty a')
    exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin' hres horc
      (fun _ => Value.AnchStep_m155I.dresKept_m339A hrAll hwAll), hto, ha⟩
  · exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget
      (Nat.lt_of_not_le hfr) hb hh hto' hres, hto, ha⟩

/-- **ActDEMOTE keeps the FKS-free part of `sim_inv`** (as
    `Env.ActNormStep.simInvariantCore_outer`). -/
theorem Env.ActDemoteStep_m334I.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActDemoteStep_m334I D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actDemoteStep_m339A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

/-- The read and the write of an ActDEMOTE at its position (`Env.ActNormStep.readWrite`). -/
theorem Env.ActDemoteStep_m334I.pos_m339A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActDemoteStep_m334I D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q P : PathElems) (u c c' : Value) (τ_s : BC.Ty)
      (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
      u.actStored = some τ_s ∧ u.childAt .loan = some c ∧ c.HoldChainTo_m334I P ∧
      Read c P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∧
      Write c P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c' ∧
      Read root (Q ++ .loan :: P) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∧
      Write root (Q ++ .loan :: P) (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) out ∧
      Write u (.loan :: P) (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) (u.actSet c') ∧
      Env.ActDemoteOuter_m339A D Δ Γ Ω i α₀ β₀ c P
        (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) ∧ Ω' = Ω.update i out := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
    hrK, hwK, hs, hc, -, hP, hrc, hwP, -, -, -, -, hout, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
    hwK, hs, hc, hP, hrc, hwP, hrAll, hwAll, hwu, hout, rfl⟩

end BorrowCheck.LLBCA

end
