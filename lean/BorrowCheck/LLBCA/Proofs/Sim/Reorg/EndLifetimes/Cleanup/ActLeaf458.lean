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
  (LLBCα `Subtype.dresKept_m339A`);
* SLR-W (round m507A), the de-reservation under fresh visible shared loans with the current's
  covered visible shared loans hidden.

The new leaves are written only in the content of an activated reserved BORROW
(`Value.ActLeafC_m458B`): there an `RL(true)` of the content is never one an activated reserved
loan holds, so DEMOTE lowers the walk measure's second component.

This file proves the leaf-generic facts every reader of the AWc step reads: the nodes and
borrows of the leaf (`.read`, `.borrows`), its anchors (`.acKept`), its unreserved loans
(`Write.resKept_actLeaf_m458B`), its reserved borrows (`.notRb`, `.rbEqOn_m507A`), its pin
blockers (`.pinBlocked_m507A`, `.nonext_m507A`), the variable payloads and the BC view of the
written binding (`Env.actLeaf_writeAt_m458B`), and the position transport of a mutable borrow of
the written environment back to the source (`EnvWrite.insertActLeaf_back_m458B`).

Round m507A (`reports/bc3-wA-m507.md`): the fourth leaf SLR-W (`shrWrap L (RL(false){v'_c})`,
`Value.Hides_m453B v_c v'_c`); m458B's `.childOr` and `.leaf_m211B` (false for SLR-W: its wraps
have a visible child) are replaced by `.rbEqOn_m507A` and by the write read at the activated
reserved borrow above the leaf (`EnvWrite.awcArb_m507A`). Proof-only; no rule or invariant is
changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The SLR-W leaf (round m507A)

The fourth leaf `shrWrap L (RL(false, ℓ, α₀, ∅, τ_p, v'_c, true, β₀, β, τ_f, τs))` with
`Value.Hides_m453B v_c v'_c`: reads through the wraps, the settled loan, the hides. -/

/-- The head of the stack of wraps: the node itself or a visible shared loan. -/
theorem Value.shrWrap_head_m507A (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      Value.shrWrap_m117C L w = w ∨ ∃ ℓ γ w', Value.shrWrap_m117C L w = .shrLoan true ℓ γ w'
  | [] => .inl rfl
  | (ℓ, γ) :: _ => .inr ⟨ℓ, γ, _, rfl⟩

/-- **Reads through the stack of wraps**: a wrap, or a node of the wrapped value below them. -/
theorem Value.shrWrap_read_m507A : ∀ (L : List (LoanId × Option Lifetime)) {w y : Value}
    {R : PathElems}, Read (Value.shrWrap_m117C L w) R y →
    (∃ ℓ γ w', y = .shrLoan true ℓ γ w') ∨
      ∃ R', R = List.replicate L.length PathElem.loan ++ R' ∧ Read w R' y
  | [], _, _, R, hr => .inr ⟨R, by simp, hr⟩
  | (ℓ, γ) :: L, w, y, R, hr => by
      cases R with
      | nil => exact .inl ⟨ℓ, γ, _, Read.det hr (.base rfl rfl)⟩
      | cons e R =>
          obtain ⟨c, hc, hcR⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
              subst hc
              rcases Value.shrWrap_read_m507A L hcR with h | ⟨R', rfl, h⟩
              · exact .inl h
              · exact .inr ⟨R', by simp [List.replicate_succ], h⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.shrWrap_m117C, Value.childAt] at hc

/-- A node of the wrapped value is read below the wraps. -/
theorem Read.shrWrap_m507A : ∀ (L : List (LoanId × Option Lifetime)) {w y : Value}
    {R : PathElems}, Read w R y →
    Read (Value.shrWrap_m117C L w) (List.replicate L.length PathElem.loan ++ R) y
  | [], _, _, _, h => by simpa [Value.shrWrap_m117C] using h
  | (ℓ, γ) :: L, _, _, _, h => by
      simp only [List.length_cons, List.replicate_succ, List.cons_append]
      exact Read.cons_iff.mpr ⟨_, rfl, Read.shrWrap_m507A L h⟩

/-- Reads in a reserved loan: itself, or a node of its current. -/
theorem Value.resLoan_read_m507A {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v : Value} {vis : Bool}
    {R : PathElems} {y : Value} (hr : Read (.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs) R y) :
    (R = [] ∧ y = .resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs) ∨
      ∃ R', R = PathElem.loan :: R' ∧ Read v R' y := by
  cases R with
  | nil => exact .inl ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e R =>
      obtain ⟨c, hc, hcR⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨R, rfl, hcR⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **Reads in the SLR-W leaf**: a wrap, the settled loan, or, below it, a node of the overwritten
    reservation's current with hides inside it. -/
theorem Value.slrW_read_m507A {L : List (LoanId × Option Lifetime)} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v'_c : Value} {vis : Bool} (hh : Value.Hides_m453B v_c v'_c) {R : PathElems} {y : Value}
    (hr : Read (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs)) R y) :
    (∃ ℓ' γ w', y = .shrLoan true ℓ' γ w') ∨
      y = .resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs ∨
      ∃ R', R = List.replicate L.length PathElem.loan ++ PathElem.loan :: R' ∧
        ∃ y₀, Read (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) (PathElem.loan :: R') y₀ ∧
          Value.Hides_m453B y₀ y := by
  rcases Value.shrWrap_read_m507A L hr with h | ⟨R₁, rfl, h₁⟩
  · exact .inl h
  · rcases Value.resLoan_read_m507A h₁ with ⟨-, rfl⟩ | ⟨R', rfl, h₂⟩
    · exact .inr (.inl rfl)
    · obtain ⟨y₀, hy₀, hh₀⟩ := hh.read_back h₂
      exact .inr (.inr ⟨R', rfl, y₀, Read.cons_iff.mpr ⟨v_c, rfl, hy₀⟩, hh₀⟩)

/-- A hide writes no childless node but the hidden shared loan. -/
theorem Value.HideOne_m453B.childless_m507A {c x : Value} (h : Value.HideOne_m453B c x)
    (hx : ∀ e, x.childAt e = none) : ∃ ℓ β w, x = .shrLoan false ℓ β w := by
  obtain ⟨S, ℓ, β, w, -, -, -, hw⟩ := h
  cases S with
  | nil => exact ⟨ℓ, β, w, Read.det (.base rfl rfl) hw.readback⟩
  | cons e S =>
      obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hw.readback
      rw [hx e] at hc'
      cases hc'

/-- A childless node the hides produce, not a hidden shared loan, is the source's node. -/
theorem Value.Hides_m453B.eq_of_childless_m507A {y x : Value} (h : Value.Hides_m453B y x)
    (hx : ∀ e, x.childAt e = none) (hs : ∀ ℓ β w, x ≠ .shrLoan false ℓ β w) : y = x :=
  h.eq_of_target fun _ hc => by
    obtain ⟨ℓ, β, w, he⟩ := hc.childless_m507A hx
    exact hs ℓ β w he

/-- **The borrows across the hides**: a node the hides produce is no borrow, or it is the
    source's node. -/
theorem Value.Hides_m453B.borrow_eq_m507A {y x : Value} (h : Value.Hides_m453B y x) :
    ((∀ ℓ a₀ a p0 p w, x ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, x ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ y = x := by
  by_cases hm : ∃ ℓ a₀ a p0 p w, x = .mutBorrow ℓ a₀ a p0 p w
  · obtain ⟨ℓ, a₀, a, p0, p, w, rfl⟩ := hm
    exact .inr h.eq_of_mutBorrow
  by_cases hs : ∃ ℓ a₀ t₀ a t, x = .shrBorrow ℓ a₀ t₀ a t
  · obtain ⟨ℓ, a₀, t₀, a, t, rfl⟩ := hs
    exact .inr (h.eq_of_childless_m507A
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ he => by cases he))
  · exact .inl ⟨fun ℓ a₀ a p0 p w he => hm ⟨ℓ, a₀, a, p0, p, w, he⟩,
      fun ℓ a₀ t₀ a t he => hs ⟨ℓ, a₀, t₀, a, t, he⟩⟩

/-- The hides keep the dead and contained fold anchors. -/
theorem Value.Hides_m453B.anchors_m507A {c c' : Value} (h : Value.Hides_m453B c c')
    {Γa : BC.LftCtx} :
    (c.AnchorsDead Γa → c'.AnchorsDead Γa) ∧ (c.AnchorsContained Γa → c'.AnchorsContained Γa) := by
  induction h with
  | refl => exact ⟨id, id⟩
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ', β, w, -, -, hr', hw'⟩ := h₁
      have := hw'.anchors_of_anchors (Γa := Γa) hr' fun {Γa'} => ⟨id, id⟩
      exact ⟨fun h => this.1 (ih.1 h), fun h => this.2 (ih.2 h)⟩

/-- One hide permutes nothing out of the folds. -/
theorem Value.HideOne_m453B.folds_perm_m507A {c c' : Value} (h : Value.HideOne_m453B c c') :
    c'.folds.Perm c.folds := by
  obtain ⟨S, ℓ, β, w, -, -, hr, hw⟩ := h
  obtain ⟨r, hr', hp⟩ := hw.folds_perm
  obtain rfl := Read.det hr' hr
  simp only [Value.folds] at hp
  exact (List.perm_append_right_iff _).mp hp

/-- The hides keep the folds (up to permutation). -/
theorem Value.Hides_m453B.folds_perm_m507A {c c' : Value} (h : Value.Hides_m453B c c') :
    c'.folds.Perm c.folds := by
  induction h with
  | refl => exact .refl _
  | tail _ h₁ ih => exact h₁.folds_perm_m507A.trans ih

/-- One hide keeps the free live reservations (the write is along a loan spine). -/
theorem Value.HideOne_m453B.rlFreeCount_eq_m507A {c c' : Value} (h : Value.HideOne_m453B c c') :
    c'.rlFreeCount = c.rlFreeCount := by
  obtain ⟨S, ℓ, β, w, hS, -, hr, hw⟩ := h
  have := Write.rlFreeCount_add hw (.inr hS) hr
  simp only [Value.rlFreeCount] at this
  omega

/-- The hides keep the free live reservations. -/
theorem Value.Hides_m453B.rlFreeCount_eq_m507A {c c' : Value} (h : Value.Hides_m453B c c') :
    c'.rlFreeCount = c.rlFreeCount := by
  induction h with
  | refl => rfl
  | tail _ h₁ ih => rw [h₁.rlFreeCount_eq_m507A, ih]

theorem Value.shrWrap_folds_m507A (w : Value) :
    ∀ L : List (LoanId × Option Lifetime), (Value.shrWrap_m117C L w).folds = w.folds
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.folds]
      exact Value.shrWrap_folds_m507A w L

/-- `EnvWrite.hctx_eq` with the folds of the new node a permutation of the old one's. -/
theorem EnvWrite.hctx_eq_perm_m507A {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hf : new.folds.Perm old.folds) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          have h := (Env.folds_swap_perm hl hinner hwv).trans (hf.append_right _)
          exact Env.hctx_eq_of_folds_perm ((List.perm_append_left_iff _).mp h)

/-- **Reads in the SLR-W leaf, structurally** (round m531A): a wrap, the settled loan, or, below
    it, a node of the new current. -/
theorem Value.slrW_readR_m531A {L : List (LoanId × Option Lifetime)} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v'_c : Value} {R : PathElems} {y : Value}
    (hr : Read (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs)) R y) :
    (∃ ℓ' γ w', y = .shrLoan true ℓ' γ w') ∨
      y = .resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs ∨
      ∃ R', R = List.replicate L.length PathElem.loan ++ PathElem.loan :: R' ∧ Read v'_c R' y := by
  rcases Value.shrWrap_read_m507A L hr with h | ⟨R₁, rfl, h₁⟩
  · exact .inl h
  · rcases Value.resLoan_read_m507A h₁ with ⟨-, rfl⟩ | ⟨R', rfl, h₂⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨R', rfl, h₂⟩)

/-- **`Γ^Ω` is kept by a change of folds hiding nothing** (round m531A; the two-sided
    `Env.hctx_eq_of_folds_perm_nil`). -/
theorem Env.hctx_eq_of_folds_perm_nil2_m531A {Γ : BC.LftCtx} {Ω₁ Ω₂ : Env}
    {L₁ L₂ : List (List Lifetime × Option Lifetime)}
    (h : (Ω₁.folds ++ L₁).Perm (Ω₂.folds ++ L₂)) (hL₁ : ∀ f ∈ L₁, f.1 = [])
    (hL₂ : ∀ f ∈ L₂, f.1 = [])
    (hu : Ω₁.upConstraints = Ω₂.upConstraints := by rfl) : Env.hctx Γ Ω₁ = Env.hctx Γ Ω₂ := by
  have hm : ∀ f, f.1 ≠ [] → (f ∈ Ω₁.folds ↔ f ∈ Ω₂.folds) := by
    intro f hf
    constructor
    · intro h₁
      rcases List.mem_append.mp (h.mem_iff.mp (List.mem_append_left _ h₁)) with h₂ | h₂
      · exact h₂
      · exact absurd (hL₂ f h₂) hf
    · intro h₂
      rcases List.mem_append.mp (h.mem_iff.mpr (List.mem_append_left _ h₂)) with h₁ | h₁
      · exact h₁
      · exact absurd (hL₁ f h₁) hf
  have hne : ∀ (f : List Lifetime × Option Lifetime) (x : Lifetime), x ∈ f.1 → f.1 ≠ [] :=
    fun f x hx he => by rw [he] at hx; cases hx
  have hna : ∀ (f : List Lifetime × Option Lifetime) p, p ∈ foldAnchors f → f.1 ≠ [] :=
    fun f p hp he => by simp [foldAnchors, he] at hp
  exact Env.hctx_congr
    (fun x => by
      rw [Env.hidden_eq_folds, Env.hidden_eq_folds, List.mem_flatMap, List.mem_flatMap]
      exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, (hm f (hne f x hx)).mp hf, hx⟩,
        fun ⟨f, hf, hx⟩ => ⟨f, (hm f (hne f x hx)).mpr hf, hx⟩⟩)
    (fun p => by
      simp only [Env.anchors, List.mem_flatMap]
      exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, (hm f (hna f p hx)).mp hf, hx⟩,
        fun ⟨f, hf, hx⟩ => ⟨f, (hm f (hna f p hx)).mpr hf, hx⟩⟩) hu

/-- `EnvWrite.hctx_eq` with the folds of the new node those of the old one up to folds hiding
    nothing (round m531A). -/
theorem EnvWrite.hctx_eq_nil_m531A {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hf : ∃ (L L' M : List (List Lifetime × Option Lifetime)), old.folds.Perm (L ++ M) ∧
      new.folds.Perm (L' ++ M) ∧ (∀ f ∈ L, f.1 = []) ∧ ∀ f ∈ L', f.1 = []) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω := by
  obtain ⟨L, L', M, hold, hnew, hL, hL'⟩ := hf
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          have h := Env.folds_swap_perm hl hinner hwv
          have h₂ : (M ++ ((Ω.update π.pos out).folds ++ L)).Perm (M ++ (Ω.folds ++ L')) := by
            have h₃ := ((hold.append_right _).symm.trans h).trans (hnew.append_right _)
            have h₄ : (L ++ M ++ (Ω.update π.pos out).folds).Perm
                (M ++ ((Ω.update π.pos out).folds ++ L)) := by
              rw [List.append_assoc]
              exact List.perm_append_comm.trans (by rw [List.append_assoc])
            have h₅ : (L' ++ M ++ Ω.folds).Perm (M ++ (Ω.folds ++ L')) := by
              rw [List.append_assoc]
              exact List.perm_append_comm.trans (by rw [List.append_assoc])
            exact h₄.symm.trans (h₃.trans h₅)
          exact Env.hctx_eq_of_folds_perm_nil2_m531A ((List.perm_append_left_iff _).mp h₂) hL hL'

/-! ### The leaf -/

theorem Value.ActLeaf_m452I.dw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {d n : Value}
    (h : d.DeadWrapOf n) : Value.ActLeaf_m452I D Δ Γh d n := .inl h

theorem Value.ActLeafC_m458B.dw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {u d n : Value}
    (h : d.DeadWrapOf n) : Value.ActLeafC_m458B D Δ Γh u d n :=
  ⟨.inl h, .inl h⟩

/-- **The nodes of a leaf** (round m507A: restated for SLR-W; round m531A: SLR-W's content is
    related by `Value.LeafRel_m531A`): itself, a node of the replaced node `n`, a visible shared loan
    (a wrap), the settled loan, or a node of the new current `v'_c` of the reservation `n`. -/
theorem Value.ActLeaf_m452I.read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n x : Value} {R : PathElems} (hd : Value.ActLeaf_m452I D Δ Γh d n) (hr : Read d R x) :
    x = d ∨ (∃ R', Read n R' x) ∨ (∃ ℓ γ w, x = .shrLoan true ℓ γ w) ∨
      (∃ ℓ α₀ α τ_p v β₀ β τ_f τs, x = .resLoan false ℓ α₀ α τ_p v true β₀ β τ_f τs) ∨
      ∃ (v_c v'_c : Value) (R' : PathElems), Read n [.loan] v_c ∧
        Value.LeafRel_m531A D Δ Γh v_c v'_c ∧ Read v'_c R' x := by
  rcases hd with hdw | ⟨ρ, τ_N, rfl⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ |
    ⟨L, ℓ, α₀, α, τ_p, v_c, v'_c, vis, β₀, β, τ_f, τs, rfl, rfl, hh⟩
  · rcases hdw.read hr with h | ⟨R', h⟩
    · exact .inl h
    · exact .inr (.inl ⟨R', h⟩)
  · cases R with
    | nil => exact .inl (Read.det hr (.base rfl rfl))
    | cons e R' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact .inr (.inl ⟨R', hcr⟩)
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · cases R with
    | nil => exact .inl (Read.det hr (.base rfl rfl))
    | cons e R' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
        rw [Value.childAt_dresKept_m339A (α := α) (vis := vis) e] at hc
        exact .inr (.inl ⟨e :: R', Read.cons_iff.mpr ⟨c, hc, hcr⟩⟩)
  · rcases Value.slrW_readR_m531A hr with h | rfl | ⟨R', -, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨v_c, v'_c, R', Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩,
        hh, h⟩)))

/-- The SLR-W leaf is a visible shared loan or the settled loan. -/
theorem Value.slrW_head_m507A {L : List (LoanId × Option Lifetime)} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v'_c : Value} :
    (∃ ℓ' γ w', Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs) =
      .shrLoan true ℓ' γ w') ∨
    Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs) =
      .resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs :=
  (Value.shrWrap_head_m507A _ L).symm

/-- A leaf is not a variable binding. -/
theorem Value.ActLeaf_m452I.ne_var {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n) (name : String)
    (w : Value) : d ≠ .var name w := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ | ⟨L, ℓ, α₀, α, τ_p, v_c, v'_c, vis, β₀, β, τ_f, τs, -, rfl, -⟩
  · exact fun he => by cases he
  · exact fun he => by cases he
  · exact fun he => by cases he
  · exact fun he => by cases he
  · rcases Value.slrW_head_m507A (L := L) (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (β := β) (τ_p := τ_p)
      (τ_f := τ_f) (τs := τs) (v'_c := v'_c) with ⟨_, _, _, he⟩ | he
    · rw [he]
      exact fun h => by cases h
    · rw [he]
      exact fun h => by cases h

/-- A leaf is not a borrow. -/
theorem Value.ActLeaf_m452I.not_borrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n) :
    (∀ ℓ a₀ a p0 p w, d ≠ .mutBorrow ℓ a₀ a p0 p w) ∧ (∀ ℓ a₀ t₀ a t, d ≠ .shrBorrow ℓ a₀ t₀ a t) := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ | ⟨L, ℓ, α₀, α, τ_p, v_c, v'_c, vis, β₀, β, τ_f, τs, -, rfl, -⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · exact ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · rcases Value.slrW_head_m507A (L := L) (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (β := β) (τ_p := τ_p)
      (τ_f := τ_f) (τs := τs) (v'_c := v'_c) with ⟨_, _, _, he⟩ | he
    · rw [he]
      exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => by cases h⟩
    · rw [he]
      exact ⟨fun _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => by cases h⟩

/-- **The borrows of a leaf** (round m531A: restated): no borrow, or a node of `n`, or a mutable
    borrow with the header of a mutable borrow of `n` (SLR-W's content). -/
theorem Value.ActLeaf_m452I.borrows {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n) {R : PathElems}
    {y : Value} (hr : Read d R y) :
    ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ (∃ R', Read n R' y) ∨
      ∃ (R' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w w' : Value), y = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' ∧
        Read n R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  rcases hd.read hr with rfl | h | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨v_c, v'_c, R', hrc, hh, hy⟩
  · exact .inl hd.not_borrow
  · exact .inr (.inl h)
  · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => by cases he⟩
  · by_cases hm : ∃ ℓ a₀ a p0 p w, y = .mutBorrow ℓ a₀ a p0 p w
    · obtain ⟨ℓ, a₀, a, p0, p, w', rfl⟩ := hm
      obtain ⟨w, hw, -⟩ := hh.mb R' ℓ a₀ a p0 p w' hy
      exact .inr (.inr ⟨.loan :: R', ℓ, a₀, a, p0, p, w, w', rfl, hrc.append hw⟩)
    by_cases hs : ∃ ℓ a₀ t₀ a t, y = .shrBorrow ℓ a₀ t₀ a t
    · obtain ⟨ℓ, a₀, t₀, a, t, rfl⟩ := hs
      exact .inr (.inl ⟨.loan :: R', hrc.append (hh.sb R' ℓ a₀ t₀ a t hy)⟩)
    · exact .inl ⟨fun ℓ a₀ a p0 p w he => hm ⟨ℓ, a₀, a, p0, p, w, he⟩,
        fun ℓ a₀ t₀ a t he => hs ⟨ℓ, a₀, t₀, a, t, he⟩⟩

/-- **A leaf keeps the dead and contained fold anchors** of `n` (a VML checks `n`'s anchors dead
    in `kill ρ`: dead anchors stay dead in a kill; the content relation keeps them). -/
theorem Value.ActLeaf_m452I.acKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n) : n.ACKept d := by
  rcases hd with hdw | ⟨ρ, τ_N, rfl⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ |
    ⟨L, ℓ, α₀, α, τ_p, v_c, v'_c, vis, β₀, β, τ_f, τs, rfl, rfl, hh⟩
  · exact Value.ACKept.of_anchors hdw.anchors
  · intro Γa hd
    exact ⟨hd, fun hc => ⟨hd.kill (some ρ), hc⟩⟩
  · intro Γa hd
    exact ⟨hd, fun hc => hc⟩
  · intro Γa hd
    refine ⟨(Value.shrWrap_anchorsDead_m121D Γa _ L).mpr ((hh.anchors Γa).1 hd), fun hc => ?_⟩
    exact (Value.shrWrap_anchorsContained_m121D Γa _ L).mpr
      ⟨(hh.anchors _).1 hc.1, (hh.anchors _).2 hc.2⟩

/-- **A leaf keeps the unreserved loans** (DEMOTE and SLR-W add the settled one). -/
theorem Value.ActLeaf_m452I.resKept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n) : n.ResKept d := by
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ | ⟨L, ℓ, α₀, α, τ_p, v_c, v'_c, vis, β₀, β, τ_f, τs, rfl, rfl, hh⟩
  · intro r hr
    simpa [Value.resFalseLoans] using hr
  · intro r hr
    simpa [Value.resFalseLoans] using hr
  · intro r hr
    simpa [Value.resFalseLoans] using hr
  · exact Value.resKept_dresKept_m339A
  · intro r hr
    rw [Value.shrWrap_resFalseLoans_m121D]
    simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append, List.mem_cons] at hr ⊢
    exact .inr (hh.res r hr)

/-- A write of a leaf keeps the unreserved loans (`Write.resKept_deadWrap`'s twin). -/
theorem Write.resKept_actLeaf_m458B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {w w' n d : Value} {P : PathElems} (hdw : Value.ActLeaf_m452I D Δ Γh d n)
    (hw : Write w P d w') (hr : Read w P n) : w.ResKept w' :=
  hw.resKept_of fun r hr' => by
    obtain rfl := hr'.det hr
    exact hdw.resKept

/-- A leaf is not a reserved borrow. -/
theorem Value.ActLeaf_m452I.notRb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n) :
    ∀ res ℓ a₀ α τ_p τs b₀ β g f, d ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f := by
  intro _ _ _ _ _ _ _ _ _ _ he
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl⟩ |
    ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ | ⟨L, ℓ, α₀, α, τ_p, v_c, v'_c, vis, β₀, β, τ_f, τs, -, rfl, -⟩
  · cases he
  · cases he
  · cases he
  · cases he
  · rcases Value.slrW_head_m507A (L := L) (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (β := β) (τ_p := τ_p)
      (τ_f := τ_f) (τs := τs) (v'_c := v'_c) with ⟨_, _, _, he'⟩ | he'
    · rw [he'] at he
      cases he
    · rw [he'] at he
      cases he

/-- **`rb_hidden_eq` at a leaf** (round m507A; replaces m458B's `childOr`, false for SLR-W): every
    reserved borrow read in the leaf has the initial lifetimes of one of `n`'s (round m531A: the
    content relation keeps them). -/
theorem Value.ActLeaf_m452I.rbEqOn_m507A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} {H : List Lifetime}
    (hd : Value.ActLeaf_m452I D Δ Γh d n) (hn : n.RbEqOn H) : d.RbEqOn H := by
  intro P res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr hH
  rcases hd.read hr with he | ⟨R', hy⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ |
    ⟨v_c, v'_c, R', hrc, hh, hy⟩
  · exact absurd he.symm (hd.notRb _ _ _ _ _ _ _ _ _ _)
  · exact hn R' res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hy hH
  · cases he
  · cases he
  · obtain ⟨τs₀, hy₀⟩ := hh.rb R' res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hy
    exact hn (.loan :: R') res ℓ α₀ α τ_p τs₀ β₀ β τ_f_0 τ_f (hrc.append hy₀) hH

/-- **Every mutable borrow of a leaf lies strictly below a node of the leaf blocking pinning**
    (round m507A; the dead wrap, the VML, the settled loan). -/
theorem Value.ActLeaf_m452I.pinBlocked_m507A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n)
    {T : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read d T (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ T₁ e T₂ z, T = T₁ ++ e :: T₂ ∧ Read d T₁ z ∧ ∀ H, z.PinBlocks H := by
  have hself : (∀ H, d.PinBlocks H) →
      ∃ T₁ e T₂ z, T = T₁ ++ e :: T₂ ∧ Read d T₁ z ∧ ∀ H, z.PinBlocks H := by
    intro hb
    cases T with
    | nil => exact absurd (Read.det (.base rfl rfl) hr) (hd.not_borrow.1 _ _ _ _ _ _)
    | cons e T₂ => exact ⟨[], e, T₂, d, rfl, .base rfl rfl, hb⟩
  rcases hd with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl⟩ |
    ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ |
    ⟨L, ℓ', α₀', α', τ_p', v_c, v'_c, vis, β₀, β, τ_f, τs, rfl, rfl, -⟩
  · exact hself fun _ => by simp [Value.PinBlocks]
  · exact hself fun _ => by simp [Value.PinBlocks]
  · exact hself fun _ => by simp [Value.PinBlocks]
  · exact hself fun _ => by simp [Value.PinBlocks]
  · rcases Value.slrW_readR_m531A hr with ⟨_, _, _, he⟩ | he | ⟨R', rfl, -⟩
    · cases he
    · cases he
    · exact ⟨List.replicate L.length PathElem.loan, .loan, R', _, rfl,
        by simpa using Read.shrWrap_m507A L (.base rfl rfl), fun _ => by simp [Value.PinBlocks]⟩

/-- **No mutable borrow of a pinnable path lies at or below a written leaf** (round m507A; the
    position argument of the cover and trigger carries, replacing m471B's `blocks_m471B`, false
    for SLR-W: its top wrap is a visible shared loan). -/
theorem Value.ActLeaf_m452I.nonext_m507A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {root out n d : Value} {W P : PathElems}
    {H : Lifetime → Prop} (hd : Value.ActLeaf_m452I D Δ Γh d n) (hw : Write root W d out)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read out P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpin : out.PinnableAlong H P) :
    ∀ U, P ≠ W ++ U := by
  intro U hU
  subst hU
  obtain ⟨m, hm₁, hmU⟩ := Read.split hm
  obtain rfl := Read.det hm₁ hw.readback
  obtain ⟨T₁, e, T₂, z, rfl, hz, hb⟩ := hd.pinBlocked_m507A hmU
  exact hpin (W ++ T₁) e T₂ z (by simp) (hw.readback.append hz) (hb H)

/-- A leaf folds what `n` folds, up to folds hiding nothing (round m507A: the hides permute;
    round m531A: the content relation may unfold folds hiding nothing). -/
theorem Value.ActLeaf_m452I.folds {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {d n : Value} (hd : Value.ActLeaf_m452I D Δ Γh d n) :
    ∃ (L L' M : List (List Lifetime × Option Lifetime)), n.folds.Perm (L ++ M) ∧
      d.folds.Perm (L' ++ M) ∧ (∀ f ∈ L, f.1 = []) ∧ ∀ f ∈ L', f.1 = [] := by
  rcases hd with hdw | ⟨ρ, τ_N, rfl⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ |
    ⟨L, ℓ, α₀, α, τ_p, v_c, v'_c, vis, β₀, β, τ_f, τs, rfl, rfl, hh⟩
  · exact ⟨[], [], n.folds, .refl _, by rw [hdw.folds]; exact .refl _, by simp, by simp⟩
  · exact ⟨[], [], n.folds, .refl _, by simp [Value.folds], by simp, by simp⟩
  · exact ⟨[], [], _, .refl _, by simp [Value.folds], by simp, by simp⟩
  · obtain ⟨L₁, L₁', M, h₁, h₂, h₃, h₄⟩ := hh.folds
    refine ⟨L₁, L₁', M, by simpa only [Value.folds] using h₁, ?_, h₃, h₄⟩
    rw [Value.shrWrap_folds_m507A]
    simpa only [Value.folds] using h₂

/-- **The End-exit kit across a leaf** (`Env.ExitKitRest.deadWrapWrite` for any leaf): the leaf's
    pinned borrows and folded values are `n`'s (up to hides), its dead anchors `n`'s. -/
theorem Env.ExitKitRest.actLeafWrite_m458B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitKitRest D Δ Γ Ω) {π : Path} {n d : Value} {Dl : BC.DeclCtx}
    {Δl : TyVarCtx} {Γl : BC.LftCtx} (hdw : Value.ActLeaf_m452I Dl Δl Γl d n)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π d Ω') : Env.ExitKitRest D Δ Γ Ω' := by
  have hpc := h.pmbAnchorsHidden.envRead hr
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr (by rw [hw.hctx_eq_nil_m531A hr hdw.folds]) ?_
      (fun _ hd => (hdw.acKept hd).1), Env.PhiFoldExists.envWrite_reads h.phiFoldExists hw ?_⟩
  · intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hq hα
    rcases hdw.read hq with he | ⟨Q', hQ'⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ |
      ⟨v_c, v'_c, R', hrc, hh, hy⟩
    · rcases hdw with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl⟩ |
        ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β', τ_f, τs, rfl, rfl⟩ |
        ⟨L, ℓ', α₀', α', τ_p', v_c, v'_c, vis, β₀, β', τ_f, τs, -, rfl, -⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · rcases Value.slrW_head_m507A (L := L) (ℓ := ℓ') (α₀ := α₀') (β₀ := β₀) (β := β')
          (τ_p := τ_p') (τ_f := τ_f) (τs := τs) (v'_c := v'_c) with ⟨_, _, _, he'⟩ | he'
        · rw [he'] at he
          cases he
        · rw [he'] at he
          cases he
    · exact hpc Q' ℓ α₀ β τ_p_0 τ_p τ_c u hQ' hα
    · cases he
    · cases he
    · obtain ⟨τ_c₀, hy₀⟩ := hh.pmb R' ℓ α₀ β τ_p_0 τ_p τ_c u hy
      exact hpc (.loan :: R') ℓ α₀ β τ_p_0 τ_p τ_c₀ u (hrc.append hy₀) hα
  · intro Q T m cons hdr τs vs ηs ζ hq
    rcases hdw.read hq with he | ⟨Q', hQ'⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩ |
      ⟨v_c, v'_c, R', hrc, hh, hy⟩
    · rcases hdw with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ρ, τ_N, rfl⟩ |
        ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β', τ_f, τs', rfl, rfl⟩ |
        ⟨L, ℓ', α₀', α', τ_p', v_c, v'_c, vis, β₀, β', τ_f, τs', -, rfl, -⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · rcases Value.slrW_head_m507A (L := L) (ℓ := ℓ') (α₀ := α₀') (β₀ := β₀) (β := β')
          (τ_p := τ_p') (τ_f := τ_f) (τs := τs') (v'_c := v'_c) with ⟨_, _, _, he'⟩ | he'
        · rw [he'] at he
          cases he
        · rw [he'] at he
          cases he
    · cases hr with
      | base hl hrc => exact h.phiFoldExists (π := π ++ Q') (.base hl (hrc.append hQ'))
    · cases he
    · cases he
    · have hy₀ := hh.phi R' T m cons hdr τs vs ηs ζ hy
      cases hr with
      | base hl hrc' =>
          exact h.phiFoldExists (π := π ++ (.loan :: R')) (.base hl (hrc'.append (hrc.append hy₀)))

/-- A write through an activated reserved borrow writes an activated reserved borrow with the same
    header. -/
theorem Write.arb_out_m507A {a β : Option Lifetime} {τ_p τ_f : BC.Ty} {c nv out : Value}
    {e : PathElem} {S : PathElems}
    (h : Write (.activatedResBorrow a τ_p β τ_f c) (e :: S) nv out) :
    ∃ c', out = .activatedResBorrow a τ_p β τ_f c' := by
  cases h with
  | activatedResBorrow hv hP hout hinner =>
      injection hv with h1 h2 h3 h4 h5
      subst h1 h2 h3 h4
      exact ⟨_, hout⟩
  | _ => simp_all

/-- **An AWc write seen at its activated reserved borrow** (round m507A, `Env.AWcArb_m456A`): the
    write of the leaf at `π` is the write, at the activated reserved borrow above it, of an
    activated reserved borrow with the same header. -/
theorem EnvWrite.awcArb_m507A {Ω Ω' : Env} {π : Path} {d : Value} (hw : EnvWrite Ω π d Ω')
    (ha : Env.AWcArb_m456A Ω π) :
    ∃ (Q : PathElems) (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c c' : Value), EnvRead Ω ⟨π.pos, Q⟩ (.activatedResBorrow a τ_p β τ_f c) ∧
      EnvWrite Ω ⟨π.pos, Q⟩ (.activatedResBorrow a τ_p β τ_f c') Ω' := by
  obtain ⟨Q, P, a, τ_p, β, τ_f, c, hπ, hrA, -⟩ := ha
  cases hw with
  | base hl hwr he =>
      rw [hπ] at hwr
      obtain ⟨y, y', hry, hwy, hwy'⟩ := Write.split hwr
      obtain ⟨hl', hrA'⟩ := hrA
      rw [hl] at hl'
      obtain rfl := Option.some.inj hl'
      obtain rfl := Read.det hry hrA'
      obtain ⟨c', rfl⟩ := Write.arb_out_m507A hwy
      exact ⟨Q, a, τ_p, β, τ_f, c, c', .base hl hry, .base hl hwy' he⟩

/-! ### The written binding -/

/-- **The write of a leaf through a content container** (`Env.exitWrapDR_writeAt` for any leaf):
    the BC view of the binding is kept, the outer frames are transported, and every variable
    payload of the new environment was one of the old (the leaf's nodes are itself or `n`'s). -/
theorem Env.actLeaf_writeAt_m458B {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {K K' : Value} {e₀ : PathElem} {P : PathElems} {c old f' d : Value}
    {Dl : BC.DeclCtx} {Δl : TyVarCtx} {Γl : BC.LftCtx} (hdw : Value.ActLeaf_m452I Dl Δl Γl d old)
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
  · rcases hdw.read hn with he | ⟨R, hR⟩ | ⟨_, _, _, he⟩ |
      ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨v_c, v'_c, R', hrc, hh, hy⟩
    · exact absurd he.symm (hdw.ne_var name w)
    · exact ⟨⟨i, (Q ++ e₀ :: P) ++ R⟩, .base hl (hrAll.append hR)⟩
    · cases he
    · cases he
    · exact ⟨⟨i, (Q ++ e₀ :: P) ++ (.loan :: R')⟩,
        .base hl (hrAll.append (hrc.append (hh.var R' name w hy)))⟩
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

/-- Below an SLR-W leaf written at `π`, the folded ancestors hiding a lifetime are the source's
    (the list twin of `EnvWrite.insideFoldedHiding_insertSlr_m453B`). -/
theorem EnvWrite.insideFoldedHiding_insertSlrW_m507A {E E' : Env} {π : Path}
    {L : List (LoanId × Option Lifetime)} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value} {vis : Bool} {Dl : BC.DeclCtx}
    {Δl : TyVarCtx} {Γl : BC.LftCtx} (hh : Value.LeafRel_m531A Dl Δl Γl v_c v'_c)
    (hr : EnvRead E π (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hw : EnvWrite E π
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v'_c true β₀ β τ_f τs)) E')
    {R' : PathElems} {a : Lifetime}
    (hi : E.InsideFoldedHiding (π ++ (PathElem.loan :: R')) a) :
    E'.InsideFoldedHiding (π ++ (List.replicate L.length PathElem.loan ++ PathElem.loan :: R')) a := by
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, hT, hra, hf⟩
  · have hne : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := fun e S h => by
      have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
      have := congrArg List.length h'
      simp at this
    exact ((hw.insideFoldedHiding_iff π hne).mpr hi).append _
  · obtain ⟨Tau, n, αs, τs', υs, ηs, ζ, φ, rfl, hη⟩ := hf
    cases a' with
    | nil => cases Read.det hra (.base rfl rfl)
    | cons e₁ a'' =>
        obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hra
        cases e₁ with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            simp only [List.cons_append, List.cons.injEq, true_and] at hT
            subst hT
            have hy' := hh.hide _ Tau n αs τs' υs ηs ζ φ hdr (List.ne_nil_of_mem hη)
            have h₀ := Env.InsideFoldedHiding.of_read hw.read_written
              (a := List.replicate L.length PathElem.loan ++ PathElem.loan :: a'') (e := e) (S := S)
              (Read.shrWrap_m507A L (Read.cons_iff.mpr ⟨_, rfl, hy'⟩))
              ⟨Tau, n, αs, τs', υs, ηs, ζ, φ, rfl, hη⟩
            simpa using h₀
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **A mutable borrow of the environment written with a leaf, back in the source** (the twins
    `EnvWrite.insertDW_back` / `EnvWrite.insertVml_back`, and the same-position case of DEMOTE):
    strictly below the leaf it is one of `n`'s, at a source position extending `π` whose hiding
    folds it keeps; elsewhere it is the source's, possibly with the leaf written below it. -/
theorem EnvWrite.insertActLeaf_back_m458B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {E E' : Env} {π : Path} {n d : Value}
    (hdw : Value.ActLeaf_m452I D Δ Γh d n) (hr : EnvRead E π n) (hw : EnvWrite E π d E')
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ (T T' : PathElems) (w₀ : Value), q = π ++ T ∧ T ≠ [] ∧
      EnvRead E (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a) ∧
      ∀ (o : Option Lifetime) (τ : BC.Ty), (HasType D Δ Γh ∅ w₀ τ → HasType D Δ Γh ∅ w' τ) ∧
        (HasType D Δ (Γh.killOpt o) ∅ w₀ τ → HasType D Δ (Γh.killOpt o) ∅ w' τ)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ d w')) := by
  rcases hdw with hdw | ⟨ρ, τ_N, rfl⟩ | ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ |
    ⟨L, ℓ', α₀', α', τ_p', v_c, v'_c, vis, β₀, β, τ_f, τs, rfl, rfl, hh⟩
  · rcases EnvWrite.insertDW_back hdw hr hw hx with ⟨T', rfl, hx₀, hIFH, -⟩ | h
    · exact .inl ⟨.bot :: T', T', w', rfl, List.cons_ne_nil _ _, hx₀, hIFH, fun _ _ => ⟨id, id⟩⟩
    · exact .inr h
  · rcases EnvWrite.insertVml_back hr hw hx with ⟨T', rfl, hx₀, hIFH, -⟩ | h
    · exact .inl ⟨.loan :: T', T', w', rfl, List.cons_ne_nil _ _, hx₀, hIFH, fun _ _ => ⟨id, id⟩⟩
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
          refine .inl ⟨e :: S, e :: S, w', rfl, List.cons_ne_nil _ _, ?_,
            fun a hi => EnvWrite.insideFoldedHiding_dres_m458B hr hw hi, fun _ _ => ⟨id, id⟩⟩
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
            | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants
            | ifThenElse => simp_all

  · rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
      ⟨S, hπ, hne, old, hold, hwo⟩
    · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
      subst hq
      exact ⟨rfl, List.prefix_append _ _⟩
    · rcases Value.slrW_readR_m531A hS with ⟨_, _, _, he⟩ | he | ⟨R', rfl, hy⟩
      · cases he
      · cases he
      · obtain ⟨w₀, hw₀, htr⟩ := hh.mb R' ℓ α₀ α τ_p_0 τ_p w' hy
        refine .inl ⟨_, PathElem.loan :: R', w₀, rfl, by simp, ?_,
          fun a hi => EnvWrite.insideFoldedHiding_insertSlrW_m507A hh hr hw hi, htr⟩
        obtain ⟨p, P⟩ := π
        exact EnvRead.append hr (Read.cons_iff.mpr ⟨v_c, rfl, hw₀⟩)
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

end BorrowCheck.LLBCA

end
