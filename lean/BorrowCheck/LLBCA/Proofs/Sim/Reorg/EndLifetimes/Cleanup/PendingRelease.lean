module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkKit

/-!
# The walk's end releases the pending landed subjects below a landing slot (round m40, w3)

F-a1's pending live forms (`Call.Env.KillStepsCarryQ`, `reports/bc3-w2-m33.md`) are owed only
inside a folded value not hiding the subject's initial lifetime (IFNH). A position IFNH is read
along a folded spine, crossing no forgettability source and entering no activated content: the
visibility `Env.InsideFoldedNotHiding` reads crosses only spine steps. So a live-viewed mutable
borrow below an outer landing slot that is still IFNH is an instance of the walk's landing
trigger (`Env.LandingTrigger`), and at the walk's end (`¬ Env.LandingTrigger`) no such subject is
IFNH: its pending live form is released (`Env.not_ifnh_of_noLandingTrigger_m40w3`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A visible-up-to-folded step is a spine step crossing no forgettability source. -/
theorem Value.upToFoldedChildAt_spine_m40w3 {v c : Value} {e : PathElem}
    (h : v.upToFoldedChildAt e = some c) :
    v.childAt e = some c ∧ v.FoldedSpineAlong [e] ∧ v.forgetSourceAt e = none := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.upToFoldedChildAt] at h
          exact ⟨by simpa [Value.childAt] using h, ⟨c, h, trivial⟩, rfl⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.upToFoldedChildAt] at h
  | adt T n b hd τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp only [Value.upToFoldedChildAt] at h
          exact ⟨by simpa [Value.childAt] using h, ⟨c, h, trivial⟩, rfl⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.upToFoldedChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.upToFoldedChildAt] at h
          exact ⟨by simpa [Value.childAt] using h, ⟨c, h, trivial⟩, rfl⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.upToFoldedChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.upToFoldedChildAt, Option.some.injEq] at h
              subst h
              exact ⟨rfl, trivial, rfl⟩
          | deref | field | bot | var | cycle | ifThenElse => simp [Value.upToFoldedChildAt] at h
      | false =>
          cases e with
          | loan | deref | field | bot | var | cycle | ifThenElse =>
              simp [Value.upToFoldedChildAt] at h
  | mutBorrow | box =>
      cases e with
      | deref =>
          simp only [Value.upToFoldedChildAt, Option.some.injEq] at h
          subst h
          exact ⟨rfl, trivial, rfl⟩
      | loan | field | bot | var | cycle | ifThenElse => simp [Value.upToFoldedChildAt] at h
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.upToFoldedChildAt, Option.some.injEq] at h
          subst h
          exact ⟨rfl, trivial, rfl⟩
      | deref | field | bot | var | cycle | ifThenElse => simp [Value.upToFoldedChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.upToFoldedChildAt, Option.some.injEq] at h
          subst h
          exact ⟨rfl, trivial, rfl⟩
      | deref | field | bot | var | cycle | loan => simp [Value.upToFoldedChildAt] at h
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      cases e with
      | deref | field | bot | var | cycle | loan | ifThenElse =>
          simp [Value.upToFoldedChildAt] at h

/-- A visible step is a visible-up-to-folded one. -/
theorem Value.visibleChildAt_upToFolded_m40w3 {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : v.upToFoldedChildAt e = some c := by
  cases v with
  | adt T n b =>
      cases b with
      | true => cases e with
        | field i => simpa [Value.visibleChildAt, Value.upToFoldedChildAt] using h
        | deref | loan | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt] at h
      | false => cases e with
        | field | deref | loan | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true => cases e with
        | loan => simpa [Value.visibleChildAt, Value.upToFoldedChildAt] using h
        | deref | field | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt] at h
      | false => cases e with
        | loan | deref | field | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt] at h
  | tuple =>
      cases e with
      | field => simpa [Value.visibleChildAt, Value.upToFoldedChildAt] using h
      | deref | bot | var | cycle | loan | ifThenElse => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          have h' : n < V.length ∧ vs[i]? = some c := by simpa [Value.visibleChildAt] using h
          simpa [Value.upToFoldedChildAt] using h'.2
      | deref | bot | var | cycle | loan | ifThenElse => simp [Value.visibleChildAt] at h
  | mutBorrow | box =>
      cases e with
      | deref => simpa [Value.visibleChildAt, Value.upToFoldedChildAt] using h
      | field | bot | var | cycle | loan | ifThenElse => simp [Value.visibleChildAt] at h
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan => simpa [Value.visibleChildAt, Value.upToFoldedChildAt] using h
      | deref | field | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse => simpa [Value.visibleChildAt, Value.upToFoldedChildAt] using h
      | deref | field | bot | var | cycle | loan => simp [Value.visibleChildAt] at h
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      cases e with
      | deref | field | bot | var | cycle | loan | ifThenElse => simp [Value.visibleChildAt] at h

/-- **A path visible up to folded values is a folded spine crossing no forgettability source.** -/
theorem Value.VisibleAlongUpToFolded.spine_m40w3 : ∀ {X : PathElems} {v : Value},
    v.VisibleAlongUpToFolded X → v.FoldedSpineAlong X ∧ v.ForgetFreeAlong X
  | [], _, _ => ⟨trivial, trivial⟩
  | e :: X, v, h => by
      obtain ⟨c, hc, hX⟩ := Value.visibleAlongUpToFolded_cons.mp h
      obtain ⟨hch, hs, hf⟩ := Value.upToFoldedChildAt_spine_m40w3 hc
      obtain ⟨ih₁, ih₂⟩ := Value.VisibleAlongUpToFolded.spine_m40w3 hX
      refine ⟨Value.foldedSpineAlong_cons_iff.mpr ⟨hs, c, hch, ih₁⟩, hf, fun c' hc' => ?_⟩
      rw [hch] at hc'
      cases hc'
      exact ih₂

/-- A visible path is visible up to folded values. -/
theorem Value.VisibleAlong.upToFolded_m40w3 : ∀ {X : PathElems} {v : Value},
    v.VisibleAlong X → v.VisibleAlongUpToFolded X
  | [], _, _ => trivial
  | e :: X, v, h => by
      obtain ⟨c, hc, hX⟩ := Value.visibleAlong_cons.mp h
      exact Value.visibleAlongUpToFolded_cons.mpr
        ⟨c, Value.visibleChildAt_upToFolded_m40w3 hc, Value.VisibleAlong.upToFolded_m40w3 hX⟩

/-- **An IFNH position is read along a folded spine crossing no forgettability source.** -/
theorem Env.InsideFoldedNotHiding.spine_m40w3 {Ω : Env} {π : Path} {α₀ : Lifetime}
    {b : BC.Binder} {root : Value} (hb : Ω.bindings[π.pos]? = some (b, root))
    (h : Ω.InsideFoldedNotHiding π α₀) :
    root.FoldedSpineAlong π.projs ∧ root.ForgetFreeAlong π.projs := by
  obtain ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hπ, hvis, hrf, -, hυ, hS⟩ := h
  obtain ⟨x, v, hbv, hv⟩ := hvis
  rw [hpos, hb] at hbv
  obtain rfl : v = root := (Prod.mk.inj (Option.some.inj hbv)).2.symm
  have hrf' : Read v π_f.projs (.adt T n false αs τs υs ηs ζ φ) := by
    cases hrf with
    | base hl hr =>
        have hl' : Ω.lookup π_f.pos = some v := by simp [Env.lookup, hpos, hb]
        rw [hl'] at hl
        cases hl
        exact hr
  have htail : (Value.adt T n false αs τs υs ηs ζ φ).VisibleAlongUpToFolded (.field k :: S) :=
    Value.visibleAlongUpToFolded_cons.mpr
      ⟨υ, by simpa [Value.upToFoldedChildAt] using hυ, Value.VisibleAlong.upToFolded_m40w3 hS⟩
  obtain ⟨hs₁, hf₁⟩ := Value.VisibleAlongUpToFolded.spine_m40w3 hv
  obtain ⟨hs₂, hf₂⟩ := Value.VisibleAlongUpToFolded.spine_m40w3 htail
  rw [hπ]
  refine ⟨(Value.FoldedSpineAlong.append_iff_tuD hrf').mpr ⟨hs₁, hs₂⟩,
    hf₁.append fun w hw => ?_⟩
  obtain rfl := Read.det hw hrf'
  exact hf₂

/-- **At the walk's end, a live-viewed mutable borrow below an outer landing slot is not IFNH**
    (round m40, w3; the release of F-a1's pending live forms, `reports/bc3-w2-m33.md` §3): an IFNH
    position is on a folded spine, forget-free and outside activated content
    (`Env.InsideFoldedNotHiding.spine_m40w3`, `Env.not_insideFoldedNotHiding_of_arl`), so such a
    borrow is an instance of the landing trigger. Stated for an environment `E` whose binding `p`
    is `Ω`'s binding `i` (the frames below the current one at some depth). -/
theorem Env.not_ifnh_of_noLandingTrigger_m40w3 {Ω₀ Ω E : Env}
    (hnl : ¬ Env.LandingTrigger Ω₀ Ω) {i p : Nat} (hE : E.bindings[p]? = Ω.bindings[i]?)
    {P S : PathElems} {α₀ : Lifetime}
    (hslot : Env.LandingSlot Ω₀ Ω i P α₀) {ℓ : LoanId} {a₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead E ⟨p, P ++ S⟩ (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w))
    (β : Lifetime) : ¬ E.InsideFoldedNotHiding ⟨p, P ++ S⟩ β := by
  intro hin
  obtain ⟨-, x, r₀, root, -, -, hb, -, -, -⟩ := id hslot
  have hb' : E.bindings[(⟨p, P ++ S⟩ : Path).pos]? = some (.named x, root) := hE.trans hb
  obtain ⟨hs, hf⟩ := Env.InsideFoldedNotHiding.spine_m40w3 hb' hin
  have harl : ¬ root.InArlArbContent P := by
    rintro ⟨Q₀, R, u, rfl, hru, hu⟩
    exact Env.not_insideFoldedNotHiding_of_arl hb'
      ⟨Q₀, R ++ S, u, by simp, hru, hu⟩ β hin
  have hrd : Read root (P ++ S) (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        have hl' : E.lookup p = some root := by simp [Env.lookup, hb']
        change E.lookup p = _ at hl
        rw [hl'] at hl
        cases hl
        exact hrd
  exact hnl ⟨i, P, α₀, S, x, root, ℓ, a₀, a, τ_p_0, τ_p, w, hslot, hb,
    Value.FoldedSpineAlong.of_append_m21 hs, harl, hrd, hf⟩

/-- Proof-only (round m141A, port of m140D's §3): **the restricted landing trigger is a landing
    trigger** (`Env.not_ifnh_of_noLandingTrigger_m40w3`). -/
theorem Env.LandingTriggerI_m140D.toOld {Ω₀ Ω : Env} (h : Env.LandingTriggerI_m140D Ω₀ Ω) :
    Env.LandingTrigger Ω₀ Ω := by
  obtain ⟨i, P, α₀, S, ℓ, a₀, a, τ_p_0, τ_p, w, β, hslot, hr, hin⟩ := h
  by_contra hnl
  exact Env.not_ifnh_of_noLandingTrigger_m40w3 hnl (E := Ω) (i := i) (p := i) rfl hslot hr β hin

/-- IFNH transports between bindings with the same contents (round m141A, port of m140D). -/
theorem Env.InsideFoldedNotHiding.congr_m140D {E Ω : Env} {p i : Nat}
    (hE : E.bindings[p]? = Ω.bindings[i]?) {W : PathElems} {β : Lifetime}
    (h : E.InsideFoldedNotHiding ⟨p, W⟩ β) : Ω.InsideFoldedNotHiding ⟨i, W⟩ β := by
  obtain ⟨π_f, k, S, T, n, hd, τs, υs, ηs, ζ, φ, υ, hpos, hπ, ⟨x, v, hbv, hv⟩, hrf, hη, hυ, hS⟩ := h
  have hpos' : π_f.pos = p := hpos
  have hbΩ : Ω.bindings[i]? = some (.named x, v) := by rw [← hE, ← hpos']; exact hbv
  refine ⟨⟨i, π_f.projs⟩, k, S, T, n, hd, τs, υs, ηs, ζ, φ, υ, rfl, hπ, ⟨x, v, hbΩ, hv⟩, ?_, hη,
    hυ, hS⟩
  cases hrf with
  | base hl hr =>
      have hl' : E.lookup π_f.pos = some v := by simp [Env.lookup, hbv]
      rw [hl'] at hl
      cases hl
      exact .base (by simp [Env.lookup, hbΩ]) hr

/-- Proof-only (round m141A, port of m140D's §3): **B8's reader of the walk's end only needs the
    restricted trigger** — the statement of `Env.not_ifnh_of_noLandingTrigger_m40w3` from
    `¬ Env.LandingTriggerI_m140D`. -/
theorem Env.not_ifnh_of_noLandingTriggerI_m140D {Ω₀ Ω E : Env}
    (hnl : ¬ Env.LandingTriggerI_m140D Ω₀ Ω) {i p : Nat} (hE : E.bindings[p]? = Ω.bindings[i]?)
    {P S : PathElems} {α₀ : Lifetime}
    (hslot : Env.LandingSlot Ω₀ Ω i P α₀) {ℓ : LoanId} {a₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead E ⟨p, P ++ S⟩ (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w))
    (β : Lifetime) : ¬ E.InsideFoldedNotHiding ⟨p, P ++ S⟩ β := by
  intro hin
  obtain ⟨-, x, r₀, root, -, -, hb, -, -, -⟩ := id hslot
  have hbE : E.bindings[p]? = some (.named x, root) := hE.trans hb
  have hrΩ : EnvRead Ω ⟨i, P ++ S⟩ (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        have hl' : E.lookup p = some root := by simp [Env.lookup, hbE]
        change E.lookup p = _ at hl
        rw [hl'] at hl
        cases hl
        exact .base (by simp [Env.lookup, hb]) hrd
  exact hnl ⟨i, P, α₀, S, ℓ, a₀, a, τ_p_0, τ_p, w, β, hslot, hrΩ, hin.congr_m140D hE⟩

/-! ### P2, BC-visible slice (round m45, w3; `reports/bc3-w3-m44.md` §1) -/

/-- A hidden lifetime is live in `Γ^Ω`. -/
private theorem Env.hidden_live_hctx_m45w3 {Γ : BC.LftCtx} {Ω : Env} {y : Lifetime}
    (hy : y ∈ Ω.hidden) : BC.LftLive (Env.hctx Γ Ω) y :=
  (Env.hctx_live_iff Γ Ω y).mpr ((BC.LftCtx.extend_nil_live Γ Ω.hidden y).mpr (.inr hy))

/-- **A reserved borrow at a BC-visible position of a named binding has no hidden reservation
    lifetime** (P2's visible slice): in `Γ^Ω` a hidden lifetime is below hidden lifetimes only
    (`Env.hctx_lftLe_hidden`), so the borrow's current reservation lifetime, at or above its
    initial one, would be hidden; it is either in its BC view (`res = true`), which `hidden_wf`
    excludes, or dead (`res = false`), while hidden lifetimes are live in `Γ^Ω`. -/
theorem Env.resBorrow_alpha0_not_hidden_m45w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ allowDead)
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {x : String} {root : Value} {P : PathElems}
    (hb : (BC.Binder.named x, root) ∈ Ω.bindings) (hvis : root.VisibleAlong P)
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty}
    {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty}
    (hr : Read root P (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) : α₀ ∉ Ω.hidden := by
  intro hα
  obtain ⟨Α', hn⟩ := (hwf _ hb).read hr hD
  obtain ⟨hle, -, -, hres, -⟩ := hn
  rcases Env.hctx_lftLe_hidden hhw.not_live hup hle α₀ rfl hα with
    ⟨y, hy, hyh⟩ | ⟨c, hcu, y, hy, hcy⟩
  · obtain rfl : α = y := Option.some.inj hy
    cases res with
    | true =>
        have hm : α ∈ root.toBC.lifetimes := Read.toBC_lifetimes_subset hr hvis (by
          simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
        have hin : α ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, hm⟩
        rw [hhw.2.2.1 x root hb] at hin
        exact Finset.notMem_empty _ hin
    | false =>
        exact BC.LftDead.not_live (hres rfl) (Env.hidden_live_hctx_m45w3 hyh)
  · obtain rfl : α = y := Option.some.inj hy
    cases res with
    | true =>
        have hm : α ∈ root.toBC.lifetimes := Read.toBC_lifetimes_subset hr hvis (by
          simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
        exact hup.2.1 c hcu α hcy x root hb hm
    | false =>
        exact BC.LftDead.not_live (hres rfl)
          (Finset.mem_union_left _ (hcy.live (hup.1 c hcu).2))

/-- **A reserved loan at a BC-visible position of a named binding has no hidden reservation
    lifetime** (P2's visible slice): its borrow lifetimes `β₀ ≤ β` are then hidden or above an
    upward target, and `β` is either in its BC view (`res = true`, or a visible mutable loan), which
    `hidden_wf` / `up_wf` excludes, or dead (a hidden mutable-loan view), while both hidden and
    upward-target lifetimes are live in `Γ^Ω`. -/
theorem Env.resLoan_alpha0_not_hidden_m45w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ allowDead)
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {x : String} {root : Value} {P : PathElems}
    (hb : (BC.Binder.named x, root) ∈ Ω.bindings) (hvis : root.VisibleAlong P)
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {v_c : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : Read root P (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) : α₀ ∉ Ω.hidden := by
  intro hα
  obtain ⟨Α', hn⟩ := (hwf _ hb).read hr hD
  obtain ⟨-, hββ, hαβ, -, -, -, -, -, hvisd, -⟩ := hn
  rcases Env.hctx_lftLe_hidden hhw.not_live hup (hαβ.trans hββ) α₀ rfl hα with
    ⟨z, hz, hzh⟩ | ⟨c, hcu, z, hz, hcz⟩
  · subst hz
    have hview : z ∈ root.toBC.lifetimes → False := fun hm => by
      have hin : z ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzh, hm⟩
      rw [hhw.2.2.1 x root hb] at hin
      exact Finset.notMem_empty _ hin
    cases res with
    | true =>
        exact hview (Read.toBC_lifetimes_subset hr hvis (by
          simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
    | false =>
        cases vis with
        | true =>
            exact hview (Read.toBC_lifetimes_subset hr hvis (by
              simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
        | false =>
            exact BC.LftDead.not_live (hvisd rfl) (Env.hidden_live_hctx_m45w3 hzh)
  · subst hz
    have hview : z ∈ root.toBC.lifetimes → False := fun hm =>
      hup.2.1 c hcu z hcz x root hb hm
    cases res with
    | true =>
        exact hview (Read.toBC_lifetimes_subset hr hvis (by
          simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
    | false =>
        cases vis with
        | true =>
            exact hview (Read.toBC_lifetimes_subset hr hvis (by
              simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
        | false =>
            exact BC.LftDead.not_live (hvisd rfl)
              (Finset.mem_union_left _ (hcz.live (hup.1 c hcu).2))

/-- **A reserved borrow with a hidden reservation lifetime is still reserved** (`res = true`;
    round m47, w3): at any position of any binding, its current reservation lifetime is at or above
    the hidden `α₀` in `Γ^Ω`, hence hidden or above an upward target (`Env.hctx_lftLe_hidden`),
    hence live in `Γ^Ω`, while `res = false` asks it dead. -/
theorem Env.resBorrow_res_of_hidden_m47w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ allowDead)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) {b : BC.Binder} {root : Value}
    {P : PathElems} (hb : (b, root) ∈ Ω.bindings)
    {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty}
    {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty}
    (hr : Read root P (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) (hα : α₀ ∈ Ω.hidden) :
    res = true := by
  obtain ⟨Α', hn⟩ := (hwf _ hb).read hr hD
  obtain ⟨hle, -, -, hres, -⟩ := hn
  rcases Env.hctx_lftLe_hidden hX hup hle α₀ rfl hα with ⟨y, hy, hyh⟩ | ⟨c, hcu, y, hy, hcy⟩
  · obtain rfl : α = y := Option.some.inj hy
    cases res with
    | true => rfl
    | false => exact absurd (Env.hidden_live_hctx_m45w3 hyh) (BC.LftDead.not_live (hres rfl))
  · obtain rfl : α = y := Option.some.inj hy
    cases res with
    | true => rfl
    | false =>
        exact absurd (Finset.mem_union_left _ (hcy.live (hup.1 c hcu).2))
          (BC.LftDead.not_live (hres rfl))

end BorrowCheck.LLBCA

end
