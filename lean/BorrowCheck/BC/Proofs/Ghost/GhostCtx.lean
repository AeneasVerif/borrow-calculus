/-
  BorrowCheck.BC.Proofs.Ghost.GhostCtx — L6: the typing context `Γ♭` of a
  lifetime context with ghost lifetimes, under the context operations.

  In the ghost-lifetime design (`reports/ghost-phase0.md`, § 2 (b)), an LLBCα
  lifetime context is a BC lifetime context `Γ` (the *machine* context) with a
  finite set `G` of *ghost* lifetimes; its *typing* context is
  `Γ♭ = kill(Γ, G)` (`Γ.killSet G`). This file states, over `(Γ, G)`, that every
  operation of the machine context is a weakening (`Ctx.Le`), a weakening except
  on fresh lifetimes (`Ctx.LeExcept`) or an ending (`EndCtx`) of the typing
  context, so that every existing transport phrased over such a context-step
  witness applies to `Γ♭` judgements unchanged:

  * L6.1 `Ctx.Le.killSet`: a weakening of the machine context at a fixed ghost
    set (ending, `Reorg-AddConstraint`, freezing, the return `Γ' ≤ Γ₁`);
  * L6.2 `Ctx.Le.killSet_subset`: adding ghosts;
  * L6.3 `Ctx.Le.killSet_erase_dead` / `Ctx.Le.killSet_sdiff_dead`: dropping
    ended ghosts (`Reorg-EndLifetimes` removes the ended lifetimes from the
    ghosts);
  * L6.5 `Ctx.LeExcept.killSet` (`Reorg-FreshLifetime`, opened binders: the
    extension `Γ ∪ {β⃗, C}`), with the transports `SharedSubtype.flat_leExcept`,
    `Subtype.flat_leExcept`, `Forgettable.flat_leExcept`;
  * L6.6 `EndCtx.flat`: `Reorg-EndLifetimes A`, views ended in the machine
    context, pinned types in `Γ♭` (`Subtype.flat_end`).

  The pre-call ghost (L6.4, `LftCtx.freshBelow`) is in
  `LLBCA/Proofs/Ghost/GhostFresh.lean`. No definition is introduced: the ghost
  set is an explicit `Finset Lifetime` until `LLBCA.LftCtx` exists.
-/
module

public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.BC

open Classical

/-! ### Basic facts about `Γ♭ = kill(Γ, G)` -/

/-- The machine context is weaker than its typing context: every ordering of `Γ`
    holds in `Γ♭`, every lifetime dead in `Γ` is dead in `Γ♭`. -/
theorem Ctx.Le.flat (Γ : LftCtx) (G : Finset Lifetime) : Ctx.Le Γ (Γ.killSet G) :=
  Ctx.Le.killSet_self Γ G

/-- A lifetime live in the typing context is live in the machine context. -/
theorem LftLive.of_killSet {Γ : LftCtx} {G : Finset Lifetime} {x : Lifetime}
    (h : LftLive (Γ.killSet G) x) : LftLive Γ x :=
  (Finset.mem_filter.mp h).1

/-- A lifetime is live in `Γ♭` iff it is live in `Γ` and below no ghost. -/
theorem LftLive.killSet_iff {Γ : LftCtx} {G : Finset Lifetime} {x : Lifetime} :
    LftLive (Γ.killSet G) x ↔ LftLive Γ x ∧ ¬ ∃ g ∈ G, LftLe Γ (some x) (some g) :=
  Finset.mem_filter

/-- A lifetime of `Γ` below a ghost is dead in `Γ♭` (the ghosts and their
    down-sets). -/
theorem LftDead.killSet_of_le {Γ : LftCtx} {G : Finset Lifetime} {a : Option Lifetime}
    {g : Lifetime} (hg : g ∈ G) (h : LftLe Γ a (some g)) : LftDead (Γ.killSet G) a :=
  .leDead (LftDead.killSet_mem Γ hg) (h.killSet_mono G)

/-- A lifetime dead in `Γ♭` is dead in `Γ` or below a ghost in `Γ`. -/
theorem LftDead.killSet_inv {Γ : LftCtx} {G : Finset Lifetime} {a : Option Lifetime}
    (h : LftDead (Γ.killSet G) a) :
    LftDead Γ a ∨ ∃ g ∈ G, LftLe Γ a (some g) := by
  cases h with
  | empty => exact .inl .empty
  | @mem x hn =>
      by_cases hx : LftLive Γ x
      · by_contra hno
        exact hn (LftLive.killSet_iff.mpr ⟨hx, fun ⟨g, hg, hle⟩ => hno (.inr ⟨g, hg, hle⟩)⟩)
      · exact .inl (.mem hx)

/-! ### L6.1–L6.3: weakenings and the ghost set -/

/-- L6.1 **Killing the same set preserves a weakening.** Every `Ctx.Le` step of the
    machine context (ending, `Reorg-AddConstraint`, freezing, the return
    `Γ' ≤ Γ₁` of `Eval-Call-Body-Return`) at a fixed ghost set is a `Ctx.Le` step
    of the typing context. -/
theorem Ctx.Le.killSet {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') (G : Finset Lifetime) :
    Ctx.Le (Γ.killSet G) (Γ'.killSet G) := by
  refine ⟨fun c hc => (Ctx.Le.killSet_self Γ' G).lftLe
      (h.1 c (Finset.mem_filter.mp hc).1), ?_⟩
  intro x hlive
  by_cases hx : ∃ g ∈ G, LftLe Γ (some x) (some g)
  · obtain ⟨g, hg, hle⟩ := hx
    exact .leDead (LftDead.killSet_mem Γ' hg) ((h.lftLe hle).killSet_mono G)
  · have hdead : ¬ LftLive Γ x := fun hlv =>
      hlive (Finset.mem_filter.mpr ⟨hlv, hx⟩)
    exact (h.2 x hdead).killSet_mono G

/-- L6.2 **More ghosts, more killing** (entering a pointer call). -/
theorem Ctx.Le.killSet_subset (Γ : LftCtx) {G G' : Finset Lifetime} (hG : G ⊆ G') :
    Ctx.Le (Γ.killSet G) (Γ.killSet G') := by
  refine ⟨fun c hc => ?_, fun x hlive => ?_⟩
  · exact (LftLe.assum (α := c.shorter) (Finset.mem_filter.mp hc).1).killSet_mono G'
  · by_cases hx : ∃ g ∈ G', LftLe Γ (some x) (some g)
    · obtain ⟨g, hg, hle⟩ := hx
      exact .leDead (LftDead.killSet_mem Γ hg) (hle.killSet_mono G')
    · refine .mem fun hl => hlive (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, ?_⟩)
      rintro ⟨g, hg, hle⟩
      exact hx ⟨g, hG hg, hle⟩

/-- L6.3 (general form) **Ghosts which are dead can be dropped**: removing from
    the ghost set lifetimes dead in the machine context does not change the
    typing context (`Reorg-EndLifetimes A` removes `A` from the ghosts, and `A`
    is dead after it). With `Ctx.Le.killSet_subset`, both contexts are
    weakenings of each other. -/
theorem Ctx.Le.killSet_sdiff_dead {Γ : LftCtx} {G A : Finset Lifetime}
    (hA : ∀ a ∈ A, a ∉ Γ.live) :
    Ctx.Le (Γ.killSet G) (Γ.killSet (G \ A)) := by
  refine ⟨fun c hc => ?_, fun x hlive => ?_⟩
  · exact (LftLe.assum (α := c.shorter) (Finset.mem_filter.mp hc).1).killSet_mono _
  · by_cases hlx : LftLive Γ x
    · have hk : ∃ g ∈ G, LftLe Γ (some x) (some g) := by
        by_contra hn
        exact hlive (Finset.mem_filter.mpr ⟨hlx, hn⟩)
      obtain ⟨g, hg, hle⟩ := hk
      by_cases hgA : g ∈ A
      · exact absurd (hle.live hlx) (hA g hgA)
      · exact .leDead (LftDead.killSet_mem Γ (Finset.mem_sdiff.mpr ⟨hg, hgA⟩))
          (hle.killSet_mono _)
    · exact (LftDead.mem hlx).killSet_mono _

/-- L6.3 **An ended ghost can be removed from the ghost set** (return of a pointer
    call: `γ` is ended by the post-call reorganization, then dropped from the
    ghosts). -/
theorem Ctx.Le.killSet_erase_dead {Γ : LftCtx} {G : Finset Lifetime} {γ : Lifetime}
    (hγ : γ ∉ Γ.live) :
    Ctx.Le (Γ.killSet (insert γ G)) (Γ.killSet G) := by
  refine ⟨fun c hc => ?_, fun x hlive => ?_⟩
  · exact (LftLe.assum (α := c.shorter) (Finset.mem_filter.mp hc).1).killSet_mono G
  · by_cases hlx : LftLive Γ x
    · have hk : ∃ g ∈ insert γ G, LftLe Γ (some x) (some g) := by
        by_contra hn
        exact hlive (Finset.mem_filter.mpr ⟨hlx, hn⟩)
      obtain ⟨g, hg, hle⟩ := hk
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact absurd (hle.live hlx) hγ
      · exact .leDead (LftDead.killSet_mem Γ hg) (hle.killSet_mono G)
    · exact (LftDead.mem hlx).killSet_mono G

/-- Killing in the machine context then taking the typing context is the same, up to
    weakening, as killing in the typing context: `kill(Γ, A)♭ ≤ kill(Γ♭, A)`. -/
theorem Ctx.Le.killSet_comm (Γ : LftCtx) (A G : Finset Lifetime) :
    Ctx.Le ((Γ.killSet A).killSet G) ((Γ.killSet G).killSet A) := by
  refine ⟨fun c hc => ?_, fun x hlive => ?_⟩
  · have hc' := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
    exact ((LftLe.assum (α := c.shorter) hc').killSet_mono G).killSet_mono A
  · by_cases hl : LftLive Γ x
    · by_cases hlA : LftLive (Γ.killSet A) x
      · have hk : ∃ g ∈ G, LftLe (Γ.killSet A) (some x) (some g) := by
          by_contra hn
          exact hlive (Finset.mem_filter.mpr ⟨hlA, hn⟩)
        obtain ⟨g, hg, hle⟩ := hk
        have hle' : LftLe Γ (some x) (some g) :=
          hle.killSet_live_inv (LftLiveNonempty.iff_exists.mpr ⟨x, rfl, hlA⟩)
        exact LftDead.killSet_mono A (.leDead (LftDead.killSet_mem Γ hg) (hle'.killSet_mono G))
      · have hx : ∃ a ∈ A, LftLe Γ (some x) (some a) := by
          by_contra hn
          exact hlA (Finset.mem_filter.mpr ⟨hl, hn⟩)
        obtain ⟨a, ha, hle⟩ := hx
        exact .leDead (LftDead.killSet_mem _ ha) ((hle.killSet_mono G).killSet_mono A)
    · exact ((LftDead.mem hl).killSet_mono G).killSet_mono A

/-! ### Freezing -/

/-- Freezing is a weakening (it keeps the live lifetimes and the constraints). -/
theorem Ctx.Le.freeze (Γ : LftCtx) : Ctx.Le Γ Γ.freeze :=
  ⟨fun _ hc => .assum hc, fun _ hx => .mem hx⟩

/-- …in both directions. -/
theorem Ctx.Le.of_freeze (Γ : LftCtx) : Ctx.Le Γ.freeze Γ :=
  ⟨fun _ hc => .assum hc, fun _ hx => .mem hx⟩

/-- The typing context of a frozen context (`Γ₁ = freeze(Γ₀)`) is, up to weakening
    in both directions, the typing context of `Γ₀`. -/
theorem Ctx.Le.killSet_freeze (Γ : LftCtx) (G : Finset Lifetime) :
    Ctx.Le (Γ.killSet G) (Γ.freeze.killSet G) ∧ Ctx.Le (Γ.freeze.killSet G) (Γ.killSet G) :=
  ⟨(Ctx.Le.freeze Γ).killSet G, (Ctx.Le.of_freeze Γ).killSet G⟩

/-! ### L6.5: fresh extensions -/

/-- L6.5 **Fresh extensions** (`Reorg-FreshLifetime`, the opening of a binder): a
    weakening except on `Z` of the machine context is one of the typing context, at
    a fixed ghost set. With `subtypeBlock_leExcept` ((W),
    `BC/Proofs/WeakenExcept.lean`) this transports every `Γ♭` judgement whose types
    avoid `Z` (`Subtype.flat_leExcept` and its companions). -/
theorem Ctx.LeExcept.killSet {Z G : Finset Lifetime} {Γ Γ' : LftCtx}
    (h : Ctx.LeExcept Z Γ Γ') :
    Ctx.LeExcept Z (Γ.killSet G) (Γ'.killSet G) := by
  refine ⟨fun c hc => (h.1 c (Finset.mem_filter.mp hc).1).killSet_mono G, ?_⟩
  intro x hxZ hlive
  by_cases hx : ∃ g ∈ G, LftLe Γ (some x) (some g)
  · obtain ⟨g, hg, hle⟩ := hx
    have hle' : LftLe Γ' (some x) (some g) :=
      h.lftLe hle (fun z hz he => hxZ (Option.some.inj he ▸ hz))
    exact .leDead (LftDead.killSet_mem Γ' hg) (hle'.killSet_mono G)
  · have hdead : ¬ LftLive Γ x := fun hlv => hlive (Finset.mem_filter.mpr ⟨hlv, hx⟩)
    exact (h.2 x hxZ hdead).killSet_mono G

/-- L6.5 for the extension `Γ ∪ {β⃗, C}` (opened binders, `Reorg-FreshLifetime` is
    `C = []`): the typing context of `Γ` is weaker, except on `β⃗`, than that of the
    extension. -/
theorem Ctx.LeExcept.killSet_extend (Γ : LftCtx) (G : Finset Lifetime) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    Ctx.LeExcept βs.toFinset (Γ.killSet G) ((Γ.extend βs C).killSet G) :=
  (Ctx.LeExcept.extend_self Γ C).killSet

/-- The fresh lifetimes of an extension are not live in the typing context. -/
theorem LftCtx.killSet_fresh {Γ : LftCtx} {G : Finset Lifetime} {Z : Finset Lifetime}
    (hZ : ∀ z ∈ Z, z ∉ Γ.live) : ∀ z ∈ Z, z ∉ (Γ.killSet G).live :=
  fun z hz hl => hZ z hz (LftLive.of_killSet hl)

/-- `Γ♭`-shared subtyping between types avoiding `Z` survives an extension of the
    machine context except on `Z` (`Reorg-FreshLifetime`, opened binders), at a
    fixed ghost set. -/
theorem SharedSubtype.flat_leExcept {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset Lifetime} {τ₀ τ₁ : Value} (hle : Ctx.LeExcept Z Γ Γ')
    (hZ : ∀ z ∈ Z, z ∉ Γ.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes)
    (h : SharedSubtype D Δ (Γ.killSet G) τ₀ τ₁) :
    SharedSubtype D Δ (Γ'.killSet G) τ₀ τ₁ :=
  (subtypeBlock_leExcept (D := D) (Δ := Δ)).1 h _ _ hle.killSet
    (LftCtx.killSet_fresh hZ) hz₀ hz₁

/-- `Γ♭`-subtyping between types avoiding `Z` survives an extension of the machine
    context except on `Z`, at a fixed ghost set. -/
theorem Subtype.flat_leExcept {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset Lifetime} {Α : LftSet} {τ₀ τ₁ : Value} (hle : Ctx.LeExcept Z Γ Γ')
    (hZ : ∀ z ∈ Z, z ∉ Γ.live) (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) (hzΑ : ∀ z ∈ Z, z ∉ Α.lifetimes)
    (h : Subtype D Δ (Γ.killSet G) Α τ₀ τ₁) :
    Subtype D Δ (Γ'.killSet G) Α τ₀ τ₁ :=
  (subtypeBlock_leExcept (D := D) (Δ := Δ)).2.1 h _ _ hle.killSet
    (LftCtx.killSet_fresh hZ) hz₀ hz₁ hzΑ

/-- `Γ♭`-forgettability of a type avoiding `Z` survives an extension of the machine
    context except on `Z`, at a fixed ghost set. -/
theorem Forgettable.flat_leExcept {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G Z : Finset Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hle : Ctx.LeExcept Z Γ Γ') (hZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hz : ∀ z ∈ Z, z ∉ τ.allLifetimes) (hzΑ : ∀ z ∈ Z, z ∉ Α.lifetimes)
    (h : Forgettable D Δ (Γ.killSet G) Α inside τ) :
    Forgettable D Δ (Γ'.killSet G) Α inside τ :=
  (subtypeBlock_leExcept (D := D) (Δ := Δ)).2.2 h _ _ hle.killSet
    (LftCtx.killSet_fresh hZ) hz hzΑ

/-- `Reorg-FreshLifetime ρ` in the typing context (shared subtyping). -/
theorem SharedSubtype.flat_addLive {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset Lifetime} {τ₀ τ : Value} {ρ : Lifetime} (hρ : ρ ∉ Γ.live)
    (hρ₀ : ρ ∉ τ₀.allLifetimes) (hρ₁ : ρ ∉ τ.allLifetimes)
    (h : SharedSubtype D Δ (Γ.killSet G) τ₀ τ) :
    SharedSubtype D Δ ((Γ.addLives [ρ]).killSet G) τ₀ τ := by
  have hle : Ctx.LeExcept ({ρ} : Finset Lifetime) Γ (Γ.addLives [ρ]) := by
    simpa [LftCtx.addLives] using Ctx.LeExcept.extend_self (βs := [ρ]) Γ []
  refine SharedSubtype.flat_leExcept hle ?_ ?_ ?_ h
  · intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact hρ
  · intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact hρ₀
  · intro z hz; simp only [Finset.mem_singleton] at hz; subst hz; exact hρ₁

/-! ### Weakening wrappers -/

/-- A `Γ♭` shared subtyping survives every weakening of the machine context at a
    fixed ghost set (the *SB* pin `τ₀ ⊑ τ` of a shared borrow under ending,
    `Reorg-AddConstraint`, freezing). -/
theorem SharedSubtype.flat_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G : Finset Lifetime} {τ₀ τ : Value} (hle : Ctx.Le Γ Γ')
    (h : SharedSubtype D Δ (Γ.killSet G) τ₀ τ) :
    SharedSubtype D Δ (Γ'.killSet G) τ₀ τ :=
  SharedSubtype.mono (hle.killSet G) h

/-- A `Γ♭` subtyping survives every weakening of the machine context at a fixed
    ghost set. -/
theorem Subtype.flat_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G : Finset Lifetime} {Α : LftSet} {τ₀ τ : Value} (hle : Ctx.Le Γ Γ')
    (h : Subtype D Δ (Γ.killSet G) Α τ₀ τ) :
    Subtype D Δ (Γ'.killSet G) Α τ₀ τ :=
  Subtype.mono (hle.killSet G) h

/-- A `Γ♭` forgettability survives every weakening of the machine context at a
    fixed ghost set. -/
theorem Forgettable.flat_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G : Finset Lifetime} {Α : LftSet} {inside : Bool} {τ : Value} (hle : Ctx.Le Γ Γ')
    (h : Forgettable D Δ (Γ.killSet G) Α inside τ) :
    Forgettable D Δ (Γ'.killSet G) Α inside τ :=
  Forgettable.mono (hle.killSet G) h

/-! ### L6.6: ending lifetimes of the machine context -/

/-- L6.6 **Ending a lifetime of the machine context** (`Reorg-EndLifetimes A`): the
    views are ended in the machine context `Ξ = kill(Γ, A)`, the pinned types are
    checked in `Γ♭` before and `Ξ♭` after. This is an `EndCtx` triple, so the
    existing generic transports (`Subtype.endLifetimesCtx`,
    `SharedSubtype.endLifetimes*`, `endForget`) apply unchanged to the `Γ♭`
    judgements. -/
theorem EndCtx.flat (Γ : LftCtx) (A G : Finset Lifetime) :
    EndCtx (Γ.killSet G) ((Γ.killSet A).killSet G) (Γ.killSet A) := by
  have hle : Ctx.Le (Γ.killSet G) ((Γ.killSet A).killSet G) :=
    (Ctx.Le.killSet_self Γ A).killSet G
  have hflat : ∀ {α : Option Lifetime}, LftDead (Γ.killSet G) α →
      LftDead ((Γ.killSet A).killSet G) α := fun h => hle.lftDead h
  refine ⟨fun {α β} h => ?_, fun {α} h => ?_⟩
  · unfold LftCtx.endLft
    by_cases hα : LftDead (Γ.killSet A) α
    · rw [if_pos hα]; exact .deadLe .empty
    rw [if_neg hα]
    by_cases hβ : LftDead (Γ.killSet A) β
    · rw [if_pos hβ]
      refine .deadLe ?_
      by_cases hαf : LftDead (Γ.killSet G) α
      · exact hflat hαf
      · exfalso
        have hαl : LftLiveNonempty (Γ.killSet G) α := by
          rcases α with _ | x
          · exact absurd .empty hαf
          · exact LftLiveNonempty.iff_exists.mpr ⟨x, rfl, by
              by_contra hn; exact hαf (.mem hn)⟩
        have hΓ : LftLe Γ α β := h.killSet_live_inv hαl
        exact hα (hβ.leDead (hΓ.killSet_mono A))
    · rw [if_neg hβ]; exact hle.lftLe h
  · unfold LftCtx.endLft
    by_cases hα : LftDead (Γ.killSet A) α
    · rw [if_pos hα]; exact .empty
    · rw [if_neg hα]; exact hflat h

/-- Ending the lifetimes that are dead in the machine context `Γ` is an `EndCtx` triple
    of the typing context `Γ♭` (in which they are dead too). -/
theorem EndCtx.flat_self (Γ : LftCtx) (G : Finset Lifetime) :
    EndCtx (Γ.killSet G) (Γ.killSet G) Γ := by
  refine ⟨fun {α β} h => ?_, fun {α} h => ?_⟩
  · unfold LftCtx.endLft
    by_cases hα : LftDead Γ α
    · rw [if_pos hα]; exact .deadLe .empty
    rw [if_neg hα]
    by_cases hβ : LftDead Γ β
    · rw [if_pos hβ]
      refine .deadLe ?_
      by_contra hαf
      have hαl : LftLiveNonempty (Γ.killSet G) α := by
        rcases α with _ | x
        · exact absurd .empty hαf
        · exact LftLiveNonempty.iff_exists.mpr ⟨x, rfl, by
            by_contra hn; exact hαf (.mem hn)⟩
      exact hα (hβ.leDead (h.killSet_live_inv hαl))
    · rw [if_neg hβ]; exact h
  · unfold LftCtx.endLft
    by_cases hα : LftDead Γ α
    · rw [if_pos hα]; exact .empty
    · rw [if_neg hα]; exact h

/-- A pin `τ₀ ≤ τ₁` checked in `Γ♭` survives `Reorg-EndLifetimes A`, the views being
    ended in the machine context `kill(Γ, A)` (L6.6 with `Subtype.endLifetimesCtx`). -/
theorem Subtype.flat_end {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {A G : Finset Lifetime} {τ₀ τ₁ τ'₀ τ'₁ : Value}
    (h : Subtype D Δ (Γ.killSet G) ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet A) τ'₀) (h₁ : τ₁.EndLifetimes D (Γ.killSet A) τ'₁)
    (hl₁ : τ₁.ClosedIn []) :
    Subtype D Δ ((Γ.killSet A).killSet G) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.flat Γ A G) hw h₀ h₁ hl₁

end BorrowCheck.BC

end
