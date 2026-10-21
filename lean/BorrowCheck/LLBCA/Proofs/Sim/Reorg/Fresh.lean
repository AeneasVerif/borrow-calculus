module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetPm
public import BorrowCheck.LLBCA.Proofs.Typing.SupportedNormalization
public import BorrowCheck.LLBCA.Proofs.PinAddLive

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.LLBCA.Proofs.ExpandTyping
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedFreshLft
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedEnd
public import BorrowCheck.BC.Proofs.OffLayoutEq

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- Head inversion of the validity of a BC type, lifetimes in normal form. -/
local macro "avl_simp" " at " h:ident : tactic =>
  `(tactic| simp only [BC.Value.AllValidLifetimes_mutBorrow, BC.Value.AllValidLifetimes_shrBorrow,
    BC.Value.AllValidLifetimes_mutLoan, BC.Value.AllValidLifetimes_shrLoan,
    BC.Value.AllValidLifetimes_resBorrow, BC.Value.AllValidLifetimes_resLoan,
    BC.Value.AllValidLifetimes_box, BC.Value.AllValidLifetimes_tuple,
    BC.Value.AllValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftLiveOptV_ofOpt, BC.LftLiveOptV_free] at $h:ident)

private theorem BC.LftLe.addLive_aux {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    (β ≠ some α → BC.LftLe (Γ.addLive α) β γ) ∧
    (γ = some α → β ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) β δ) := by
  induction h with
  | refl heq =>
      exact ⟨fun _ => .refl heq, fun hb ha => (ha (heq.trans hb)).elim⟩
  | assum hmem =>
      refine ⟨fun _ => .assum hmem, ?_⟩
      intro hb _
      injection hb with hb
      exact ((hfresh.2.2 _ hmem).2 hb).elim
  | @trans a b c h₀ h₁ ih₀ ih₁ =>
      exact ⟨fun ha => by
          by_cases hb : b = some α
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₀.2 hb ha
            exact .trans hle (.deadLe hdead)
          · exact .trans (ih₀.1 ha) (ih₁.1 hb),
        fun hc ha => by
          by_cases hb : b = some α
          · exact ih₀.2 hb ha
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₁.2 hc hb
            exact ⟨δ, hδ, hdead, .trans (ih₀.1 ha) hle⟩⟩
  | @deadLe a b hd =>
      have hdead : a ≠ some α → BC.LftDead (Γ.addLive α) a := by
        intro ha
        cases hd with
        | mem hnot =>
            apply BorrowCheck.BC.LftDead.mem
            intro hlive
            rcases Finset.mem_insert.mp hlive with heq | hlive
            · exact ha (by rw [heq])
            · exact hnot hlive
        | empty => exact .empty
      exact ⟨fun ha => .deadLe (hdead ha),
        fun _ ha => ⟨_, ha, hdead ha, .refl rfl⟩⟩

private theorem BC.LftLe.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (hβ : β ≠ some α) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) β γ :=
  (BC.LftLe.addLive_aux hfresh h).1 hβ

private theorem BC.LftLe.addLive_to_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime} (hfresh : Γ.fresh α)
    (hβ : β ≠ some α) (h : BC.LftLe Γ β (some α)) :
    ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
      BC.LftLe (Γ.addLive α) β δ :=
  (BC.LftLe.addLive_aux hfresh h).2 rfl hβ

private theorem BC.LftDead.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) (hβ : β ≠ some α)
    (h : BC.LftDead Γ β) :
    BC.LftDead (Γ.addLive α) β := by
  exact .leDead .empty (BC.LftLe.addLive_of_ne hfresh hβ (.deadLe h))

/-- Adding a *live* lifetime is a weakening in the **reverse** direction: it
    only ever makes fewer lifetimes dead, and leaves the constraints alone. This
    is what transports the strict mode's "no dead shared loan" condition, which
    is anti-monotone in the context. -/
private theorem BC.Ctx.Le.addLive_rev {Γ : BC.LftCtx} (α : Lifetime) :
    BC.Ctx.Le (Γ.addLive α) Γ :=
  BC.Ctx.Le.of_subset Finset.Subset.rfl
    (fun _ hlive => BC.LftDead.mem (fun hc => hlive (Finset.mem_insert_of_mem hc)))

private theorem BC.LftCtx.fresh_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) :
    (Γ.kill β).fresh α := by
  rcases β with _ | β
  · exact hfresh
  · refine ⟨?_, ?_, ?_⟩
    · exact fun h => hfresh.1 (Finset.mem_filter.mp h).1
    · exact fun h => hfresh.2.1 (Finset.mem_filter.mp h).1
    · intro c hc
      exact hfresh.2.2 c (Finset.mem_filter.mp hc).1

private theorem BC.LftCtx.addLive_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) (hne : β ≠ some α) :
    (Γ.addLive α).kill β = (Γ.kill β).addLive α := by
  rcases β with _ | β
  · rfl
  · have horder : ∀ x, x ≠ α →
        (BC.LftLe (Γ.addLive α) (some x) (some β) ↔
          BC.LftLe Γ (some x) (some β)) := by
      intro x hxa
      exact ⟨fun h => (BC.Ctx.Le.addLive_rev α).lftLe h,
        BC.LftLe.addLive_of_ne hfresh (fun h => hxa (by simpa using h))⟩
    have hnot : ¬ BC.LftLe (Γ.addLive α) (some α) (some β) := by
      intro hle
      have heq := BC.LftLe.eq_of_no_outgoing
        (Γ := Γ.addLive α) (Finset.mem_insert_self α Γ.live)
        (fun c hc => (hfresh.2.2 c hc).1) hle rfl
      exact hne heq
    apply BorrowCheck.BC.LftCtx.ext
    · ext x
      change BC.LftLive ((Γ.addLive α).kill (some β)) x ↔
        x ∈ insert α (Γ.kill (some β)).live
      rw [BorrowCheck.BC.LftLive.kill_some_iff]
      change (x ∈ insert α Γ.live ∧
        ¬ BC.LftLe (Γ.addLive α) (some x) (some β)) ↔
        x ∈ insert α (Γ.kill (some β)).live
      by_cases hxa : x = α
      · subst x
        simp only [Finset.mem_insert, true_or, true_and, hnot, iff_true]
        trivial
      · simp only [Finset.mem_insert, hxa, false_or]
        change (BC.LftLive Γ x ∧
          ¬ BC.LftLe (Γ.addLive α) (some x) (some β)) ↔
          BC.LftLive (Γ.kill (some β)) x
        rw [BorrowCheck.BC.LftLive.kill_some_iff, horder x hxa]
    · ext x
      change x ∈ ((Γ.addLive α).kill (some β)).frozen ↔
        x ∈ (Γ.kill (some β)).frozen
      rw [BorrowCheck.BC.LftCtx.mem_frozen_kill_some,
        BorrowCheck.BC.LftCtx.mem_frozen_kill_some]
      change (x ∈ Γ.frozen ∧
        ¬ BC.LftLe (Γ.addLive α) (some x) (some β)) ↔
        (x ∈ Γ.frozen ∧ ¬ BC.LftLe Γ (some x) (some β))
      by_cases hx : x ∈ Γ.frozen
      · rw [horder x (fun heq => hfresh.2.1 (heq ▸ hx))]
      · simp [hx]
    · ext c
      change c ∈ ((Γ.addLive α).kill (some β)).constraints ↔
        c ∈ (Γ.kill (some β)).constraints
      rw [BorrowCheck.BC.LftCtx.kill_constraints_filtered,
        BorrowCheck.BC.LftCtx.kill_constraints_filtered]
      simp only [Finset.mem_filter]
      change
        (c ∈ Γ.constraints ∧ ¬ (
          BC.LftLe (Γ.addLive α) (some c.shorter) (some β) ∨
            BC.LftLe (Γ.addLive α) (some c.longer) (some β))) ↔
        (c ∈ Γ.constraints ∧ ¬ (
          BC.LftLe Γ (some c.shorter) (some β) ∨
            BC.LftLe Γ (some c.longer) (some β)))
      by_cases hc : c ∈ Γ.constraints
      · simp only [hc, true_and,
          horder c.shorter (hfresh.2.2 c hc).1,
          horder c.longer (hfresh.2.2 c hc).2]
      · simp only [hc, false_and]

private theorem BC.mem_foldl_lifetimes_of_acc
    {α : Lifetime} {acc : Finset Lifetime}
    {τs : List BC.Value} (h : α ∈ acc) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => exact h
  | cons τ τs ih =>
      exact ih (Finset.mem_union.mpr (Or.inl h))

private theorem BC.mem_foldl_lifetimes_of_get
    {α : Lifetime} {acc : Finset Lifetime}
    {τs : List BC.Value} (i : Nat) (hi : i < τs.length)
    (h : α ∈ τs[i].lifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero =>
          exact BC.mem_foldl_lifetimes_of_acc
            (τs := τs) (acc := acc ∪ τ.lifetimes)
            (Finset.mem_union.mpr (Or.inr h))
      | succ i => exact ih i (by simpa using hi) h

private theorem BC.Value.not_mem_lifetimes_get
    {α : Lifetime} {τs : List BC.Value}
    (h : α ∉ (BC.Value.tuple τs).lifetimes)
    (i : Nat) (hi : i < τs.length) :
    α ∉ τs[i].lifetimes := by
  intro hmem
  apply h
  simpa only [BC.Value.lifetimes] using
    (BC.mem_foldl_lifetimes_of_get (acc := ∅) i hi hmem)

private theorem BC.not_mem_foldl_lifetimes
    {α : Lifetime} {acc : Finset Lifetime}
    {τs : List BC.Value}
    (hacc : α ∉ acc)
    (hall : ∀ τ ∈ τs, α ∉ τ.lifetimes) :
    α ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => exact hacc
  | cons τ τs ih =>
      apply ih
      · simpa only [Finset.mem_union, not_or] using
          And.intro hacc (hall τ (by simp))
      · intro τ' hτ'
        exact hall τ' (by simp [hτ'])

private theorem BC.Value.not_mem_tuple_lifetimes_of_get
    {α : Lifetime} {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length),
      α ∉ τs[i].lifetimes) :
    α ∉ (BC.Value.tuple τs).lifetimes := by
  simp only [BC.Value.lifetimes]
  apply BC.not_mem_foldl_lifetimes
  · simp
  · intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact h i hi


/-- Entailment of an ADT's declared lifetime constraints survives adding a fresh
    live lifetime that the arguments do not mention. -/
private theorem BC.Value.not_mem_adt_lifetimes_get
    {α : Lifetime} {T : String} {αs : List (Option BC.LftVar)}    {τs : List BC.Value}
    (h : α ∉ (BC.Value.adt T αs τs).lifetimes) :
    (∀ β ∈ αs, β ≠ some (.free α)) ∧
      ∀ i (hi : i < τs.length), α ∉ τs[i].lifetimes := by
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h
  refine ⟨fun β hβ hβα => ?_, fun i hi hmem => ?_⟩
  · subst hβα
    exact h.1 (by
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨some (.free α), hβ, by simp [BC.LftVar.toFree?]⟩)
  · exact h.2 (BC.mem_foldl_lifetimes_of_get (acc := ∅) i hi hmem)

/-- If a lifetime occurs in none of the arguments of a folded ADT, it occurs in
    none of the instantiated declared field types either: `Value.substDecl`
    introduces no lifetime of its own (`BC.Value.mem_substDecl_lifetimes`). -/
private theorem BC.Value.not_mem_fieldTypes_lifetimes
    {α : Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs τf : List BC.Value}
    (hfields : T_d.fieldTypes n αs τs = τf)
    (h : α ∉ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes) :
    ∀ k (hk : k < τf.length), α ∉ τf[k].lifetimes := by
  obtain ⟨hα, hτ⟩ := BC.Value.not_mem_adt_lifetimes_get h
  intro k hk hmem
  subst hfields
  simp only [BC.TypeDecl.fieldTypes] at hmem
  simp only [List.getElem_map] at hmem
  rcases BC.Value.mem_substDecl_lifetimes _ hmem with hlft | ⟨v, hv, hvmem⟩
  · exact hα _ hlft rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hτ i hi hvmem

private theorem BC.Value.not_mem_flatMap_lifetimes
    {α : Lifetime} {αs : List (Option BC.LftVar)}
    (h : ∀ β ∈ αs, β ≠ some (.free α)) :
    α ∉ (αs.flatMap (fun β => (BC.LftVar.toFree? β).toList)).toFinset := by
  simp only [List.mem_toFinset, List.mem_flatMap, not_exists]
  rintro β ⟨hβ, hmem⟩
  rcases β with _ | (β | b)
  · simp [BC.LftVar.toFree?] at hmem
  · simp only [BC.LftVar.toFree?, Option.toList, List.mem_singleton] at hmem
    exact h _ hβ (by rw [hmem])
  · simp [BC.LftVar.toFree?] at hmem

private theorem BC.Value.not_mem_adt_lifetimes_of_get
    {α : Lifetime} {T : String} {αs : List (Option BC.LftVar)}
    {τs : List BC.Value}
    (hα : ∀ β ∈ αs, β ≠ some (.free α))
    (h : ∀ i (hi : i < τs.length), α ∉ τs[i].lifetimes) :
    α ∉ (BC.Value.adt T αs τs).lifetimes := by
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
  refine ⟨BC.Value.not_mem_flatMap_lifetimes hα, ?_⟩
  apply BC.not_mem_foldl_lifetimes
  · simp
  · intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact h i hi

private theorem BC.Value.not_mem_cons_lifetimes_of_get
    {α : Lifetime} {T : String} {n : Nat}
    {τs υs : List BC.Value}
    (hυ : ∀ k (hk : k < υs.length), α ∉ υs[k].lifetimes) :
    α ∉ (BC.Value.cons T n τs υs).lifetimes := by
  simpa only [BC.Value.lifetimes] using BC.Value.not_mem_tuple_lifetimes_of_get hυ


private theorem BC.Values.AllValidLifetimes.of_get {Γ : BC.LftCtx}
    {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length),
      BC.Value.AllValidLifetimes Γ τs[i]) :
    BC.Values.AllValidLifetimes Γ τs := by
  refine BC.Values.allValid_iff.mpr fun τ hτ => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h i hi

private theorem BC.Value.AllValidLifetimes.not_mem_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (hall : BC.Value.AllValidLifetimes Γ τ) :
    α ∉ τ.lifetimes :=
  fun hm => hfresh.1 (BC.Value.lifetimes_allLive hall α hm)

/-! ### Reviving a fresh lifetime -/

/-- Adding a fresh live lifetime commutes, up to weakening, with ending a set of
    lifetimes not containing it. -/
private theorem BC.Ctx.Le.killSet_addLive {Γ : BC.LftCtx} {α : Lifetime}
    {G : Finset Lifetime} (hfresh : Γ.fresh α) :
    BC.Ctx.Le ((Γ.killSet G).addLive α) ((Γ.addLive α).killSet G) := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · have hc' := Finset.mem_filter.mp hc
    apply BC.LftLe.assum
    refine Finset.mem_filter.mpr ⟨hc'.1, ?_⟩
    rintro ⟨γ, hγ, hle | hle⟩
    · exact hc'.2 ⟨γ, hγ, Or.inl ((BC.Ctx.Le.addLive_rev α).lftLe hle)⟩
    · exact hc'.2 ⟨γ, hγ, Or.inr ((BC.Ctx.Le.addLive_rev α).lftLe hle)⟩
  · apply BC.LftDead.mem
    intro hlive
    apply hx
    obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hlive
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hmem, ?_⟩)
      rintro ⟨γ, hγ, hle⟩
      have hne : (some x : Option Lifetime) ≠ some α := by
        intro h
        injection h with h
        exact hfresh.1 (h ▸ hmem)
      exact hnot ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle⟩

/-- Adding a fresh live lifetime to an LLBCα context weakens its typing context. -/
private theorem LftCtx.killGhosts_addLive_le {Γ : LLBCA.LftCtx} {α : Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) :
    BC.Ctx.Le (Γ.killGhosts.addLive α) (Γ.addLive α).killGhosts :=
  BC.Ctx.Le.killSet_addLive hfresh

/-- The deadness of the lifetimes of `S ∪ Γ.live` other than `α` is unchanged
    by reviving `α`. -/
private theorem BC.LftCtx.addLive_dead {Γ : BC.LftCtx} {α : Lifetime} {S : Finset Lifetime}
    (hS : α ∉ S) : ∀ x ∈ Γ.live ∪ S, x ∉ Γ.live → x ∉ (Γ.addLive α).live := by
  intro x hx hn
  simp only [BC.LftCtx.addLive, Finset.mem_insert, not_or]
  refine ⟨fun he => ?_, hn⟩
  subst he
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hn hx
  · exact hS hx

/-- A fresh lifetime is not a lifetime of the context. -/
private theorem BC.LftCtx.fresh_not_mem_lifetimes {Γ : BC.LftCtx} {α : Lifetime}
    (hfresh : Γ.fresh α) : α ∉ Γ.lifetimes :=
  fun h => hfresh.1 ((BC.LftCtx.mem_lifetimes_iff_live Γ).mp h)

/-- A fresh lifetime is not a ghost. -/
private theorem LftCtx.fresh_not_mem_ghosts {Γ : LLBCA.LftCtx} {α : Lifetime}
    (hfresh : Γ.toLftCtx.fresh α) : α ∉ Γ.ghosts :=
  fun h => hfresh.1 (Γ.ghostsLive h)

/-- Reviving a fresh lifetime does not change the ghosts left by a kill. -/
private theorem LftCtx.ghosts_kill_addLive {Γ : LLBCA.LftCtx} {α : Lifetime}
    {β : Option Lifetime} (hfresh : Γ.toLftCtx.fresh α) (hne : β ≠ some α) :
    ((Γ.addLive α).kill β).ghosts = (Γ.kill β).ghosts := by
  show Γ.ghosts ∩ ((Γ.toLftCtx.addLive α).kill β).live = Γ.ghosts ∩ (Γ.toLftCtx.kill β).live
  rw [BC.LftCtx.addLive_kill hfresh hne]
  ext x
  simp only [Finset.mem_inter, BC.LftCtx.addLive, Finset.mem_insert]
  constructor
  · rintro ⟨hg, rfl | hl⟩
    · exact absurd hg (LftCtx.fresh_not_mem_ghosts hfresh)
    · exact ⟨hg, hl⟩
  · rintro ⟨hg, hl⟩
    exact ⟨hg, Or.inr hl⟩

/-- An enclosing set avoiding `α` does not mention it. -/
private theorem BC.LftSet.not_mem_lifetimes_of_ne {Α : BC.LftSet} {α : Lifetime}
    (hΑ : ∀ β ∈ Α, β ≠ some α) : α ∉ Α.lifetimes := by
  intro h
  obtain ⟨β, hβ, hm⟩ := Finset.mem_biUnion.mp h
  exact hΑ β hβ (by simpa only [List.mem_toFinset, Option.mem_toList] using hm)

/-- The empty index trivially mentions no `α`. -/
private theorem BC.LftSet.empty_ne {α : Lifetime} :
    ∀ β ∈ (∅ : BC.LftSet), β ≠ some α := by
  intro β hβ
  exact absurd hβ (Finset.notMem_empty β)

/-- Revive a fresh name in BC's shared subtyping (the function-pointer pins, read in
    `Γ^ghost`). The derivation is instantiated through the
    declaration binding each lifetime of the context and of the endpoints to
    itself (`SharedSubtype.keep`): this sends `α` — and every other lifetime the
    derivation may use internally — to `∅`, renaming only the layout
    annotations of the endpoints. -/
private theorem BC.SharedSubtype.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (hlc₀ : τ₀.Closed) (hlc₁ : τ₁.Closed)
    (h : BC.SharedSubtype D Δ.toBC Γ τ₀ τ₁) :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α) τ₀ τ₁ := by
  have hS : α ∉ τ₀.lifetimes ∪ τ₁.lifetimes := by
    simp only [Finset.mem_union, not_or]
    exact ⟨h₀, h₁⟩
  exact BorrowCheck.BC.SharedSubtype.keep (Γ := Γ) (Γ' := Γ.addLive α)
    (F := Γ.live ∪ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD Finset.subset_union_left (fun c hc => hc)
    (BC.LftCtx.addLive_dead hS) (fun x hx => by grind) (fun x hx => by grind)
    hw₀ hlc₀ hlc₁ h

/-- `BC.SharedSubtype.addLive` in the typing context of an LLBCα context. -/
private theorem BC.SharedSubtype.addLiveGhost {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value} (hfresh : Γ.toLftCtx.fresh α)
    (hD : D.WellFormed) (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (hlc₀ : τ₀.Closed) (hlc₁ : τ₁.Closed)
    (h : BC.SharedSubtype D Δ.toBC Γ.killGhosts τ₀ τ₁) :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α).killGhosts τ₀ τ₁ :=
  (BC.SharedSubtype.addLive hD hw₀ h₀ h₁ hlc₀ hlc₁ h).mono (LftCtx.killGhosts_addLive_le hfresh)

/-- Revive a fresh name in a mixed shared subtyping (`SharedSubtypeMixed.addLive_lft`), into
    any context whose underlying BC context is the revived one. -/
private theorem SharedSubtypeMixed.addLiveF {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hαG : α ∉ G)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes) (hlc₀ : τ₀.Closed)
    (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁) :
    SharedSubtypeMixed D Δ Γ' G .circ τ₀ τ₁ :=
  h.addLive_lft hD hΓ' (Finset.Subset.refl _) (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
    hαG h₀ h₁ hw₀ hlc₀

/-- Revive a fresh name in a mixed subtyping. -/
private theorem SubtypeMixed.addLiveF {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hαG : α ∉ G)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes) (hlc₀ : τ₀.Closed)
    (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁) :
    SubtypeMixed D Δ Γ' G .circ Α τ₀ τ₁ :=
  h.addLive_lft hD hΓ' (Finset.Subset.refl _) (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
    hαG h₀ h₁ (BC.LftSet.not_mem_lifetimes_of_ne hΑ) hw₀ hlc₀

/-- Revive a fresh name in a mixed forgettability. -/
private theorem ForgettableMixed.addLiveF {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {G : Finset Lifetime} {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hαG : α ∉ G)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw : τ.WellFormedL D Δ.toBC) (hτ : α ∉ τ.lifetimes) (hlc : τ.Closed)
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ) :
    ForgettableMixed D Δ Γ' G .circ Α inside τ :=
  h.addLive_lft hD hΓ' (Finset.Subset.refl _) (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
    hαG hτ (BC.LftSet.not_mem_lifetimes_of_ne hΑ) hw hlc

/-- `SharedSubtypeMixed.addLiveF` at `⊢_ghost`. -/
private theorem SharedSubtypeGhost.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes) (hlc₀ : τ₀.Closed)
    (h : SharedSubtypeGhost D Δ Γ τ₀ τ₁) :
    SharedSubtypeGhost D Δ (Γ.addLive α) τ₀ τ₁ :=
  SharedSubtypeMixed.addLiveF hD hfresh rfl (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh) hw₀ h₀ h₁
    hlc₀ h

/-- Renaming outside the layout annotations agrees with the full renaming outside the layout
    annotations. -/
private theorem offLayoutEq_mapOptNoLayout_mapOpt (g : Option Lifetime → Option Lifetime) :
    ∀ τ : BC.Value, BC.Value.OffLayoutEq (τ.mapOptLifetimesNoLayout g) (τ.mapOptLifetimes g) := by
  intro τ
  induction τ using BC.Value.induct with
  | lit l =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .lit l
  | var a =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .var a
  | symbolic s l =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .symbolic s l
  | tuple τs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .tuple (by simp only [List.length_map]) fun i hi _ => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem (by simpa only [List.length_map] using hi))
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .mutBorrow _ ihp ihc
  | shrBorrow α τ ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .shrBorrow _ ih
  | mutLoan α τ ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .mutLoan _ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .shrLoan _ ih
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .resLoan _ _ ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .resBorrow _ _ ihp ihf
  | box τ ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .box ih
  | adt T αs τs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .adt T _ (by simp only [List.length_map]) fun i hi _ => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem (by simpa only [List.length_map] using hi))
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .cons T n (by simp only [List.length_map])
        (fun i hi _ => by
          simp only [List.getElem_map, BC.Value.eraseFree_mapOptLifetimes])
        (by simp only [List.length_map]) fun i hi _ => by
          simp only [List.getElem_map]
          exact ihυ _ (List.getElem_mem (by simpa only [List.length_map] using hi))
  | bot τ ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .bot (BC.Value.eraseFree_mapOptLifetimes g τ).symm
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .fnPtr n _ (by simp only [List.length_map]) (fun i hi _ => by
        simp only [List.getElem_map]
        exact ihs _ (List.getElem_mem (by simpa only [List.length_map] using hi))) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.Value.mapOptLifetimes]
      exact .ifThenElse s ih₀ ih₁

/-- Erasing the function-pointer types commutes with a renaming outside the layout
    annotations. -/
private theorem fnErase_mapOptNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : BC.Value, fnErase (τ.mapOptLifetimesNoLayout g) = (fnErase τ).mapOptLifetimesNoLayout g
  | .lit _ | .var _ | .symbolic _ _ | .bot _ => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase]
  | .fnPtr _ _ _ _ => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, List.map_nil,
        BC.LftVarConstraint.mapFree]
  | .tuple τs => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_mapOptNoLayout g τ
  | .mutBorrow α τ_p τ_c => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ_p,
        fnErase_mapOptNoLayout g τ_c]
  | .shrBorrow α τ => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ]
  | .mutLoan α τ => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ]
  | .shrLoan α τ => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ]
  | .resBorrow α τ_p β τ_f => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ_p,
        fnErase_mapOptNoLayout g τ_f]
  | .resLoan α τ_p τ_c β τ_f => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ_p,
        fnErase_mapOptNoLayout g τ_c, fnErase_mapOptNoLayout g τ_f]
  | .box τ => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ]
  | .adt T αs τs => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_mapOptNoLayout g τ
  | .cons T n τs υs => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_mapOptNoLayout g τ
  | .ifThenElse s τ₀ τ₁ => by
      simp only [BC.Value.mapOptLifetimesNoLayout, fnErase, fnErase_mapOptNoLayout g τ₀,
        fnErase_mapOptNoLayout g τ₁]

/-- Erasing the function-pointer types does not add lifetimes. -/
private theorem fnErase_lifetimes_subset :
    ∀ τ : BC.Value, ∀ x ∈ (fnErase τ).lifetimes, x ∈ τ.lifetimes := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => intro x hx; simp only [fnErase, BC.Value.lifetimes] at hx; simp at hx
  | fnPtr => intro x hx; simp [fnErase, BC.Value.lifetimes, BC.LftVarConstraint.lifetimes] at hx
  | tuple τs ih =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, mem_foldl_union] at hx ⊢
      rcases hx with hx | ⟨y, hy, hx⟩
      · exact Or.inl hx
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact Or.inr ⟨z, hz, ih z hz x hx⟩
  | mutBorrow α p c ihp ihc =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (ih x hx)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, Finset.mem_union, mem_foldl_union] at hx ⊢
      rcases hx with hx | hx | ⟨y, hy, hx⟩
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact Or.inr (Or.inr ⟨z, hz, ih z hz x hx⟩)
  | cons T n τs υs ihτ ihυ =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, mem_foldl_union] at hx ⊢
      rcases hx with hx | ⟨y, hy, hx⟩
      · exact Or.inl hx
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact Or.inr ⟨z, hz, ihυ z hz x hx⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx
      simp only [fnErase, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (ih₀ x hx)
      · exact Or.inr (ih₁ x hx)

/-- `SharedSubtypeGhost.addLive` for the core comparison (RC-20). The witness `τ_m` may hold the
    fresh `α` inside its function-pointer types (it only agrees with `τ₀` outside them): its
    lifetimes are first renamed outside the layout annotations along the swap of `α` with a
    lifetime `α'` fresh for everything. The renamed witness agrees with `τ₀` outside the
    function-pointer types (the swap fixes the lifetimes of `τ₀`), and it is layout equivalent to
    the fully renamed witness, below the renamed `τ₁`, itself layout equivalent to `τ₁`. -/
private theorem SharedSubtypeCore.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : SharedSubtypeCore D Δ Γ τ₀ τ₁) :
    SharedSubtypeCore D Δ (Γ.addLive α) τ₀ τ₁ := by
  obtain ⟨τ_m, he, hc, hwm, hs⟩ := h
  obtain ⟨βs, hlen, -, hfr⟩ := BC.Lifetime.exists_fresh_list
    (Γ.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪ τ₁.allLifetimes ∪ τ_m.allLifetimes ∪ Γ.ghosts ∪
      {α}) 1
  obtain ⟨α', hβs⟩ : ∃ α', βs = [α'] := by
    match βs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst hβs
  have hα'all := hfr α' (List.mem_singleton_self _)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hα'all
  obtain ⟨⟨⟨⟨⟨hα'Γ, hα'₀⟩, hα'₁⟩, hα'm⟩, hα'G⟩, hα'α⟩ := hα'all
  have hαΓ : α ∉ Γ.toLftCtx.lifetimes := BC.LftCtx.fresh_not_mem_lifetimes hfresh
  have hαG : α ∉ Γ.ghosts := LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh
  let σ := Equiv.swap α α'
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hαΓ hα'Γ hx).symm
  have hσG : Γ.ghosts.image σ = Γ.ghosts := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [swap_fix hαG hα'G hy]
      exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, swap_fix hαG hα'G hx⟩
  have hcm : τ_m.Closed := BC.Value.WellFormed.closed τ_m hwm
  have hwmL : τ_m.WellFormedL D Δ.toBC := hwm.toL
  have hc₁ : τ₁.Closed := (hs.closed_iff hD).mp hcm
  have hw₁ : τ₁.WellFormedL D Δ.toBC := (hs.wellFormedL_iff hD hcm).mp hwmL
  -- the fully renamed witness is below `τ₁` in `Γ`, then in `Γ` revived at `α`
  have hsσ := hs.substLifetimes σ (Γ' := Γ) hσΓ
  rw [hσG] at hsσ
  have hw₁σ : (τ₁.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₁ _ hc₁).mpr hw₁
  have he₁ := layout_swap hD hw₁ hc₁ h₁ hα'₁
  have hl₁ := ((he₁.subtypeRecV hD Δ.toBC Γ.toLftCtx ∅ hc₁ (by lcv_close) hw₁ hw₁σ).2).toSharedRec
    hD hw₁σ
  have hmσ : SharedSubtypeGhost D Δ Γ (τ_m.substLifetimes σ) τ₁ :=
    .transRule hsσ (SharedSubtypeMixed.of_bc hl₁)
  have hwmσ : (τ_m.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ_m _ hcm).mpr hwmL
  have hcmσ : (τ_m.substLifetimes σ).Closed := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.closed_of_eraseFree_eq (BC.Value.eraseFree_mapOptLifetimes _ τ_m) hcm
  have hαmσ : α ∉ (τ_m.substLifetimes σ).lifetimes := fun hx =>
    not_mem_allLifetimes_swap hα'm (BC.Value.lifetimes_subset_allLifetimes _ hx)
  have hrev := SharedSubtypeGhost.addLive hD hfresh hwmσ hαmσ h₁ hcmσ hmσ
  -- the witness renamed outside its layout annotations
  let g : Option Lifetime → Option Lifetime := Option.map σ
  have hwg : (τ_m.mapOptLifetimesNoLayout g).WellFormedL D Δ.toBC :=
    (BC.Value.WellFormedL.mapOptLifetimesNoLayout_iff hD g τ_m hcm).mpr hwmL
  have hcg : (τ_m.mapOptLifetimesNoLayout g).Closed :=
    BC.Value.closed_of_eraseFree_eq (BC.Value.mapOptLifetimes_const_mapOptLifetimesNoLayout g τ_m)
      hcm
  have hlay : BC.Value.LayoutEquivalent D (τ_m.mapOptLifetimesNoLayout g) (τ_m.substLifetimes σ) := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    rw [BC.Value.substLifetimes_eq_mapOpt] at hwmσ hcmσ
    exact BC.Value.OffLayoutEq.layoutEquivalent hD _ _ (offLayoutEq_mapOptNoLayout_mapOpt g τ_m)
      hwg hwmσ hcg hcmσ
  have hlow := ((hlay.subtypeRecV hD Δ.toBC (Γ.addLive α).toLftCtx ∅ hcg hcmσ hwg hwmσ).1).toSharedRec
    hD hwg
  have hfix : ∀ x ∈ (fnErase τ₀).lifetimes, g (some x) = some x := by
    intro x hx
    have hx₀ := fnErase_lifetimes_subset τ₀ x hx
    have hxα : x ≠ α := fun e => h₀ (e ▸ hx₀)
    have hxα' : x ≠ α' := fun e => hα'₀ (e ▸ BC.Value.lifetimes_subset_allLifetimes _ hx₀)
    simp only [g, Option.map_some]
    exact congrArg some (Equiv.swap_apply_of_ne_of_ne hxα hxα')
  refine ⟨τ_m.mapOptLifetimesNoLayout g, ?_, ?_, hwg.toWF hcg,
    .transRule (SharedSubtypeMixed.of_bc hlow) hrev⟩
  · rw [fnErase_mapOptNoLayout, ← he,
      mapOptNoLayout_congr_lifetimes (g := fun x => x) rfl _ hfix, BC.Value.mapOptLifetimesNoLayout_id]
  · exact hc.trans (BC.Compat.ofShapeRec hwmL hwg hcm hcg
      (BC.Value.shape_mapOptLifetimesNoLayout g τ_m).symm)

/-- `SubtypeMixed.addLiveF` at `⊢_ghost`. -/
private theorem SubtypeGhost.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes) (hlc₀ : τ₀.Closed)
    (h : SubtypeGhost D Δ Γ Α τ₀ τ₁) :
    SubtypeGhost D Δ (Γ.addLive α) Α τ₀ τ₁ :=
  SubtypeMixed.addLiveF hD hfresh rfl (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh) hΑ hw₀ h₀ h₁
    hlc₀ h

/-- `SubtypeGhost.addLive` for a `±` link. -/
private theorem SubtypeGhostPol.addLive_pm {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes) (hlc₀ : τ₀.Closed)
    (h : SubtypeGhostPol D Δ Γ (.pm Γ) Α τ₀ τ₁) :
    SubtypeGhostPol D Δ (Γ.addLive α) (.pm (Γ.addLive α)) Α τ₀ τ₁ :=
  SubtypeMixed.addLive_lft_pm hD h rfl (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
    (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh) h₀ h₁ (BC.LftSet.not_mem_lifetimes_of_ne hΑ)
    hw₀ hlc₀

/-- `SharedSubtypeGhost.addLive` for a view read at `±Γ_b` (RC-18), the protection context
    reviving the fresh lifetime too. -/
private theorem SharedSubtypeGhostPol.addLive_prot {Δ : TyVarCtx} {Γ Γ_b : LLBCA.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α) (hfreshb : Γ_b.toLftCtx.fresh α)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes) (hlc₀ : τ₀.Closed)
    (h : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ₀ τ₁) :
    SharedSubtypeGhostPol D Δ (Γ.addLive α) (.pm (Γ_b.addLive α)) τ₀ τ₁ :=
  SharedSubtypeMixed.addLive_lft_pm_prot hD h rfl rfl (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
    (BC.LftCtx.fresh_not_mem_lifetimes hfreshb) (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh)
    h₀ h₁ hw₀ hlc₀

/-- `ForgettableMixed.addLiveF` at `⊢_ghost`. -/
private theorem ForgettableGhost.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw : τ.WellFormedL D Δ.toBC) (hτ : α ∉ τ.lifetimes) (hlc : τ.Closed)
    (h : ForgettableGhost D Δ Γ Α inside τ) :
    ForgettableGhost D Δ (Γ.addLive α) Α inside τ :=
  ForgettableMixed.addLiveF hD hfresh rfl (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh) hΑ hw hτ hlc h

/-- `ForgettableGhost.addLive` at `±` (RC-16a): the protection context is revived too. -/
private theorem ForgettableGhostPol.addLive_pm {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.toLftCtx.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw : τ.WellFormedL D Δ.toBC) (hτ : α ∉ τ.lifetimes) (hlc : τ.Closed)
    (h : ForgettableGhostPol D Δ Γ (.pm Γ) Α inside τ) :
    ForgettableGhostPol D Δ (Γ.addLive α) (.pm (Γ.addLive α)) Α inside τ :=
  ForgettableMixed.addLive_lft_pm hD h rfl (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
    (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh) hτ (BC.LftSet.not_mem_lifetimes_of_ne hΑ) hw hlc

/-- `SubtypeMixed.addLiveF` at `±Γ_b`, the protection context `Γ_b` revived too. -/
private theorem SubtypeMixed.addLiveF_pm {Δ : TyVarCtx} {Γ Γ' Γ_b : LLBCA.LftCtx}
    {G : Finset Lifetime} {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh_b : Γ_b.toLftCtx.fresh α) (hfresh : Γ.toLftCtx.fresh α)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hαG : α ∉ G)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes) (hlc₀ : τ₀.Closed)
    (h : SubtypeMixed D Δ Γ G (.pm Γ_b) Α τ₀ τ₁) :
    SubtypeMixed D Δ Γ' G (.pm (Γ_b.addLive α)) Α τ₀ τ₁ :=
  h.addLive_lft_pm_prot hD hΓ' rfl (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
    (BC.LftCtx.fresh_not_mem_lifetimes hfresh_b) hαG h₀ h₁
    (BC.LftSet.not_mem_lifetimes_of_ne hΑ) hw₀ hlc₀

private theorem BC.Value.AllValidLifetimes.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (hall : BC.Value.AllValidLifetimes Γ τ) :
    BC.Value.AllValidLifetimes (Γ.addLive α) τ :=
  BC.Value.AllValidLifetimes.monoLive (fun _ hl => Finset.mem_insert_of_mem hl) hall

private theorem BC.Value.AllFrozen.not_mem_lifetimes
    {Γ : BC.LftCtx} {α : Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (hall : τ.AllFrozen Γ) :
    α ∉ τ.lifetimes := by
  have hopt : ∀ {β : Option BC.LftVar},
      BorrowCheck.BC.LftFrozenOptOrBound Γ β → α ∉ BC.LftVar.freeLifetimes β := by
    intro β hβ
    rcases β with _ | (β | b)
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
    · simp only [BorrowCheck.BC.LftFrozenOptOrBound, BC.LftFrozenOpt] at hβ
      intro hmem
      have heq : α = β := by
        simpa [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] using hmem
      exact hfresh.2.1 (heq ▸ hβ)
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  induction τ using BC.Value.induct with
  | symbolic => simp [BC.Value.lifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at hall
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨ih₀ hall.1, ih₁ hall.2⟩
  | resLoan β p c γ f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at hall
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨⟨hopt hall.1, ihp hall.2.2.1⟩, ihc hall.2.2.2.1⟩,
        hopt hall.2.1⟩, ihf hall.2.2.2.2⟩
  | resBorrow β p γ f ihp ihf =>
      simp only [BC.Value.AllFrozen] at hall
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨hopt hall.1, ihp hall.2.2.1⟩, hopt hall.2.1⟩, ihf hall.2.2.2⟩
  | lit => simp [BC.Value.lifetimes]
  | var => simp [BC.Value.lifetimes]
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hall
      exact BC.Value.not_mem_tuple_lifetimes_of_get (fun i hi =>
        ihs τs[i] (List.getElem_mem hi)
          (hall τs[i] (List.getElem_mem hi)))
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at hall
      refine BC.Value.not_mem_adt_lifetimes_of_get (fun β hβ => ?_)
        (fun i hi => ihs τs[i] (List.getElem_mem hi)
          (hall.2 τs[i] (List.getElem_mem hi)))
      intro heq
      have := hall.1 β hβ
      subst heq
      simp only [BorrowCheck.BC.LftFrozenOptOrBound, BC.LftFrozenOpt] at this
      exact hfresh.2.1 this
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hall
      exact BC.Value.not_mem_cons_lifetimes_of_get
        (fun k hk => ihυ υs[k] (List.getElem_mem hk)
          (hall υs[k] (List.getElem_mem hk)))
  | mutBorrow β τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at hall
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hopt hall.1, ihp hall.2.1⟩, ihc hall.2.2⟩
  | shrBorrow β τ ih
  | mutLoan β τ ih
  | shrLoan β τ ih =>
      simp only [BC.Value.AllFrozen] at hall
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨hopt hall.1, ih hall.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at hall
      simpa only [BC.Value.lifetimes] using ih hall
  | bot => simp [BC.Value.lifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at hall
      have htup := BC.Value.not_mem_tuple_lifetimes_of_get (α := α) (τs := τs) (fun i hi =>
        ihs τs[i] (List.getElem_mem hi) (hall.2.1 τs[i] (List.getElem_mem hi)))
      simp only [BC.Value.lifetimes] at htup
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨fun hm => hfresh.2.1 (hall.1 α hm), htup⟩, ih hall.2.2⟩

private theorem BC.Value.AllFrozen.addLive
    {Γ : BC.LftCtx} {α : Lifetime} {τ : BC.Value}
    (hall : τ.AllFrozen Γ) : τ.AllFrozen (Γ.addLive α) := by
  induction τ using BC.Value.induct with
  | symbolic => simp only [BC.Value.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨ih₀ hall.1, ih₁ hall.2⟩
  | resLoan β p c γ f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, hall.2.1, ihp hall.2.2.1, ihc hall.2.2.2.1, ihf hall.2.2.2.2⟩
  | resBorrow β p γ f ihp ihf =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, hall.2.1, ihp hall.2.2.1, ihf hall.2.2.2⟩
  | lit => simp only [BC.Value.AllFrozen]
  | var => simp only [BC.Value.AllFrozen]
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      intro τ hτ
      exact ihs τ hτ (hall τ hτ)
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, fun τ hτ => ihs τ hτ (hall.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact fun υ hυ => ihυ υ hυ (hall υ hυ)
  | mutBorrow β τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, ihp hall.2.1, ihc hall.2.2⟩
  | shrBorrow β τ ih
  | mutLoan β τ ih
  | shrLoan β τ ih =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, ih hall.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ih hall
  | bot => simp only [BC.Value.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, fun τ' hτ' => ihs τ' hτ' (hall.2.1 τ' hτ'), ih hall.2.2⟩

private theorem BC.LftLe.addLive_fresh_left {Γ : BC.LftCtx}
    {α β : Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe (Γ.addLive α) α β) :
    β = α := by
  have h' := BorrowCheck.BC.LftLe.eq_of_no_outgoing (Γ := Γ.addLive α)
    (Finset.mem_insert_self α Γ.live) (fun c hc => (hfresh.2.2 c hc).1) h rfl
  simpa using h'

private theorem BC.LftLive.addLive {Γ : BC.LftCtx}
    {α β : Lifetime}
    (h : BC.LftLive Γ β) :
    BC.LftLive (Γ.addLive α) β :=
  Finset.mem_insert_of_mem h

private theorem BC.LftLiveOpt.ne_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) (h : BC.LftLiveOpt Γ β) :
    β ≠ some α := by
  rintro rfl
  exact hfresh.1 h

private theorem Values.AllValidLifetimes.of_get {Γ : BC.LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.AllValidLifetimes Γ vs[i]) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.WellFormed D Δ Γ Α vs[i] allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem Value.AllValidLifetimes.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {v : Value}
    (h : Value.AllValidLifetimes Γ v) :
    Value.AllValidLifetimes (Γ.addLive α) v := by
  have key : ∀ n (v : Value), sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.AllValidLifetimes (Γ.addLive α) v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize h
        cases v with
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
        | ifThenElse | fnPtr =>
            exact Value.AllValidLifetimes.monoLive (fun _ hl => Finset.mem_insert_of_mem hl) h
        | lit => trivial
        | var name v =>
            simpa only [Value.AllValidLifetimes] using
              ih v (by
                simp only [Value.var.sizeOf_spec] at hsize
                omega) h
        | tuple vs =>
            exact Values.AllValidLifetimes.of_get (fun i hi =>
              ih vs[i] (by
                have hlt := Value.getElem_size_lt vs i hi
                omega) (Values.AllValidLifetimes.get h i hi))
        | adt T n? cns αs τs vs =>
            have hopt : ∀ β : Option Lifetime,
                BC.LftLiveOpt Γ β → BC.LftLiveOpt (Γ.addLive α) β := by
              intro β hβ
              cases β with
              | none => trivial
              | some β => exact BC.LftLive.addLive hβ
            have hfields : Values.AllValidLifetimes (Γ.addLive α) vs := by
              refine Values.AllValidLifetimes.of_get (fun i hi => ?_)
              refine ih vs[i] ?_
                (h.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases αs with
            | none => exact hfields
            | some lfts =>
                exact ⟨fun β hβ => hopt β (h.1 β hβ),
                  fun τ hτ => BC.Value.AllValidLifetimes.addLive (h.2.1 τ hτ), hfields⟩
        | mutLoan ℓ α₀ β τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.addLive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ β τ_p_0 τ_p v =>
            refine ⟨BC.LftLive.addLive h.1, ?_,
              BC.Value.AllValidLifetimes.addLive h.2.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.2.1,
              ih v (by simp_all; omega) h.2.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.1
        | deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c =>
            refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | cyclicMutLoan | cyclicMutBorrow =>
            exact Value.AllValidLifetimes.monoLive (fun _ hl => Finset.mem_insert_of_mem hl) h
        | virtualMutLoan α₀ β v τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.addLive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | shrLoan vis ℓ β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | shrBorrow ℓ α₀ τ₀ β τ =>
            refine ⟨BC.LftLive.addLive h.1,
              BC.Value.AllValidLifetimes.addLive h.2.1, ?_,
              BC.Value.AllValidLifetimes.addLive h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.2.1
        | deadShrBorrow β τ₀ τ =>
            refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | box v =>
            exact ih v (by simp_all; omega) h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ih v (by simp_all; omega) h
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

def Capa.NoLifetime (α : Lifetime) : Capa → Prop
  | .deref β => β ≠ α
  | _ => True

private theorem PlaceEval.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} {π π' : Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (hfresh : Γ.fresh α) (hk : k.NoLifetime α)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval (Γ.addLive α) Ω π v P k v' π' := by
  induction h with
  | ifThenElse hv hi ih => exact .ifThenElse hv (ih hk)
  | enterReservedLoan hv hne hi ih =>
      refine .enterReservedLoan hv ?_ (ih hk)
      rcases hne with hm | hi | hn | ⟨γ, he, hl⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hn))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, he,
          BC.LftLe.addLive_of_ne hfresh (by simpa [Capa.NoLifetime, he] using hk) hl⟩))
  | enterActivatedResLoan hv hi ih => exact .enterActivatedResLoan hv (ih hk)
  | enterActivatedResBorrow hv hi ih => exact .enterActivatedResBorrow hv (ih hk)
  | cyclicResBorrow hv hp hc hr hi ih =>
      refine .cyclicResBorrow hv hp ?_ hr (ih hk)
      rcases hc with hm | hi | hn | ⟨γ, he, hl⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hn))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, he,
          BC.LftLe.addLive_of_ne hfresh (by simpa [Capa.NoLifetime, he] using hk) hl⟩))
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv hP hallow (ih hk)
  | derefMutBorrowDerefCapa hv hP heq hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP heq
        (BC.LftLe.addLive_of_ne hfresh (by
          simpa [Capa.NoLifetime, heq] using hk) hle)
        (ih hk)
  | derefShrBorrow hv hread hallow _ ih =>
      refine .derefShrBorrow hv hread ?_ (ih hk)
      rcases hallow with himmut | ⟨β, heq, hle⟩
      · exact Or.inl himmut
      · exact Or.inr ⟨β, heq,
          BC.LftLe.addLive_of_ne hfresh (by
            simpa [Capa.NoLifetime, heq] using hk) hle⟩
  | enterSharedLoan hv hne _ ih =>
      exact .enterSharedLoan hv hne (ih hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow (ih hk)
  | cyclicMutLoan hv hread _ ih =>
      exact .cyclicMutLoan hv hread (ih hk)
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hk)
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom hv (ih hk)
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup hP (ih hk)

  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup hP (ih hk)

private theorem PlaceEval.allValidLifetimes
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (henv : ∀ {ρ : Path} {w : Value},
      EnvRead Ω ρ w → Value.AllValidLifetimes Γ w)
    (hv : Value.AllValidLifetimes Γ v)
    (h : PlaceEval Γ Ω π v P k v' π') :
    Value.AllValidLifetimes Γ v' := by
  induction h with
  | ifThenElse he hi ih =>
      subst he
      exact ih hv.1
  | enterReservedLoan he hk hi ih =>
      subst he
      exact ih hv.2.2.2.2.1
  | enterActivatedResLoan he hi ih | enterActivatedResBorrow he hi ih =>
      subst he
      exact ih hv.2.2.1
  | cyclicResBorrow he hp hc hr hi ih => exact ih (henv hr).2.2.2.1
  | base _ heq =>
      subst heq
      exact hv
  | derefBox heq _ _ ih =>
      subst heq
      exact ih hv
  | derefMutBorrow heq _ _ _ ih =>
      subst heq
      exact ih hv.2.2.2.2
  | derefMutBorrowDerefCapa heq _ _ _ _ ih =>
      subst heq
      exact ih hv.2.2.2.2
  | derefShrBorrow heq hread _ _ ih =>
      subst heq
      have hl := henv hread
      exact ih hl.2
  | enterSharedLoan heq _ _ ih =>
      subst heq
      exact ih hv.2
  | enterVirtualMutLoan heq _ _ ih =>
      subst heq
      exact ih hv.2.2.1
  | cyclicMutLoan heq hread _ ih =>
      /- The environment jump: the value the evaluation continues from is the
         cyclic mutable borrow's retained value, whose validity comes from the
         environment rather than from `hv`. -/
      subst heq
      exact ih (henv hread).2.2.2.2.2.2
  | enterFakeMutLoan heq _ ih =>
      subst heq
      exact ih hv.2
  | enterVirtualBottom heq _ ih =>
      subst heq
      exact ih hv
  | fieldTuple heq hlookup _ _ ih =>
      subst heq
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hv_i := Values.AllValidLifetimes.get hv _ hi
      rw [hget] at hv_i
      exact ih hv_i

  | fieldAdt heq hlookup _ _ ih =>
      subst heq
      exact ih (hv.read (.fieldAdt rfl hlookup rfl (.base rfl rfl)))


private theorem avl_mutLoan {Γ : BC.LftCtx} {b : Option Lifetime} {τ : BC.Value}
    (hb : BC.LftLiveOpt Γ b) (hτ : BC.Value.AllValidLifetimes Γ τ) :
    BC.Value.AllValidLifetimes Γ (.mutLoan ↑b τ) :=
  BC.Value.AllValidLifetimes_mutLoan.mpr
    ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftLiveOptV_ofOpt] using hb, hτ⟩

private theorem avl_mutBorrow {Γ : BC.LftCtx} {b : Option Lifetime} {p τ : BC.Value}
    (hb : BC.LftLiveOpt Γ b) (hp : BC.Value.AllValidLifetimes Γ p)
    (hτ : BC.Value.AllValidLifetimes Γ τ) :
    BC.Value.AllValidLifetimes Γ (.mutBorrow ↑b p τ) :=
  BC.Value.AllValidLifetimes_mutBorrow.mpr
    ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftLiveOptV_ofOpt] using hb, hp, hτ⟩

private theorem closed_mutLoan {b : Option Lifetime} {τ : BC.Value} (h : τ.Closed) :
    (BC.Value.mutLoan ↑b τ).Closed :=
  ⟨by simp, h⟩

private theorem closed_mutBorrow {b : Option Lifetime} {p τ : BC.Value} (hp : p.Closed)
    (h : τ.Closed) : (BC.Value.mutBorrow ↑b p τ).Closed :=
  ⟨by simp, hp, h⟩

private theorem wfL_latestFuture {Δ : TyVarCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormed D Δ.toBC) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (latestFuture τ_f τs).WellFormedL D Δ.toBC :=
  (BC.Value.WellFormed.latestFuture hf hs).toL

private theorem subtypeSequence.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : τ_f.WellFormed D Δ.toBC) (hws : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (Γ.addLive α) Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨SubtypeGhostPol.addLive_pm hD hfresh hΑ
        hwf.toL
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hf) (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
          (hs τ (by simp))) (hwf.closed _)
          h.1,
        ih (hws τ (by simp)) (fun τ' hτ' => hws τ' (by simp [hτ'])) (hs τ (by simp))
          (fun τ' hτ' => hs τ' (by simp [hτ'])) h.2⟩

private theorem ForgettablePol.addLive_pm {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α Α_w : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hal : Value.AllValidLifetimes Γ v)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (h : ForgettablePol D Δ Γ (.pm Γ) Α inside v) :
    ForgettablePol D Δ (Γ.addLive α) (.pm (Γ.addLive α)) Α inside v := by
  /- Well-formedness is only consulted for the BC types a value stores, so its
     own index is independent of the forgettability index and is quantified
     inside the motive: `Forgettable-SharedLoan` keeps `Α` while
     `Value.WellFormed` grows it. -/
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ =>
      ε = .pm Γ → Γ.toLftCtx.fresh α →
      (∀ β ∈ Α, β ≠ some α) →
      Value.AllValidLifetimes Γ v →
      (∃ Α_w : BC.LftSet, Value.WellFormed D Δ Γ Α_w v allowDead) →
      ForgettablePol D Δ (Γ.addLive α) (.pm (Γ.addLive α)) Α inside v)
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
    intros; trivial
  case fnPtr =>
    intro Γ ε _ inside v f τs τ_fn τ_fn_0 hv _ _ _ _ _
    exact .fnPtr hv
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanLeft | activatedResBorrowLeft | activatedResLoanRight | activatedResBorrowRight =>
    intros; trivial
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case cyclicMutLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case resLoan =>
    intro Γ ε Α inside source c res vis ℓ a₀ b₀ γ b p f ts hv ht hc hf ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hfutureWf := BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.2.2.2.2.2.1
      hw.2.2.2.2.2.2.2.2.2.2.2
    have hfutureLive := BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.2.1
      hal.2.2.2.2.2.2.2
    have hmlWf : BC.Value.WellFormedL D Δ.toBC (.mutLoan b (latestFuture f ts)) :=
      BC.Value.WellFormedL.mutLoan_iff.mpr hfutureWf.toL
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan b (latestFuture f ts)) :=
      avl_mutLoan hal.2.2.2.1 hfutureLive
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.2.1
    have hf' := ForgettableGhostPol.addLive_pm hD hfresh hΑ
      hmlWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmlLive) (closed_mutLoan (hfutureWf.closed _)) hf
    have hcLive := toBC_allLive (hw.2.2.2.1.weak hD) hal.2.2.2.2.1 rfl
    have ht' : HasTypeMixed D Δ ((Γ.addLive α).kill γ) (Γ.addLive α).ghosts (.pm (Γ.addLive α)) ∅ c p :=
      SubtypeMixed.addLiveF_pm hD hfresh (BC.LftCtx.fresh_kill hfresh)
        (show ((Γ.addLive α).kill γ).toLftCtx = (Γ.kill γ).toLftCtx.addLive α from
          BC.LftCtx.addLive_kill hfresh hne) (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh)
        BC.LftSet.empty_ne hw.2.2.2.1.toBC
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hcLive)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (hw.2.2.2.1.weak hD).toBC_closed ht
    exact .resLoan rfl ht' (ih rfl hfresh BC.LftSet.empty_ne hal.2.2.2.2.1 ⟨_, hw.2.2.2.1⟩) hf'
  case resBorrow =>
    intro Γ ε Α inside res_b source ℓ a₀ a b₀ β p f₀ f ts hv hf rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hcurrentWf :=
      wfL_latestFuture hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2
    have hcurrentLive :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2.2.2
    have hmbWf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨hw.2.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.1.toL, hcurrentWf⟩
    have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      avl_mutBorrow hal.2.2.2.1 hal.2.2.2.2.2.2.1 hcurrentLive
    exact .resBorrow rfl (ForgettableGhostPol.addLive_pm hD hfresh hΑ
      hmbWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmbLive) (closed_mutBorrow (hw.2.2.2.2.2.2.2.2.1.closed _)
        ((BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2).closed _)) hf)
  case cyclicResLoan =>
    intro Γ ε Α inside source c vis ℓ Α_c b₀ b f ts hv hf rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmlWf : BC.Value.WellFormedL D Δ.toBC (.mutLoan (some b) (latestFuture f ts)) :=
      BC.Value.WellFormedL.mutLoan_iff.mpr
        (wfL_latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2)
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan (some b) (latestFuture f ts)) :=
      avl_mutLoan (b := some b) hal.2.1
        (BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2)
    exact .cyclicResLoan rfl (ForgettableGhostPol.addLive_pm hD hfresh hΑ
      hmlWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmlLive) (closed_mutLoan (b := some b)
        ((BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2).closed _)) hf)
  case cyclicResBorrow =>
    intro Γ ε Α inside source ℓ Α_c b₀ β f₀ f p ts hv hf rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmbWf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨hw.2.2.1, hw.2.2.2.2.2.1.toL,
          wfL_latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2⟩
    have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      avl_mutBorrow hal.2.1 hal.2.2.2.2.1
        (BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.1 hal.2.2.2.2.2.2)
    exact .cyclicResBorrow rfl (ForgettableGhostPol.addLive_pm hD hfresh hΑ
      hmbWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmbLive) (closed_mutBorrow (hw.2.2.2.2.2.1.closed _)
        ((BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2).closed _)) hf)
  case activatedResLoan =>
    intro Γ ε Α inside source child γ β p c f hv hf hi ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Value.AllValidLifetimes Γ (.resLoan γ p c β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    have htypeCl : (BC.Value.resLoan γ p c β f).Closed := by
      simpa only [Value.toBC] using (hw.weak hD).toBC_closed
    exact .activatedResLoan rfl
      (ForgettableGhostPol.addLive_pm hD hfresh hΑ
        hw.2.1.toL (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeCl hf)
      (ih rfl hfresh hΑ hal.2.2.1 ⟨Α_w, hw.2.2.1⟩)
  case activatedResBorrow =>
    intro Γ ε Α inside source child γ β p f hv hf hi ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Value.AllValidLifetimes Γ (.resBorrow γ p β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    have htypeCl : (BC.Value.resBorrow γ p β f).Closed := by
      simpa only [Value.toBC] using (hw.weak hD).toBC_closed
    exact .activatedResBorrow rfl
      (ForgettableGhostPol.addLive_pm hD hfresh hΑ
        hw.1.toL (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeCl hf)
      (ih rfl hfresh hΑ hal.2.2.1 ⟨Α_w, hw.2.1⟩)
  case ifThenElse =>
    intro Γ ε Α inside source child s b τ_i_0 τ hv hc ht ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    exact .ifThenElse rfl (ih rfl hfresh hΑ hal.1 ⟨Α_w, hw.1⟩)
      (ForgettableGhostPol.addLive_pm hD hfresh hΑ
        hw.2.1.toL (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2) (hw.2.1.closed _) ht)
  case lit =>
    intro Γ ε _ inside v q lv hv _ _ _ _ _
    exact .lit hv
  case var =>
    intro Γ ε _ inside v v_inner name hv hconstraint _ _ _ _ _
    exact .var hv hconstraint
  case tuple =>
    intro Γ ε _ inside v vs hv hcomponents ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .tuple rfl (fun i hi =>
      ih i hi rfl hfresh hΑ (Values.AllValidLifetimes.get hal i hi)
        ⟨Α_w, Values.WellFormed.get hwf i hi⟩)
  case adt =>
    intro Γ ε _ inside v T T_d n cns αs τs vs
      hv hd hshape hlenτ hm hlenvs hclause hfields ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    refine .adt rfl hd hshape hlenτ hm hlenvs ?_ ?_
    · intro hc
      obtain ⟨lfts, he, hα, hhead⟩ := hclause hc
      have hwHead : BC.Value.WellFormedL D Δ.toBC (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        obtain ⟨Td, hdw, _, hαw, hτw, _⟩ := hwf.1
        exact BC.Value.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hdw, by simpa using (hαw lfts he).symm, hτw.symm⟩, fun τ hτ => (hwf.2.2 τ hτ).toL⟩
      have hall : BC.Value.AllValidLifetimes Γ (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        rw [he] at hal
        refine BC.Value.AllValidLifetimes_adt.mpr ⟨fun β hβ => ?_, hal.2.1⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hβ
        exact BC.LftLiveOptV_ofOpt.mpr (hal.1 _ ha)
      have hcl : (BC.Value.adt T (lfts.map BC.LftVar.ofOpt) τs).Closed :=
        ⟨fun β hβ => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hβ
          exact BC.LftVar.closed_ofOpt a,
          BC.Values.LC_iff.mpr fun τ hτ => (hwf.2.2 τ hτ).closed _⟩
      exact ⟨lfts, he, hα, ForgettableGhostPol.addLive_pm hD hfresh hΑ
        hwHead (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hcl hhead⟩
    · intro k hk
      exact ih k hk rfl hfresh hΑ
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        ⟨Α_w, Values.WellFormed.get hwf.2.1 k hk⟩
  case mutBorrow =>
    intro Γ ε _ inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub
      hinner ih rfl hfresh _ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hτ_c : BC.Value.AllValidLifetimes Γ v_c.toBC :=
      toBC_allLive (hwf.2.2.2.1.weak hD) hal.2.2.2.2 rfl
    have hwτ_c : BC.Value.WellFormedL D Δ.toBC v_c.toBC :=
      Value.WellFormed.toBC hwf.2.2.2.1
    have hsub' := SubtypeMixed.addLiveF_pm hD hfresh (BC.LftCtx.fresh_kill hfresh)
      (show ((Γ.addLive α).kill β).toLftCtx = (Γ.kill β).toLftCtx.addLive α from
        BC.LftCtx.addLive_kill hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.2.1))
      (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh) BC.LftSet.empty_ne hwτ_c
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ_c)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
      (hwf.2.2.2.1.weak hD).toBC_closed hsub
    exact .mutBorrow rfl hsub'
      (ih rfl hfresh BC.LftSet.empty_ne hal.2.2.2.2 ⟨_, hwf.2.2.2.1⟩)
  case deadMutBorrow =>
    intro Γ ε _ inside v β τ_p_0 τ_p τ_c_0 τ_c hv hforget rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hall : BC.Value.AllValidLifetimes Γ (.mutBorrow β τ_p τ_c) :=
      avl_mutBorrow hal.1 hal.2.2.1 hal.2.2.2.2
    have hwb : BC.Value.WellFormedL D Δ.toBC (.mutBorrow β τ_p τ_c) :=
      BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwf.1, hwf.2.2.1.toL, hwf.2.2.2.1.toL⟩
    exact .deadMutBorrow rfl
      (ForgettableGhostPol.addLive_pm hD hfresh hΑ
        hwb
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutBorrow (hwf.2.2.1.closed _) (hwf.2.2.2.1.closed _)) hforget)
  case mutLoan =>
    intro Γ ε _ inside v vis ℓ β₀ β τ_f τs hv hforget rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) hal.2.1 hlatest
    exact .mutLoan rfl
      (ForgettableGhostPol.addLive_pm hD hfresh
        hΑ
        (BC.Value.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutLoan (b := some _) ((BC.Value.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2).closed _)) hforget)
  case cyclicMutLoan =>
    /- Mirrors `Forgettable-MutableLoan`; a cyclic loan's lifetime is optional,
       so the BC image is `mut_loan β (latest τ_f τs)` with `β : Option`. -/
    intro Γ ε _ inside v vis ℓ Α_c β τ_f τs hv hforget rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ (.mutLoan β (latestFuture τ_f τs)) :=
      avl_mutLoan hal.1 hlatest
    exact .cyclicMutLoan rfl
      (ForgettableGhostPol.addLive_pm hD hfresh
        hΑ
        (BC.Value.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutLoan (b := _) ((BC.Value.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2).closed _)) hforget)
  case cyclicMutBorrow =>
    /- Both obligations are directly on the stored types, so no `ToBC` premise
       has to be transported. -/
    intro Γ ε _ inside v v_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    exact .cyclicMutBorrow rfl
      (SubtypeGhostPol.addLive_pm hD hfresh BC.LftSet.empty_ne
        hwf.2.2.2.2.2.1.toL
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1) (hwf.2.2.2.2.2.1.closed _)
        hsub)
      (ForgettableGhostPol.addLive_pm hD hfresh hΑ
        hwf.2.2.2.2.2.1.toL
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1) (hwf.2.2.2.2.2.1.closed _) hforgetC)
  case virtualMutLoan =>
    intro Γ ε _ inside v v_inner β₀ β τ_f τs hv hforget
      hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) hal.2.1 hlatest
    exact .virtualMutLoan rfl
      (ForgettableGhostPol.addLive_pm hD hfresh
        hΑ
        (BC.Value.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutLoan (b := some _) ((BC.Value.WellFormed.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2).closed _)) hforget)
      (ih rfl hfresh hΑ hal.2.2.1 ⟨Α_w, hwf.1⟩)
  case fakeMutLoan =>
    intro Γ ε _ inside v v_inner β hv hallow hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .fakeMutLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih rfl hfresh hΑ hal.2 ⟨Α_w, hwf⟩)
  case shrLoan =>
    /- `Forgettable-SharedLoan`'s side condition now also allows the loan's
       lifetime to sit below an element of `Α`; that `LftLe` transports by
       `BC.LftLe.addLive_of_ne`, exactly as the deadness disjunct does. -/
    intro Γ ε _ inside v v_inner vis ℓ β hv hallow hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.1
    refine .shrLoan rfl (fun hvis => ?_) (ih rfl hfresh hΑ hal.2 ⟨_, hwf.2⟩)
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (BC.LftDead.addLive_of_ne hfresh hne hdead))
    · exact Or.inr (Or.inr
        ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle⟩)
  case shrBorrow =>
    intro Γ ε _ inside v ℓ β₀ τ₀ β τ hv _ _ _ _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro Γ ε _ inside v β τ₀ τ hv _ _ _ _ _
    exact .deadShrBorrow hv
  case box =>
    intro Γ ε _ inside v v_inner hv hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .box rfl (ih rfl hfresh hΑ hal ⟨Α_w, hwf⟩)
  case bot =>
    intro Γ ε _ inside v v_inner τ hv _ _ _ _ _
    exact .bot hv
  case a => rfl
  case a => exact hfresh
  case a => exact hΑ
  case a => exact hal
  case a => exact ⟨Α_w, hwf⟩

private theorem Forgettable.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α Α_w : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hal : Value.AllValidLifetimes Γ v)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (Γ.addLive α) Α inside v := by
  /- Well-formedness is only consulted for the BC types a value stores, so its
     own index is independent of the forgettability index and is quantified
     inside the motive: `Forgettable-SharedLoan` keeps `Α` while
     `Value.WellFormed` grows it. -/
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ =>
      ε = .circ → Γ.toLftCtx.fresh α →
      (∀ β ∈ Α, β ≠ some α) →
      Value.AllValidLifetimes Γ v →
      (∃ Α_w : BC.LftSet, Value.WellFormed D Δ Γ Α_w v allowDead) →
      Forgettable D Δ (Γ.addLive α) Α inside v)
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
    intros; trivial
  case fnPtr =>
    intro Γ ε _ inside v f τs τ_fn τ_fn_0 hv _ _ _ _ _
    exact .fnPtr hv
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanLeft | activatedResBorrowLeft | activatedResLoanRight | activatedResBorrowRight =>
    intros; trivial
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case cyclicMutLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case resLoan =>
    intro Γ ε Α inside source c res vis ℓ a₀ b₀ γ b p f ts hv ht hc hf ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hfutureWf := BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.2.2.2.2.2.1
      hw.2.2.2.2.2.2.2.2.2.2.2
    have hfutureLive := BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.2.1
      hal.2.2.2.2.2.2.2
    have hmlWf : BC.Value.WellFormedL D Δ.toBC (.mutLoan b (latestFuture f ts)) :=
      BC.Value.WellFormedL.mutLoan_iff.mpr hfutureWf.toL
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan b (latestFuture f ts)) :=
      avl_mutLoan hal.2.2.2.1 hfutureLive
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.2.1
    have hf' := ForgettableGhost.addLive hD hfresh hΑ
      hmlWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmlLive) (closed_mutLoan (hfutureWf.closed _)) hf
    have hcLive := toBC_allLive (hw.2.2.2.1.weak hD) hal.2.2.2.2.1 rfl
    have ht' : HasTypeMixed D Δ ((Γ.addLive α).kill γ) (Γ.addLive α).ghosts .circ ∅ c p :=
      SubtypeMixed.addLiveF hD (BC.LftCtx.fresh_kill hfresh)
        (show ((Γ.addLive α).kill γ).toLftCtx = (Γ.kill γ).toLftCtx.addLive α from
          BC.LftCtx.addLive_kill hfresh hne) (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh)
        BC.LftSet.empty_ne hw.2.2.2.1.toBC
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hcLive)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (hw.2.2.2.1.weak hD).toBC_closed ht
    exact .resLoan rfl ht' (ih rfl hfresh BC.LftSet.empty_ne hal.2.2.2.2.1 ⟨_, hw.2.2.2.1⟩) hf'
  case resBorrow =>
    intro Γ ε Α inside res_b source ℓ a₀ a b₀ β p f₀ f ts hv hf rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hcurrentWf :=
      wfL_latestFuture hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2
    have hcurrentLive :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2.2.2
    have hmbWf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨hw.2.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.1.toL, hcurrentWf⟩
    have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      avl_mutBorrow hal.2.2.2.1 hal.2.2.2.2.2.2.1 hcurrentLive
    exact .resBorrow rfl (ForgettableGhost.addLive hD hfresh hΑ
      hmbWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmbLive) (closed_mutBorrow (hw.2.2.2.2.2.2.2.2.1.closed _)
        ((BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2).closed _)) hf)
  case cyclicResLoan =>
    intro Γ ε Α inside source c vis ℓ Α_c b₀ b f ts hv hf rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmlWf : BC.Value.WellFormedL D Δ.toBC (.mutLoan (some b) (latestFuture f ts)) :=
      BC.Value.WellFormedL.mutLoan_iff.mpr
        (wfL_latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2)
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan (some b) (latestFuture f ts)) :=
      avl_mutLoan (b := some b) hal.2.1
        (BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2)
    exact .cyclicResLoan rfl (ForgettableGhost.addLive hD hfresh hΑ
      hmlWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmlLive) (closed_mutLoan (b := some b)
        ((BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2).closed _)) hf)
  case cyclicResBorrow =>
    intro Γ ε Α inside source ℓ Α_c b₀ β f₀ f p ts hv hf rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmbWf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨hw.2.2.1, hw.2.2.2.2.2.1.toL,
          wfL_latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2⟩
    have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      avl_mutBorrow hal.2.1 hal.2.2.2.2.1
        (BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.1 hal.2.2.2.2.2.2)
    exact .cyclicResBorrow rfl (ForgettableGhost.addLive hD hfresh hΑ
      hmbWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmbLive) (closed_mutBorrow (hw.2.2.2.2.2.1.closed _)
        ((BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2).closed _)) hf)
  case activatedResLoan =>
    intro Γ ε Α inside source child γ β p c f hv hf hi ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Value.AllValidLifetimes Γ (.resLoan γ p c β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    have htypeCl : (BC.Value.resLoan γ p c β f).Closed := by
      simpa only [Value.toBC] using (hw.weak hD).toBC_closed
    exact .activatedResLoan rfl
      (ForgettableGhost.addLive hD hfresh hΑ
        hw.2.1.toL (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeCl hf)
      (ih rfl hfresh hΑ hal.2.2.1 ⟨Α_w, hw.2.2.1⟩)
  case activatedResBorrow =>
    intro Γ ε Α inside source child γ β p f hv hf hi ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Value.AllValidLifetimes Γ (.resBorrow γ p β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    have htypeCl : (BC.Value.resBorrow γ p β f).Closed := by
      simpa only [Value.toBC] using (hw.weak hD).toBC_closed
    exact .activatedResBorrow rfl
      (ForgettableGhost.addLive hD hfresh hΑ
        hw.1.toL (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeCl hf)
      (ih rfl hfresh hΑ hal.2.2.1 ⟨Α_w, hw.2.1⟩)
  case ifThenElse =>
    intro Γ ε Α inside source child s b τ_i_0 τ hv hc ht ih rfl hfresh hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    exact .ifThenElse rfl (ih rfl hfresh hΑ hal.1 ⟨Α_w, hw.1⟩)
      (ForgettableGhost.addLive hD hfresh hΑ
        hw.2.1.toL (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2) (hw.2.1.closed _) ht)
  case lit =>
    intro Γ ε _ inside v q lv hv _ _ _ _ _
    exact .lit hv
  case var =>
    intro Γ ε _ inside v v_inner name hv hconstraint _ _ _ _ _
    exact .var hv hconstraint
  case tuple =>
    intro Γ ε _ inside v vs hv hcomponents ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .tuple rfl (fun i hi =>
      ih i hi rfl hfresh hΑ (Values.AllValidLifetimes.get hal i hi)
        ⟨Α_w, Values.WellFormed.get hwf i hi⟩)
  case adt =>
    intro Γ ε _ inside v T T_d n cns αs τs vs
      hv hd hshape hlenτ hm hlenvs hclause hfields ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    refine .adt rfl hd hshape hlenτ hm hlenvs ?_ ?_
    · intro hc
      obtain ⟨lfts, he, hα, hhead⟩ := hclause hc
      have hwHead : BC.Value.WellFormedL D Δ.toBC (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        obtain ⟨Td, hdw, _, hαw, hτw, _⟩ := hwf.1
        exact BC.Value.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hdw, by simpa using (hαw lfts he).symm, hτw.symm⟩, fun τ hτ => (hwf.2.2 τ hτ).toL⟩
      have hall : BC.Value.AllValidLifetimes Γ (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        rw [he] at hal
        refine BC.Value.AllValidLifetimes_adt.mpr ⟨fun β hβ => ?_, hal.2.1⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hβ
        exact BC.LftLiveOptV_ofOpt.mpr (hal.1 _ ha)
      have hcl : (BC.Value.adt T (lfts.map BC.LftVar.ofOpt) τs).Closed :=
        ⟨fun β hβ => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hβ
          exact BC.LftVar.closed_ofOpt a,
          BC.Values.LC_iff.mpr fun τ hτ => (hwf.2.2 τ hτ).closed _⟩
      exact ⟨lfts, he, hα, ForgettableGhost.addLive hD hfresh hΑ
        hwHead (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hcl hhead⟩
    · intro k hk
      exact ih k hk rfl hfresh hΑ
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        ⟨Α_w, Values.WellFormed.get hwf.2.1 k hk⟩
  case mutBorrow =>
    intro Γ ε _ inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub
      hinner ih rfl hfresh _ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hτ_c : BC.Value.AllValidLifetimes Γ v_c.toBC :=
      toBC_allLive (hwf.2.2.2.1.weak hD) hal.2.2.2.2 rfl
    have hwτ_c : BC.Value.WellFormedL D Δ.toBC v_c.toBC :=
      Value.WellFormed.toBC hwf.2.2.2.1
    have hsub' := SubtypeMixed.addLiveF hD (BC.LftCtx.fresh_kill hfresh)
      (show ((Γ.addLive α).kill β).toLftCtx = (Γ.kill β).toLftCtx.addLive α from
        BC.LftCtx.addLive_kill hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.2.1))
      (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh) BC.LftSet.empty_ne hwτ_c
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ_c)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
      (hwf.2.2.2.1.weak hD).toBC_closed hsub
    exact .mutBorrow rfl hsub'
      (ih rfl hfresh BC.LftSet.empty_ne hal.2.2.2.2 ⟨_, hwf.2.2.2.1⟩)
  case deadMutBorrow =>
    intro Γ ε _ inside v β τ_p_0 τ_p τ_c_0 τ_c hv hforget rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hall : BC.Value.AllValidLifetimes Γ (.mutBorrow β τ_p τ_c) :=
      avl_mutBorrow hal.1 hal.2.2.1 hal.2.2.2.2
    have hwb : BC.Value.WellFormedL D Δ.toBC (.mutBorrow β τ_p τ_c) :=
      BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwf.1, hwf.2.2.1.toL, hwf.2.2.2.1.toL⟩
    exact .deadMutBorrow rfl
      (ForgettableGhost.addLive hD hfresh hΑ
        hwb
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutBorrow (hwf.2.2.1.closed _) (hwf.2.2.2.1.closed _)) hforget)
  case mutLoan =>
    intro Γ ε _ inside v vis ℓ β₀ β τ_f τs hv hforget rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) hal.2.1 hlatest
    exact .mutLoan rfl
      (ForgettableGhost.addLive hD hfresh
        hΑ
        (BC.Value.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutLoan (b := some _) ((BC.Value.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2).closed _)) hforget)
  case cyclicMutLoan =>
    /- Mirrors `Forgettable-MutableLoan`; a cyclic loan's lifetime is optional,
       so the BC image is `mut_loan β (latest τ_f τs)` with `β : Option`. -/
    intro Γ ε _ inside v vis ℓ Α_c β τ_f τs hv hforget rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ (.mutLoan β (latestFuture τ_f τs)) :=
      avl_mutLoan hal.1 hlatest
    exact .cyclicMutLoan rfl
      (ForgettableGhost.addLive hD hfresh
        hΑ
        (BC.Value.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutLoan (b := _) ((BC.Value.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2).closed _)) hforget)
  case cyclicMutBorrow =>
    /- Both obligations are directly on the stored types, so no `ToBC` premise
       has to be transported. -/
    intro Γ ε _ inside v v_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    exact .cyclicMutBorrow rfl
      (SubtypeGhost.addLive hD hfresh BC.LftSet.empty_ne
        hwf.2.2.2.2.2.1.toL
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1) (hwf.2.2.2.2.2.1.closed _)
        hsub)
      (ForgettableGhost.addLive hD hfresh hΑ
        hwf.2.2.2.2.2.1.toL
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1) (hwf.2.2.2.2.2.1.closed _) hforgetC)
  case virtualMutLoan =>
    intro Γ ε _ inside v v_inner β₀ β τ_f τs hv hforget
      hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) hal.2.1 hlatest
    exact .virtualMutLoan rfl
      (ForgettableGhost.addLive hD hfresh
        hΑ
        (BC.Value.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (closed_mutLoan (b := some _) ((BC.Value.WellFormed.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2).closed _)) hforget)
      (ih rfl hfresh hΑ hal.2.2.1 ⟨Α_w, hwf.1⟩)
  case fakeMutLoan =>
    intro Γ ε _ inside v v_inner β hv hallow hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .fakeMutLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih rfl hfresh hΑ hal.2 ⟨Α_w, hwf⟩)
  case shrLoan =>
    /- `Forgettable-SharedLoan`'s side condition now also allows the loan's
       lifetime to sit below an element of `Α`; that `LftLe` transports by
       `BC.LftLe.addLive_of_ne`, exactly as the deadness disjunct does. -/
    intro Γ ε _ inside v v_inner vis ℓ β hv hallow hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.1
    refine .shrLoan rfl (fun hvis => ?_) (ih rfl hfresh hΑ hal.2 ⟨_, hwf.2⟩)
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (BC.LftDead.addLive_of_ne hfresh hne hdead))
    · exact Or.inr (Or.inr
        ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle⟩)
  case shrBorrow =>
    intro Γ ε _ inside v ℓ β₀ τ₀ β τ hv _ _ _ _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro Γ ε _ inside v β τ₀ τ hv _ _ _ _ _
    exact .deadShrBorrow hv
  case box =>
    intro Γ ε _ inside v v_inner hv hinner ih rfl hfresh hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .box rfl (ih rfl hfresh hΑ hal ⟨Α_w, hwf⟩)
  case bot =>
    intro Γ ε _ inside v v_inner τ hv _ _ _ _ _
    exact .bot hv
  case a => rfl
  case a => exact hfresh
  case a => exact hΑ
  case a => exact hal
  case a => exact ⟨Α_w, hwf⟩

/-- Typing transports to an extended lifetime context: exact conversion is
    context-free, and the mixed subtyping step transports by `SubtypeGhost.addLive`
    once the fresh lifetime is known to occur in neither side. -/
private theorem HasTypeGhost.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α Α_w : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ)
    (h : HasTypeGhost D Δ Γ Α v τ) :
    HasTypeGhost D Δ (Γ.addLive α) Α v τ := by
  have hv := toBC_allLive (hwf.weak hD) hal rfl
  exact SubtypeGhost.addLive hD hfresh hΑ (Value.WellFormed.toBC hwf)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hv)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ) (hwf.weak hD).toBC_closed h

/-- `HasTypeGhost.addLive` for a `±` link. -/
private theorem HasTypeGhostPol.addLive_pm {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α Α_w : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ)
    (h : HasTypeGhostPol D Δ Γ (.pm Γ) Α v τ) :
    HasTypeGhostPol D Δ (Γ.addLive α) (.pm (Γ.addLive α)) Α v τ := by
  have hv := toBC_allLive (hwf.weak hD) hal rfl
  exact SubtypeGhostPol.addLive_pm hD hfresh hΑ (Value.WellFormed.toBC hwf)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hv)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ) (hwf.weak hD).toBC_closed h

private theorem BC.LftSet.filterLe_addLive_retarget {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} (hfresh : Γ.fresh α) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead (Γ.addLive α) β ∨
      ∃ γ ∈ BC.LftSet.filterLe (Γ.addLive α) μ Α, BC.LftLe (Γ.addLive α) β γ := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  have hne := BC.LftLiveOpt.ne_fresh hfresh hv.valid
  have hv' : BC.LftLiveNonempty (Γ.addLive α) β := by
    rcases β with _ | b
    · exact hv.elim
    · exact BC.LftLive.addLive hv
  exact Or.inr ⟨β, BC.LftSet.mem_filterLe.mpr ⟨hv', BC.LftLe.addLive_of_ne hfresh hne hle,
    γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hβγ⟩, BC.LftLe.refl rfl⟩

private theorem BC.LftSet.filterLe_ne_fresh {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} (hfresh : Γ.fresh α) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, β ≠ some α :=
  fun _ hβ => BC.LftLiveOpt.ne_fresh hfresh (BC.LftSet.mem_filterLe.mp hβ).1.valid

/-- Adding a fresh live lifetime preserves the coverage conjunct of the cyclic
    clauses, as for the hidden shared loan's justification. -/
private theorem CyclicCover.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {Α Α_c : BC.LftSet} {allowDead : Bool} (hfresh : Γ.fresh α)
    (hne : ∀ γ ∈ Α_c, γ ≠ some α) (h : CyclicCover Γ Α Α_c allowDead) :
    CyclicCover (Γ.addLive α) Α Α_c allowDead := by
  intro g hg
  rcases h g hg with hdead | ⟨γ, hγ, hle, hnd⟩
  · exact Or.inl ⟨hdead.1, BC.LftDead.addLive_of_ne hfresh (hne _ hg) hdead.2⟩
  · exact Or.inr ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh (hne _ hg) hle,
      fun hd => hnd ((BC.Ctx.Le.addLive_rev α).lftDead hd)⟩

/-- A well-formed function pointer stays well formed when a fresh lifetime
    is added as live. -/
private theorem Value.WellFormed.fnPtr_addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hal : Value.AllValidLifetimes Γ (.fnPtr f τs τ_fn τ_fn_0))
    (h : Value.WellFormed D Δ Γ Α (.fnPtr f τs τ_fn τ_fn_0) allowDead) :
    Value.WellFormed D Δ (Γ.addLive α) Α (.fnPtr f τs τ_fn τ_fn_0) allowDead := by
  have hτv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ := hal.1
  have hvfn : τ_fn.AllValidLifetimes Γ := hal.2.1
  have hv₀ : τ_fn_0.AllValidLifetimes Γ := hal.2.2
  have hαΓ : α ∉ Γ.live := hfresh.1
  have hlive : ∀ x, BC.LftLive Γ x → BC.LftLive (Γ.addLive α) x :=
    fun _ hx => Finset.mem_insert_of_mem hx
  have hαlft : ∀ {τ : BC.Value}, τ.AllValidLifetimes Γ → α ∉ τ.lifetimes :=
    fun hv hm => hαΓ (BC.Value.lifetimes_allLive hv α hm)
  have hliveA : ∀ x, x ∈ (Γ.addLive α).live ↔ x = α ∨ x ∈ Γ.live := fun x => Finset.mem_insert
  obtain ⟨f_d, hf, hlenτ, -, -, -, -, -, hpin0, hpin, -, hwfs, -⟩ := id h
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hwfs τ hτ).closed
  -- the constraints of the pinned type avoid `α`
  have hαC₀ : ∀ {n C₀ τs_fn τ'}, τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
      α ∉ BC.LftVarConstraint.lifetimes C₀ := by
    intro n C₀ τs_fn τ' heq hm
    refine hαlft hv₀ ?_
    rw [heq]
    simp only [BC.Value.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hm)
  have hαopen : ∀ {n C₀ τs_fn τ'} {βs : List Lifetime}, τ_fn_0 = .fnPtr n C₀ τs_fn τ' → α ∉ βs →
      ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C₀,
        c.shorter ≠ some α ∧ c.longer ≠ some α := by
    intro n C₀ τs_fn τ' βs heq hαβ c hc
    refine ⟨fun hs => ?_, fun hl => ?_⟩
    · rcases BC.LftVarConstraint.mem_openFree hc (Or.inl hs) with h' | h'
      · exact hαC₀ heq h'
      · exact hαβ h'
    · rcases BC.LftVarConstraint.mem_openFree hc (Or.inr hl) with h' | h'
      · exact hαC₀ heq h'
      · exact hαβ h'
  have hατs : ∀ τ_j ∈ τs, α ∉ τ_j.lifetimes := fun τ_j hτ => hαlft (hτv τ_j hτ)
  have hpin0' : Pin D Δ (Γ.addLive α) f τs τ_fn_0 allowDead :=
    Pin.addLive_wf hD ⟨f_d, hf, hlenτ⟩ hwfs hfresh hατs (hαlft hv₀) hpin0
  have hpin' : Pin D Δ (Γ.addLive α) f τs τ_fn allowDead :=
    Pin.addLive_wf hD ⟨f_d, hf, hlenτ⟩ hwfs hfresh hατs (hαlft hvfn) hpin
  have hτv' : ∀ τ ∈ τs, τ.AllValidLifetimes (Γ.addLive α) :=
    fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hτv τ hτ)
  have hstar := Value.WellFormed.fnPtr_star hf h
  rw [FnPtrStar.ofValid hτv] at hstar
  refine Value.WellFormed.fnPtr_of_star hf h hpin0'
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => ?_) ?_ hpin'
  · -- the forget clauses, re-opened away from `α`
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    obtain ⟨βs, hfr, hF⟩ := hF
    obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
      (τs := τs_fn) (τ := τ')
    rw [← heq] at hCv
    obtain ⟨βs₁, hfr₁, hF₁⟩ := BC.Forgettable.extend_rechoose (D := D) (Δ := Δ.toBC) {α}
      (fun x hx => Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hτj hx))
      (fun x hx => Finset.mem_union_left _ (hCv x hx)) hfr hF
    have hαβ₁ : α ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    refine ⟨βs₁, hfr₁.mono fun x hx => ?_, BC.Forgettable.extend_addSink hD hliveA
      (fun c hc => hc) (fun c hc => Or.inl hc) hαΓ hαβ₁ (hαopen heq hαβ₁)
      (hαlft (hτv τ_j hτj)) (hwfs τ_j hτj).toL (hτc τ_j hτj) hF₁⟩
    simp only [Finset.mem_union, Finset.mem_singleton, BC.LftCtx.mem_lifetimes_iff_live,
      hliveA] at hx ⊢
    tauto
  · -- the (*) conditions in the larger context
    rw [FnPtrStar.ofValid hτv']
    obtain ⟨-, hcall, hγcl⟩ := hstar
    refine ⟨hτv', fun τ hτ => BC.Value.CallableAt.ctxMono hlive (hcall τ hτ), ?_⟩
    intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
    have hγα : γ ≠ α := fun he => hγ.1 (he ▸ Finset.mem_insert_self _ _)
    have hγ₀ : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr (fun h' => hγ.1 (hlive γ h'))
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    obtain ⟨βs, hfr, hw, hmove, hforget⟩ := hγcl n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
    set τ'_j := Value.collapse (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀))
      γ τ_j with hτ'_j
    obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
      (τs := τs_fn) (τ := τ')
    rw [← heq] at hCv
    obtain ⟨βs₁, hfr₁, hinst₁, hF₁⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC)
      (X := τ_fn_0.allLifetimes ∪ τ'_j.allLifetimes) {α} (P := f_d.forgetClause j = true)
      (fun x hx => (BC.LftCtx.mem_lifetimes_iff_live Γ).mpr
        (BC.Value.lifetimes_allLive (hτv τ_j hτj) x hx))
      (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
      (by rwa [← Finset.union_assoc]) hτ'_j.symm hforget
    have hαβ₁ : α ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    -- `α` does not occur in the collapse: its lifetimes are `γ` or live in the extension
    have hcolLive : ∀ x ∈ τ'_j.lifetimes, x = γ ∨
        x ∈ (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).live := by
      intro x hx
      rw [← hinst₁, Value.collapse_eq_bc] at hx
      have hv := BC.Value.AllValidLifetimes.mapOptNoLayout
        (Γ' := (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).freshBelow γ)
        (g := BC.collapseLft (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ)
        (fun a _ => by
          rcases BC.CollapseCtx.collapse_cases
              (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ a with
            he | ⟨y, he, hy⟩
          · rw [he]; exact Finset.mem_insert_self _ _
          · rw [he]; exact Finset.mem_insert_of_mem hy) τ_j (hτv τ_j hτj)
      exact Finset.mem_insert.mp (BC.Value.lifetimes_allLive hv x hx)
    obtain ⟨hcon, hlv, hdead⟩ := BC.LftCtx.extend_addSink_rel (Γ' := Γ.addLive α)
      (βs := βs₁) (C := BC.LftVarConstraint.openFree (βs₁.map some) C₀) hliveA
      (fun c hc => hc) (fun c hc => Or.inl hc) hαΓ hαβ₁ (hαopen heq hαβ₁)
    have hαA := BC.LftCtx.not_mem_extend_live
      (C := BC.LftVarConstraint.openFree (βs₁.map some) C₀) hαΓ hαβ₁
    have hαF : α ∉ (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).live ∪
        τ'_j.lifetimes := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hαA h
      · rcases hcolLive α h with he | he
        · exact hγα he.symm
        · exact hαA he
    have hF₂ : f_d.forgetClause j = true → BC.Forgettable D Δ.toBC (((Γ.addLive α).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).freshBelow γ) ∅ false τ'_j :=
      fun hc => BC.Forgettable.freshBelow_keep hD Finset.subset_union_left hcon hlv
        (fun x hx hxn => hdead x (fun he => hαF (he ▸ hx)) hxn) Finset.subset_union_right
        hw.toL hw.closed (hF₁ hc)
    -- the extension of `Γ + α` ends the type argument as the one of `Γ` does
    have hendeq : Value.collapse ((Γ.addLive α).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ τ_j =
        Value.collapse (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ τ_j := by
      refine collapse_congr_lifetimes (fun x hx => ?_)
      have hxα : x ≠ α := fun he => hαlft (hτv τ_j hτj) (he ▸ hx)
      simp only [BC.LftDead.some_iff, BC.LftLive]
      exact ⟨fun h h' => h (hlv h'), fun h h' => hdead x hxα h h'⟩
    have hfr₂ : BC.Fresh n βs₁ ((Γ.addLive α).lifetimes ∪ {γ} ∪ τ_fn_0.allLifetimes ∪
        τ'_j.allLifetimes) := by
      refine hfr₁.mono fun x hx => ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases (hliveA x).mp ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx) with rfl | hx
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hx)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
    refine ⟨βs₁, ?_⟩
    dsimp only
    rw [hendeq, hinst₁]
    exact ⟨hfr₂, hw, hmove, hF₂⟩

private theorem Value.WellFormed.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hfrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Value.WellFormed D Δ Γ Α v allowDead) :
    Value.WellFormed D Δ (Γ.addLive α) Α v allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      (∀ β ∈ Α, β ≠ some α) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      Value.WellFormed D Δ (Γ.addLive α) Α v allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize hΑ hal h
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            exact ⟨ih inner Α allowDead (by simp at hsize; omega) hΑ hal.1 h.1, h.2.1,
              h.2.2.1,
              SharedSubtypeGhost.addLive hD hfresh h.2.2.2.2.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2)
                (h.2.2.2.2.closed _) h.2.2.2.1,
              h.2.2.2.2⟩
        | resLoan res ℓ a₀ γ p c vis b₀ b f ts =>
            obtain ⟨hγ, hb, hab, hc, hcp, hpf, hseq, hhidden, hvis, hp, hf, hs⟩ := h
            obtain ⟨hla, hlγ, hlb₀, hlb, hlc, hlp, hlf, hls⟩ := hal
            refine ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlγ) hγ,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb₀) hb,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hla) hab,
              (ih c _ _ (by simp at hsize; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hlc hc).change_alpha (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcp, hpf, subtypeSequence.addLive hD hfresh hΑ hf hs hlf hls hseq, ?_,
              (fun hv => (((hvis hv).leDead hb).not_live hlb₀).elim), hp, hf, hs⟩
            intro hvis
            obtain ⟨hd, ht, hfc⟩ := hhidden hvis
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlγ) hd,
              HasTypeGhostPol.addLive_pm hD hfresh BC.LftSet.empty_ne hc hlc
                hlp ht,
              ForgettablePol.addLive_pm hD hfresh BC.LftSet.empty_ne hlc hc hfc⟩
        | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
            have hwk := Value.WellFormed.weak h hD
            obtain ⟨ha, hβ, hab, hres, hseq, hcompat, hpin, hp, hf, hs⟩ := h
            obtain ⟨hla₀, hla, hlb₀, hlβ, hlp, hlf₀, hlf, hls⟩ := hal
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hla₀) ha,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlβ) hβ,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hla₀) hab,
              fun hr => BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hla) (hres hr),
              (subtypeSequence.addLive hD hfresh (BC.LftSet.filterLe_ne_fresh hfresh)
                hp hs hlp hls hseq).retarget_alpha (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcompat,
              SubtypeGhostPol.addLive_pm hD hfresh BC.LftSet.empty_ne hf.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hlf)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hlf₀)
                (hf.closed _) hpin,
              hp, hf, hs⟩
        | cyclicResLoan vis ℓ Α_c b₀ b f ts c =>
            obtain ⟨hb, hhidden, hseq, hc, hforget, hf, hs⟩ := h
            obtain ⟨hlb₀, hlb, hlA, hlc, hlf, hls⟩ := hal
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb₀) hb,
              fun hv => BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb)
              (hhidden hv),
              subtypeSequence.addLive hD hfresh hΑ hf hs hlf hls hseq,
              ih c Α_c _ (by simp at hsize; omega)
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hlA γ hγ)) hlc hc,
              ForgettablePol.addLive_pm hD hfresh BC.LftSet.empty_ne hlc hc hforget, hf, hs⟩
        | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
            have hwk := Value.WellFormed.weak h hD
            obtain ⟨hβ, hcov, hcompat, hpin, hseq, hf, hp, hs⟩ := h
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) hβ,
              (CyclicCover.addLive hfresh
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.2.1 γ hγ)) hcov).retarget
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcompat,
              SubtypeGhostPol.addLive_pm hD hfresh BC.LftSet.empty_ne hf.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (hf.closed _) hpin,
              (subtypeSequence.addLive hD hfresh (BC.LftSet.filterLe_ne_fresh hfresh)
                hp hs hal.2.2.2.2.2.1 hal.2.2.2.2.2.2 hseq).retarget_alpha
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hf, hp, hs⟩
        | activatedResLoan γ p c β f inner =>
            have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan β f) :=
              avl_mutLoan hal.2.1 hal.2.2.2.2.2
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
              h.2.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.2.1,
              HasTypeGhostPol.addLive_pm hD hfresh hΑ h.2.2.1 hal.2.2.1
                hmlLive h.2.2.2⟩
        | activatedResBorrow γ p β f inner =>
            have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f p) :=
              avl_mutBorrow hal.2.1 hal.2.2.2.2 hal.2.2.2.1
            exact ⟨h.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.1,
              HasTypeGhostPol.addLive_pm hD hfresh hΑ h.2.1 hal.2.2.1
                hmbLive h.2.2⟩
        | lit => trivial
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozenInner, hwfτ⟩ := h
            simp only [Value.AllValidLifetimes] at hal
            refine ⟨τ, hlookup,
              ih v Α _ (by simp_all; omega) hΑ hal hwfInner,
              ?_,
              hfrozenInner.mono (by
                intro β hβ
                exact hβ),
              hwfτ.1,
              fun hconstraint =>
                Forgettable.addLive hD hfresh BC.LftSet.empty_ne hal hwfInner
                  (hwfτ.2 hconstraint)⟩
            exact SubtypeGhost.addLive hD hfresh
              hΑ
              (Value.WellFormed.toBC hwfInner)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                (toBC_allLive (hwfInner.weak hD) hal rfl))
              (BC.Value.AllFrozen.not_mem_lifetimes hfresh
                (hfrozen hlookup)) (hwfInner.weak hD).toBC_closed
              htype
        | tuple vs =>
            exact Values.WellFormed.of_get (fun i hi =>
              ih vs[i] Α _ (by
                have hlt := Value.getElem_size_lt vs i hi
                omega) hΑ
                (Values.AllValidLifetimes.get hal i hi)
                (Values.WellFormed.get h i hi))
        | adt T n? cns αs τs vs =>
            simp only [Value.WellFormed] at h ⊢
            have hfieldsLive : ∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ :=
              fun i hi => hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hn, hrest⟩, hvs, hwfA⟩ := h
            refine ⟨⟨T_d, hd, hshape, hα, hτ, hn, ?_⟩,
              Values.WellFormed.of_get (fun i hi => ?_), hwfA⟩
            · intro τf hτf
              obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
              refine ⟨hlen, hcompat, fun hc k hk hk' => ?_⟩
              have hsubk := htype hc k hk hk'
              cases αs with
              | none => simp [hc] at hshape
              | some lfts =>
                  have hadtLive :
                      α ∉ (BC.Value.adt T (lfts.map BC.LftVar.ofOpt) τs).lifetimes :=
                    BC.Value.not_mem_adt_lifetimes_of_get
                      (fun β hβ heq => by
                        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hβ
                        have ha' : a = some α := by
                          simpa only [BC.LftVar.ofOpt_eq_some_free] using heq
                        exact BC.LftLiveOpt.ne_fresh hfresh (hal.1 a ha) ha')
                      (fun i hi => BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                        (hal.2.1 τs[i] (List.getElem_mem hi)))
                  have hfieldsEq : T_d.fieldTypes n? lfts τs = τf := by
                    simpa only [Option.getD_some] using hτf
                  exact SubtypeGhostPol.addLive_pm hD hfresh
                    hΑ
                    (Value.WellFormed.toBC (Values.WellFormed.get hvs k hk))
                    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                      (toBC_allLive ((Values.WellFormed.get hvs k hk).weak hD)
                        (hfieldsLive k hk) rfl))
                    (BC.Value.not_mem_fieldTypes_lifetimes hfieldsEq hadtLive k hk')
                    ((Values.WellFormed.get hvs k hk).weak hD).toBC_closed hsubk
            · refine ih vs[i] Α _ ?_ hΑ
                (hfieldsLive i hi)
                (Values.WellFormed.get hvs i hi)
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
        | mutLoan vis ℓ α₀ β τ_f τs =>
            /- The new well-formedness conjunct is the implication
               `vis = false → dead(β)`; re-abstract it and transport its
               conclusion, exactly as for a dead borrow's lifetime. -/
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
              fun hvis => BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) (h.2.1 hvis),
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.1 h.2.2.2.2 hal.2.2.1
                hal.2.2.2 h.2.2.1,
              h.2.2.2.1, h.2.2.2.2⟩
        | mutBorrow ℓ α₀ β τ_p_0 τ_p v =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) h.1,
              h.2.1,
              SubtypeGhost.addLive hD hfresh BC.LftSet.empty_ne h.2.2.2.2.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                (h.2.2.2.2.closed _) h.2.2.1,
              (ih v _ _ (by simp_all; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hal.2.2.2.2 h.2.2.2.1).change_alpha
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              h.2.2.2.2⟩
        | deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c =>
            exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              h.2.2.1, h.2.2.2.1,
              SubtypeGhost.addLive hD hfresh BC.LftSet.empty_ne h.2.2.1.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (h.2.2.1.closed _) h.2.2.2.2.1,
              SharedSubtypeCore.addLive hD hfresh
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2)
                h.2.2.2.2.2.1,
              h.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c β τ_f τs =>
            exact ⟨fun hvis => BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) (h.1 hvis),
              CyclicCover.addLive hfresh
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.1 γ hγ)) h.2.1,
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.1 h.2.2.2.2 hal.2.2.1
                hal.2.2.2 h.2.2.1,
              h.2.2.2.1, h.2.2.2.2⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              HasTypeGhostPol.addLive_pm hD hfresh BC.LftSet.empty_ne h.2.2.2.1 hal.2.2.2.2.2.2
                hal.2.2.2.2.2.1 h.2.2.1,
              ih v Α_c _ (by simp_all; omega)
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.1 γ hγ)) hal.2.2.2.2.2.2
                h.2.2.2.1,
              h.2.2.2.2.1, h.2.2.2.2.2.1,
              SubtypeGhost.addLive hD hfresh BC.LftSet.empty_ne h.2.2.2.2.1.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                (h.2.2.2.2.1.closed _) h.2.2.2.2.2.2.1,
              SharedSubtypeCore.addLive hD hfresh
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
                h.2.2.2.2.2.2.2.1,
              h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ β v τ_f τs =>
            have hty := h.2.2.1
            have hτ_v := toBC_allLive (h.1.weak hD) hal.2.2.1 rfl
            have hsub' : HasTypeGhostPol D Δ ((Γ.addLive α).kill (some α₀)) (.pm (Γ.addLive α)) Α v τ_f := by
              have hgh := LftCtx.ghosts_kill_addLive hfresh
                (BC.LftLiveOpt.ne_fresh (β := some α₀) hfresh hal.1)
              show SubtypeMixed D Δ _
                ((Γ.addLive α).kill (some α₀)).ghosts (.pm (Γ.addLive α)) Α v.toBC τ_f
              rw [hgh]
              exact SubtypeMixed.addLive_lft_pm_prot hD hty
                (show ((Γ.addLive α).kill (some α₀)).toLftCtx
                    = (Γ.kill (some α₀)).toLftCtx.addLive α from
                  BC.LftCtx.addLive_kill (β := some α₀) hfresh
                    (BC.LftLiveOpt.ne_fresh hfresh hal.1)) rfl
                (BC.LftCtx.fresh_not_mem_lifetimes (BC.LftCtx.fresh_kill hfresh))
                (BC.LftCtx.fresh_not_mem_lifetimes hfresh)
                (fun hm => LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh
                  (Finset.mem_inter.mp hm).1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ_v)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.LftSet.not_mem_lifetimes_of_ne hΑ) (Value.WellFormed.toBC h.1)
                (h.1.weak hD).toBC_closed
            exact ⟨ih v Α _ (by simp_all; omega) hΑ hal.2.2.1 h.1,
              BC.LftLe.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              hsub',
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.2.2.1 h.2.2.2.2.2.2 hal.2.2.2.1
                hal.2.2.2.2 h.2.2.2.1,
              ForgettablePol.addLive_pm hD hfresh BC.LftSet.empty_ne hal.2.2.1 h.1
                h.2.2.2.2.1,
              h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | fakeMutLoan β v =>
            exact ih v Α _ (by simp_all; omega) hΑ hal.2 h
        | shrLoan vis ℓ β v =>
            /- A shared loan is where the index grows, and it grows by the
               loan's own lifetime, which is live in `Γ` and so distinct from
               the fresh `α`. -/
            have hne := BC.LftLiveOpt.ne_fresh hfresh hal.1
            have hsz : sizeOf v < n := by simp_all; omega
            cases vis with
            | true =>
                refine ⟨fun hvis => absurd hvis (by simp), ?_⟩
                refine ih v (insert β Α) _ hsz ?_ hal.2 h.2
                intro δ hδ
                rcases Finset.mem_insert.mp hδ with rfl | hδ'
                · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hne
                · exact hΑ δ hδ'
            | false =>
                refine ⟨fun _ => ?_, ih v Α _ hsz hΑ hal.2 h.2⟩
                rcases h.1 rfl with hdead | ⟨γ, hγ, hle, hnd⟩
                · exact Or.inl ⟨hdead.1,
                    BC.LftDead.addLive_of_ne hfresh hne hdead.2⟩
                · exact Or.inr ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle,
                    fun hd => hnd ((BC.Ctx.Le.addLive_rev α).lftDead hd)⟩
        | shrBorrow ℓ α₀ τ₀ β τ =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.2.1) h.1,
              SharedSubtypeGhostPol.addLive_prot hD hfresh hfresh h.2.2.1.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                  hal.2.2.2) (h.2.2.1.closed _) h.2.1,
              h.2.2.1, h.2.2.2⟩
        | deadShrBorrow β τ₀ τ =>
            exact ⟨BC.LftDead.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1, h.2.1,
              SharedSubtypeGhostPol.addLive_prot hD hfresh hfresh h.2.2.2.toL
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2)
                (h.2.2.2.closed _) h.2.2.1,
              h.2.2.2⟩
        | box v =>
            exact ih v Α _ (by simp_all; omega) hΑ hal h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ⟨ForgettablePol.addLive_pm hD hfresh hΑ hal h.2.2.1 h.1,
                  h.2.1, ih v Α _ (by simp_all; omega) hΑ hal h.2.2.1,
                  h.2.2.2⟩
        | fnPtr f τs τ_fn τ_fn_0 => exact Value.WellFormed.fnPtr_addLive hD hfresh hal h
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hΑ hal h

/-- **Dropping a mutable loan on the source of a shared subtyping.**

`SharedSubtype-MutableLoan-Right` makes the payload a shared subtype of the loan.
The accepted core transRule composes that derivation with the supplied view. -/
private theorem SharedSubtypeMixed.mutLoan_source_drop {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity} {α : Option Lifetime} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan ↑α τ) τ') :
    SharedSubtypeMixed D Δ Γ G ε τ τ' :=
  .transRule (.mutLoanRight rfl rfl (.refl rfl)) h

/-! ### Normalizing the existential witnesses of the reserved views

The rules `SharedSubtype-ReservedLoan`, `SharedSubtype-ReservedBorrow` and
`SharedSubtype-CyclicReservedLoan` choose BC witnesses (lifetimes and types) that
may mention the lifetime `α` about to be revived. They are normalized by
`killOutside Ξ`, where `Ξ` keeps the lifetimes live in the two contexts except
`α`: the normalization is the identity on the endpoints, and erases `α`. -/

/-- A finite normalization context, excluding the lifetime being revived. -/
private def BC.LftCtx.without (S : Finset Lifetime) (α : Lifetime) : BC.LftCtx :=
  { live := S.erase α
    frozen := ∅
    constraints := ∅
    frozenLive := by simp
    liveValid := by simp }

private theorem BC.LftCtx.live_without {S : Finset Lifetime} {α β : Lifetime} :
    BC.LftLive (BC.LftCtx.without S α) β ↔ β ∈ S ∧ β ≠ α := by
  simp [BorrowCheck.BC.LftLive, BC.LftCtx.without, and_comm]

private theorem BC.LftCtx.fresh_without (S : Finset Lifetime) (α : Lifetime) :
    (BC.LftCtx.without S α).fresh α :=
  ⟨by simp [BC.LftCtx.without], by simp [BC.LftCtx.without],
    by simp [BC.LftCtx.without]⟩

private structure FreshSupport (Γ Ξ : BC.LftCtx) (α : Lifetime) : Prop where
  sourceFresh : Γ.fresh α
  targetFresh : Ξ.fresh α
  live : Γ.live ⊆ Ξ.live

/-- The erasure of a fresh support is an `EndCtx` of the typing context (whose
    live lifetimes are live in the machine context). -/
private theorem FreshSupport.ghostEndCtx {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {α : Lifetime}
    (h : FreshSupport Γ Ξ α) : BC.EndCtx Γ.killGhosts Γ.killGhosts Ξ :=
  (SharedEndCtx.of_liveSubset fun x hx => h.live (by
    by_contra hn
    exact BC.LftDead.some_iff.mp ((LftCtx.le_killGhosts Γ).2 x hn) hx)).endCtx

/-- A fresh support of a machine context is one of its typing context. -/
private theorem FreshSupport.killGhosts {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {α : Lifetime}
    (h : FreshSupport Γ Ξ α) : FreshSupport Γ.killGhosts Ξ α :=
  ⟨⟨fun hm => h.sourceFresh.1 (Finset.mem_filter.mp hm).1,
      fun hm => h.sourceFresh.2.1 (Finset.mem_filter.mp hm).1,
      fun c hc => h.sourceFresh.2.2 c (Finset.mem_filter.mp hc).1⟩,
    h.targetFresh, fun _ hx => h.live (Finset.mem_filter.mp hx).1⟩

private theorem BC.LftDead.addLive_killOpt {Γ Ξ : BC.LftCtx} {α : Lifetime}
    {β : Option Lifetime} (hfresh : FreshSupport Γ Ξ α) (h : BC.LftDead Γ β) :
    BC.LftDead (Γ.addLive α) (Ξ.endLft β) := by
  rcases β with _ | β
  · rw [show Ξ.endLft none = none from ite_self none]
    exact .empty
  · by_cases hkeep : BC.LftLive Ξ β
    · rw [show Ξ.endLft (some β) = some β from
        if_neg (fun hd => BC.LftDead.some_iff.mp hd hkeep)]
      exact BC.LftDead.addLive_of_ne hfresh.sourceFresh
        (fun heq => hfresh.targetFresh.1 (Option.some.inj heq ▸ hkeep)) h
    · rw [show Ξ.endLft (some β) = none from
        if_pos (BC.LftDead.some_iff.mpr hkeep)]
      exact .empty

private theorem BC.LftLe.addLive_killOpt {Γ Ξ : BC.LftCtx} {α : Lifetime}
    {β γ : Option Lifetime} (hfresh : FreshSupport Γ Ξ α) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) (Ξ.endLft β) (Ξ.endLft γ) := by
  induction h with
  | refl heq => exact .refl (congrArg (Ξ.endLft) heq)
  | assum hc =>
      have hs : BC.LftLive Ξ _ := hfresh.live (Γ.liveValid _ hc).1
      have hl : BC.LftLive Ξ _ := hfresh.live (Γ.liveValid _ hc).2
      rw [show Ξ.endLft (some _) = some _ from
          if_neg (fun hd => BC.LftDead.some_iff.mp hd hs),
        show Ξ.endLft (some _) = some _ from
          if_neg (fun hd => BC.LftDead.some_iff.mp hd hl)]
      exact .assum hc
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (BC.LftDead.addLive_killOpt hfresh hd)

/-- Reviving a fresh lifetime after erasing it, as a lifetime morphism. -/
private theorem BC.addLive_morphism {Γ Ξ : BC.LftCtx} {α : Lifetime}
    (hfresh : FreshSupport Γ Ξ α) :
    FrozenForget.LftMorphism (FrozenForget.killOptFree Ξ) Γ (Γ.addLive α) where
  empty := ite_self none
  le := fun h => BC.LftLe.addLive_killOpt hfresh h
  dead := fun h => BC.LftDead.addLive_killOpt hfresh h

private theorem FreshSupport.twoContexts {Γ Γ' : BC.LftCtx} {α : Lifetime}
    (hΓ : Γ.fresh α) (hΓ' : Γ'.fresh α) :
    FreshSupport Γ (BC.LftCtx.without (Γ.live ∪ Γ'.live) α) α ∧
      ∀ {x}, BC.LftLive Γ' x → BC.LftLive (BC.LftCtx.without (Γ.live ∪ Γ'.live) α) x :=
  ⟨⟨hΓ, BC.LftCtx.fresh_without _ α, fun _ hx =>
      BC.LftCtx.live_without.mpr ⟨Finset.mem_union_left _ hx, fun heq => hΓ.1 (heq ▸ hx)⟩⟩,
    fun {_} hx => BC.LftCtx.live_without.mpr
      ⟨Finset.mem_union_right _ hx, fun heq => hΓ'.1 (heq ▸ hx)⟩⟩

private theorem FreshSupport.threeContexts {Γ_b Γ Γ' : BC.LftCtx} {α : Lifetime}
    (hΓb : Γ_b.fresh α) (hΓ : Γ.fresh α) (hΓ' : Γ'.fresh α) :
    FreshSupport Γ (BC.LftCtx.without (Γ_b.live ∪ Γ.live ∪ Γ'.live) α) α ∧
      FreshSupport Γ_b (BC.LftCtx.without (Γ_b.live ∪ Γ.live ∪ Γ'.live) α) α ∧
      ∀ {x}, BC.LftLive Γ' x → BC.LftLive (BC.LftCtx.without (Γ_b.live ∪ Γ.live ∪ Γ'.live) α) x :=
  ⟨⟨hΓ, BC.LftCtx.fresh_without _ α, fun _ hx =>
      BC.LftCtx.live_without.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx), fun heq => hΓ.1 (heq ▸ hx)⟩⟩,
    ⟨hΓb, BC.LftCtx.fresh_without _ α, fun _ hx =>
      BC.LftCtx.live_without.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx), fun heq => hΓb.1 (heq ▸ hx)⟩⟩,
    fun {_} hx => BC.LftCtx.live_without.mpr
      ⟨Finset.mem_union_right _ hx, fun heq => hΓ'.1 (heq ▸ hx)⟩⟩

/-- The `killOutside` image of a well-formed type is well formed. -/
private theorem BC.Value.wellFormed_killOutside' {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {τ : BC.Value} (hwf : τ.WellFormed D Δ) :
    (τ.killOutside Ξ).WellFormed D Δ := by
  rw [BC.Value.killOutside_eq_mapOptLifetimesNoLayout]
  exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ hwf

/-- A mixed shared subtyping, moved onto the erased types and the revived context: the
    machine triple is the revival morphism of `Γ`, the typing triple that of `Γ^ghost`. -/
private theorem SharedSubtypeMixed.addLive_killRel {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ξ : BC.LftCtx} {α : Lifetime} {a b a' b' : BC.Value}
    (hD : D.WellFormed) (hfresh : FreshSupport Γ.toLftCtx Ξ α)
    (h : SharedSubtypeGhost D Δ Γ a b)
    (hwa : a.WellFormed D Δ.toBC) (hwb : b.WellFormed D Δ.toBC)
    (hwa' : a'.WellFormed D Δ.toBC) (hwb' : b'.WellFormed D Δ.toBC)
    (hra : BC.KillRel Ξ a a') (hrb : BC.KillRel Ξ b b') :
    SharedSubtypeGhost D Δ (Γ.addLive α) a' b' :=
  h.endLifetimesRec hD (BC.addLive_morphism hfresh).endCtx
    (BC.MixedEndAux.endCtx_weaken (BC.Ctx.Le.refl _)
      (LftCtx.killGhosts_addLive_le hfresh.sourceFresh)
      (BC.addLive_morphism (FreshSupport.killGhosts (Γ := Γ) hfresh)).endCtx)
    hwa.toL
    (FrozenForget.killRel_endLifetimesRec hD hwa.toL hwa'.toL hra hwa.closed hwa'.closed)
    (FrozenForget.killRel_endLifetimesRec hD hwb.toL hwb'.toL hrb hwb.closed hwb'.closed)
    hwa.closed hwb.closed

/-- `SharedSubtypeMixed.addLive_killRel` for a view read at `±Γ_b` (RC-18): the witnesses are
    first normalized by the ending `Ξ` in `Γ`, the protection context fixed (it keeps the live
    lifetimes of `Γ` and `Γ_b`), then `α`, which no longer occurs, is revived in both contexts. -/
private theorem SharedSubtypeMixed.addLive_killRel_pm {Δ : TyVarCtx} {Γ Γ_b : LLBCA.LftCtx}
    {Ξ : BC.LftCtx} {α : Lifetime} {a b a' b' : BC.Value}
    (hD : D.WellFormed) (hfresh : FreshSupport Γ.toLftCtx Ξ α)
    (hfreshb : FreshSupport Γ_b.toLftCtx Ξ α)
    (h : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) a b)
    (hwa : a.WellFormed D Δ.toBC) (hwb : b.WellFormed D Δ.toBC)
    (hwa' : a'.WellFormed D Δ.toBC) (hwb' : b'.WellFormed D Δ.toBC)
    (hra : BC.KillRel Ξ a a') (hrb : BC.KillRel Ξ b b') :
    SharedSubtypeGhostPol D Δ (Γ.addLive α) (.pm (Γ_b.addLive α)) a' b' := by
  have e₀ := FrozenForget.killRel_endLifetimesRec hD hwa.toL hwa'.toL hra hwa.closed hwa'.closed
  have e₁ := FrozenForget.killRel_endLifetimesRec hD hwb.toL hwb'.toL hrb hwb.closed hwb'.closed
  have hE : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) a' b' :=
    BC.MixedEndAux.sharedMixed_endTransportPol hD (Polarity.endLft_fix Γ_b)
      (Polarity.endQ_fix Γ_b) (Polarity.endProt_fix hD Δ.toBC Γ_b) (ε := .pm Γ_b)
      (ε' := .pm Γ_b) ⟨rfl, rfl⟩ h hwa.toL hwb.toL hwa.closed hwb.closed
      (SharedEndCtx.of_liveSubset hfresh.live).endCtx
      (BC.MixedEndAux.EndLeaf.of_ctx (SharedEndCtx.of_liveSubset hfresh.live).endCtx subset_rfl)
      ⟨hfreshb.live, subset_refl _⟩ e₀ e₁
  exact SharedSubtypeMixed.addLive_lft_pm_prot hD hE rfl rfl
    (BC.LftCtx.fresh_not_mem_lifetimes hfresh.sourceFresh)
    (BC.LftCtx.fresh_not_mem_lifetimes hfreshb.sourceFresh)
    (LftCtx.fresh_not_mem_ghosts (Γ := Γ) hfresh.sourceFresh)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh.targetFresh e₀.allValid_right)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh.targetFresh e₁.allValid_right)
    hwa'.toL hwa'.closed

/-- A valid type and its `killOutside` image (the type itself) are mixed shared subtypes of
    each other. -/
private theorem SharedSubtypeMixed.killOutside_both {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Γ₀ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {τ : BC.Value} (hv : BC.Value.AllValidLifetimes Ξ τ) :
    SharedSubtypeMixed D Δ Γ₀ G ε τ (τ.killOutside Ξ) ∧
      SharedSubtypeMixed D Δ Γ₀ G ε (τ.killOutside Ξ) τ := by
  rw [BC.Value.killOutside_eq_of_valid hv]
  exact ⟨.refl rfl, .refl rfl⟩

private theorem SharedSubtypeVTP.addLiveAux {Δ : TyVarCtx}
    {Γ_b Γ : LLBCA.LftCtx} {Γ' : BC.LftCtx} {Γwf : LLBCA.LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool} {α : Lifetime} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hfreshb : Γ_b.fresh α)
    (hfreshΓ : Γ.fresh α) (hfreshΓ' : Γ'.fresh α)
    (hw : v.WellFormed D Δ Γwf Αwf allowDead)
    (hv : Value.AllValidLifetimes Γ' v)
    (hτ : BC.Value.AllValidLifetimes Γ' τ) (hτc : τ.Closed)
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    SharedSubtypeVTP (Γ_b.addLive α) D Δ (Γ.addLive α) v τ := by
  induction hmeasure : (sizeOf v, sizeOf τ)
      using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
      generalizing Γ Γ' Γwf Αwf allowDead v τ
  rename_i rank ih
  have recurse : ∀ {Γ₀ : LLBCA.LftCtx} {Γ₁ : BC.LftCtx} {Γw : LLBCA.LftCtx} {Αw : BC.LftSet} {ad : Bool}
      {w : Value} {σ : BC.Value},
      Γ₀.fresh α → Γ₁.fresh α → w.WellFormed D Δ Γw Αw ad →
      w.AllValidLifetimes Γ₁ → BC.Value.AllValidLifetimes Γ₁ σ → σ.Closed →
      SharedSubtypeVTP Γ_b D Δ Γ₀ w σ →
      Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
        (sizeOf w, sizeOf σ) (sizeOf v, sizeOf τ) →
      SharedSubtypeVTP (Γ_b.addLive α) D Δ (Γ₀.addLive α) w σ := by
    intro Γ₀ Γ₁ Γw Αw ad w σ hf₀ hf₁ hw hl ht hc hs hlt
    exact ih _ (hmeasure ▸ hlt) hf₀ hf₁ hw hl ht hc hs rfl
  have hwv := hw.weak hD
  cases h with
  | @resLoanDeadRight Γ₀ v₀ τ₀ p c f a b ht hd hp hf hi =>
      subst ht
      have hτ_u := hτ
      avl_simp at hτ_u
      refine .resLoanDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hd) hp hf ?_
      exact recurse hfreshΓ hfreshΓ' hw hv (avl_mutLoan hτ_u.2.1 hτ_u.2.2.2.2)
        (closed_mutLoan hτc.2.2.2.2) hi (by
        apply Prod.Lex.right
        cases a with
        | none => simp; omega
        | some a => simp; omega)
  | @resBorrowRight Γ₀ v₀ τ₀ p f a b ht hi =>
      subst ht
      have hτ_u := hτ
      avl_simp at hτ_u
      refine .resBorrowRight rfl ?_
      exact recurse hfreshΓ hfreshΓ' hw hv (avl_mutBorrow hτ_u.2.1 hτ_u.2.2.2 hτ_u.2.2.1)
        (closed_mutBorrow hτc.2.2.2 hτc.2.1) hi (by
        apply Prod.Lex.right
        cases a with
        | none => simp; omega
        | some a => simp; omega)
  | @resLoan _ _ v_c _ τ_p τ'_p τ'_c τ_f τ_view τs res vis ℓ a₀ b₀ a a' b b'
      he ha hb hp hc hm hs =>
      subst he
      obtain ⟨hla, -, hlb₀, -, hlc, -, hlf, hls⟩ := hv
      obtain ⟨-, hcp, hpf, hwp, hwf, hws⟩ := hwv
      have hwc := hw.2.2.2.1
      let Ξ := BC.LftCtx.without (Γ_b.live ∪ Γ.live ∪ Γ'.live) α
      obtain ⟨hctx, hctxb, hlive⟩ := FreshSupport.threeContexts hfreshb hfreshΓ hfreshΓ'
      have hview : BC.Value.WellFormed D Δ.toBC τ_view ∧ BC.Compat D τ_f τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hwf, .refl rfl⟩
        · exact hws τ_view hm
      have hviewLive : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hlf
        · exact hls τ_view hm
      have hviewLiveΞ : BC.Value.AllValidLifetimes Ξ τ_view :=
        hviewLive.mono (fun _ hl => hlive hl)
      have hτLiveΞ : BC.Value.AllValidLifetimes Ξ τ := hτ.mono (fun _ hl => hlive hl)
      have hcCompat : BC.Compat D v_c.toBC τ'_c := hc.toCompat hD hwc
      have hwp' : BC.Value.WellFormed D Δ.toBC τ'_p := hp.wf_fwd hD hwp
      have hwc' : BC.Value.WellFormed D Δ.toBC τ'_c := hcCompat.wf_fwd hD (hwc.weak hD).toBCWF
      have hsynL : BC.Value.WellFormedL D Δ.toBC (.resLoan a' τ'_p τ'_c b' τ_view) :=
        BC.Value.WellFormedL.resLoan_iff.mpr ⟨hp.symm.trans (hcp.symm.trans hcCompat),
          hp.symm.trans (hpf.trans hview.2), hwp'.toL, hwc'.toL, hview.1.toL⟩
      have hτwf : BC.Value.WellFormed D Δ.toBC τ :=
        ((hs.pkill.wellFormedL_iff hD).mp hsynL).toWF hτc
      have hsyn := hs.pkill.wf_bwd hD hτwf
      have hs₁ := SharedSubtypeMixed.addLive_killRel_pm hD hctx hctxb hs hsyn hτwf
        (BC.Value.wellFormed_killOutside' (Ξ := Ξ) hD hsyn)
        (BC.Value.wellFormed_killOutside' (Ξ := Ξ) hD hτwf)
        (BC.KillRel.killOutside Ξ _) (BC.KillRel.killOutside Ξ τ)
      replace hs₁ : SharedSubtypeGhostPol D Δ (Γ.addLive α) (.pm (Γ_b.addLive α))
          (.resLoan (Ξ.endLft a') (τ'_p.killOutside Ξ) (τ'_c.killOutside Ξ) (Ξ.endLft b')
            (τ_view.killOutside Ξ)) (τ.killOutside Ξ) := by
        simpa only [BC.Value.killOutside, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftCtx.killOpt_ofOpt] using hs₁
      have hview₂ := SharedSubtypeMixed.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) (G := Γ.ghosts) (ε := .pm (Γ_b.addLive α)) hviewLiveΞ
      have hτ₂ := SharedSubtypeMixed.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) (G := Γ.ghosts) (ε := .pm (Γ_b.addLive α)) hτLiveΞ
      have hs' := SharedSubtypeMixed.transRule (SharedSubtypeMixed.transRule
        (SharedSubtypeMixed.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
          hview₂.1) hs₁) hτ₂.2
      have hlcΞ : v_c.AllValidLifetimes Ξ :=
        Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hlc
      have hkc' := BC.Value.wellFormed_killOutside' (Ξ := Ξ) hD hwc'
      have hcEnd := FrozenForget.killRel_endLifetimesRec hD hwc'.toL hkc'.toL
        (BC.KillRel.killOutside Ξ τ'_c) hwc'.closed hkc'.closed
      have hcNormalized := SharedSubtypeVTP.endLifetimesCtxRec hD
        hctx.live hctx.ghostEndCtx hctxb.live hc hwc.bcWellFormed hwc hwc'
        (Value.EndLifetimes.refl_of_valid (hwc.weak hD) hlcΞ) hcEnd hlcΞ
      have hc' := recurse hfreshΓ hctx.targetFresh hwc hlcΞ hcEnd.allValid_right hkc'.closed
        hcNormalized (by apply Prod.Lex.left; simp; omega)
      have ha₀ : Ξ.endLft (some a₀) = some a₀ := BC.LftCtx.endLft_eq_self (hlive hla)
      have hb₀ : Ξ.endLft (some b₀) = some b₀ := BC.LftCtx.endLft_eq_self (hlive hlb₀)
      refine .resLoan (α' := Ξ.endLft a') (β' := Ξ.endLft b') rfl ?_ ?_ ?_ hc' hm hs'
      · have he := BC.LftLe.addLive_killOpt hctx ha
        rwa [ha₀] at he
      · have he := BC.LftLe.addLive_killOpt hctx hb
        rwa [hb₀] at he
      · exact hp.trans ((BC.KillRel.killOutside Ξ τ'_p).toCompat hwp'.toL
          (BC.Value.wellFormed_killOutside' hD hwp').toL hwp'.closed
          (BC.Value.wellFormed_killOutside' hD hwp').closed)
  | @resBorrow _ _ _ τ_p τ_f_0 τ_f τ'_f τ_view τs res ℓ a₀ a b₀ a' b b'
      he ha hb hm hf hs =>
      subst he
      let Ξ := BC.LftCtx.without (Γ_b.live ∪ Γ.live ∪ Γ'.live) α
      obtain ⟨hctx, hctxb, hlive⟩ := FreshSupport.threeContexts hfreshb hfreshΓ hfreshΓ'
      have hview : BC.Value.WellFormed D Δ.toBC τ_view ∧ BC.Compat D τ_p τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hwv.2.1, .refl rfl⟩
        · exact hwv.2.2.2.2.2 τ_view hm
      have hviewLive : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hv.2.2.2.2.1
        · exact hv.2.2.2.2.2.2.2 τ_view hm
      have hviewLiveΞ : BC.Value.AllValidLifetimes Ξ τ_view :=
        hviewLive.mono (fun _ hl => hlive hl)
      have hτLiveΞ : BC.Value.AllValidLifetimes Ξ τ := hτ.mono (fun _ hl => hlive hl)
      have hwf₀ : BC.Value.WellFormed D Δ.toBC τ_f_0 := hwv.2.2.2.2.1
      have hwf' : BC.Value.WellFormed D Δ.toBC τ'_f := hf.pkill.wf_bwd hD hwf₀
      have hff' : BC.Compat D τ_f τ'_f :=
        BC.Compat.ofShapeRec hwv.2.2.1.toL hwf'.toL hwv.2.2.1.closed hwf'.closed
          (hwv.2.2.2.1.toShape.trans hf.pkill.toShape.symm)
      have hsynL : BC.Value.WellFormedL D Δ.toBC (.resBorrow a' τ_view b' τ'_f) :=
        BC.Value.WellFormedL.resBorrow_iff.mpr
          ⟨hview.2.symm.trans (hwv.1.trans hff'), hview.1.toL, hwf'.toL⟩
      have hτwf : BC.Value.WellFormed D Δ.toBC τ :=
        ((hs.pkill.wellFormedL_iff hD).mp hsynL).toWF hτc
      have hsyn := hs.pkill.wf_bwd hD hτwf
      have hs₁ := SharedSubtypeMixed.addLive_killRel_pm hD hctx hctxb hs hsyn hτwf
        (BC.Value.wellFormed_killOutside' (Ξ := Ξ) hD hsyn)
        (BC.Value.wellFormed_killOutside' (Ξ := Ξ) hD hτwf)
        (BC.KillRel.killOutside Ξ _) (BC.KillRel.killOutside Ξ τ)
      replace hs₁ : SharedSubtypeGhostPol D Δ (Γ.addLive α) (.pm (Γ_b.addLive α))
          (.resBorrow (Ξ.endLft a') (τ_view.killOutside Ξ) (Ξ.endLft b')
            (τ'_f.killOutside Ξ)) (τ.killOutside Ξ) := by
        simpa only [BC.Value.killOutside, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftCtx.killOpt_ofOpt] using hs₁
      have hview₂ := SharedSubtypeMixed.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) (G := Γ.ghosts) (ε := .pm (Γ_b.addLive α)) hviewLiveΞ
      have hτ₂ := SharedSubtypeMixed.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) (G := Γ.ghosts) (ε := .pm (Γ_b.addLive α)) hτLiveΞ
      have hs' := SharedSubtypeMixed.transRule (SharedSubtypeMixed.transRule
        (SharedSubtypeMixed.resBorrow rfl rfl (.refl rfl) (.refl rfl) hview₂.1 (.refl rfl))
        hs₁) hτ₂.2
      have ha₀ : Ξ.endLft (some a₀) = some a₀ := BC.LftCtx.endLft_eq_self (hlive hv.1)
      have hb₀ : Ξ.endLft (some b₀) = some b₀ := BC.LftCtx.endLft_eq_self (hlive hv.2.2.1)
      refine .resBorrow (α' := Ξ.endLft a') (β' := Ξ.endLft b') rfl ?_ ?_ hm ?_ hs'
      · have he := BC.LftLe.addLive_killOpt hctx ha
        rwa [ha₀] at he
      · have he := BC.LftLe.addLive_killOpt hctx hb
        rwa [hb₀] at he
      · have hkf' := BC.Value.wellFormed_killOutside' (Ξ := Ξ) hD hwf'
        have hkf₀ := BC.Value.wellFormed_killOutside' (Ξ := Ξ) hD hwf₀
        have hf₁ := SharedSubtypeMixed.addLive_killRel_pm hD hctx hctxb hf hwf' hwf₀ hkf' hkf₀
          (BC.KillRel.killOutside Ξ τ'_f) (BC.KillRel.killOutside Ξ τ_f_0)
        exact SharedSubtypeMixed.transRule hf₁ (SharedSubtypeMixed.killOutside_both
          (hv.2.2.2.2.2.1.mono (fun _ hl => hlive hl))).2
  | @cyclicResLoan _ _ v_c _ τ_f τ_view τs vis ℓ Α_c β₀ β₁ β he hle hmem hshared =>
      subst he
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.2.2.1
        · exact hv.2.2.2.2.2 τ_view hmem
      have hwView : BC.Value.WellFormed D Δ.toBC τ_view := (List.forall_mem_cons.mpr
        ⟨hwv.2.1, fun _ hmem => (hwv.2.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some β₀ : Option Lifetime) ≠ some α :=
        BC.LftLiveOpt.ne_fresh (β := some β₀) hfreshΓ' hv.1
      by_cases hγ : β = some α
      · subst hγ
        obtain ⟨δ, -, hdead, hle'⟩ := BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe hle
        have hinner' := SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb
          hwView.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview) (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hwView.closed
          (SharedSubtypeMixed.mutLoan_source_drop hshared)
        exact .cyclicResLoan rfl hle' hmem (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource : α ∉ (BC.Value.mutLoan β τ_view).lifetimes := by
          rcases β with _ | b
          · simpa [BC.Value.lifetimes] using
              BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview
          · have hb : b ≠ α := fun h => hγ (h ▸ rfl)
            simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Ne.symm hb,
              BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .cyclicResLoan rfl (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb (BC.Value.WellFormedL.mutLoan_iff.mpr hwView.toL)
            hsource
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) ⟨by cases β <;> trivial, hwView.closed⟩ hshared)
  | cyclicResBorrow he ht hb hm hf hc =>
      subst he; subst ht
      have hτ_u := hτ
      avl_simp at hτ_u
      have hview := (List.forall_mem_cons.mpr
        ⟨hwv.2.2.2.2.1, fun _ hm => (hwv.2.2.2.2.2 _ hm).1⟩) _ hm
      have hviewLive := (List.forall_mem_cons (p := fun τ => BC.Value.AllValidLifetimes Γ' τ)).mpr
        ⟨hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩ _ hm
      have hwf₀ := (hw.2.2.2.1.pkill.wellFormedL_iff hD).mp hwv.2.1.toL
      have hf' := SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb
        ((hf.pkill.wellFormedL_iff hD).mpr hwf₀)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.1)
        hτc.2.1 hf
      exact .cyclicResBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hb)
        hm hf' (SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb
          hview.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hviewLive)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2) (hview.closed _) hc)
  | activatedResLoan he ht hd hp hc hinner =>
      subst he; subst ht
      have hτ_u := hτ
      avl_simp at hτ_u
      have hwR := hw.2.1
      have hwCL := (BC.Value.WellFormedL.resLoan_iff.mp hwR.toL).2.2.2.1
      exact .activatedResLoan rfl rfl
        (BC.LftDead.addLive_of_ne hfreshΓ (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hd) hp
        (SharedSubtypeGhost.addLive hD hfreshΓ
          hwCL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2.2.1) hwR.closed.2.2.1 hc)
        (recurse hfreshΓ hfreshΓ' hw.2.2.1 hv.2.2.1
          (avl_mutLoan hτ_u.2.1 hτ_u.2.2.2.2) (closed_mutLoan hτc.2.2.2.2) hinner
          (by apply Prod.Lex.left; simp; omega))
  | activatedResBorrow he ht hinner =>
      subst he; subst ht
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .activatedResBorrow rfl rfl
        (recurse hfreshΓ hfreshΓ' hw.2.1 hv.2.2.1
          (avl_mutBorrow hτ_u.2.1 hτ_u.2.2.2 hτ_u.2.2.1) (closed_mutBorrow hτc.2.2.2 hτc.2.1)
          hinner (by apply Prod.Lex.left; simp; omega))
  | activatedResLoanSkip he hinner =>
      subst he
      exact .activatedResLoanSkip rfl
        (recurse hfreshΓ hfreshΓ' hw.2.2.1 hv.2.2.1 hτ hτc hinner
          (by apply Prod.Lex.left; simp; omega))
  | activatedResBorrowSkip he hinner =>
      subst he
      exact .activatedResBorrowSkip rfl
        (recurse hfreshΓ hfreshΓ' hw.2.1 hv.2.2.1 hτ hτc hinner
          (by apply Prod.Lex.left; simp; omega))
  | lit heq hty hs =>
      exact .lit heq hty
        (SharedSubtypeGhost.addLive hD hfreshΓ
          (by simp) (by simp [BC.Value.lifetimes])
          (by simp [BC.Value.lifetimes])
          (by simp [BC.Value.Closed, BC.Value.ClosedIn]) hs)
  | fnPtr heq hτ' hs =>
      subst heq
      obtain ⟨f_d, hf, hlenτ, -, -, -, -, -, -, -, -, hwτs, -⟩ := id hw
      exact .fnPtr rfl hτ' (PinProt.addLive_wf hD ⟨f_d, hf, hlenτ⟩ hwτs hfreshΓ hfreshb
        (fun τ_j hτ_j => BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' (hv.1 τ_j hτ_j))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hs)
  | symbolicElim heq hty hs =>
      refine .symbolicElim heq hty
        (recurse (Γw := Γwf) (Αw := Αwf) (ad := allowDead) hfreshΓ hfreshΓ'
          (by simp [Value.WellFormed]) (by simp [Value.AllValidLifetimes]) (.lit rfl)
          (by simp [BC.Value.Closed, BC.Value.ClosedIn]) hs ?_)
      subst heq
      apply Prod.Lex.left
      simp only [Value.lit.sizeOf_spec]
      subst hty; simp; omega
  | symbolicSubtype heq hty hs =>
      refine .symbolicSubtype heq hty
        (recurse (Γw := Γwf) (Αw := Αwf) (ad := allowDead) hfreshΓ hfreshΓ'
          (by simp [Value.WellFormed]) (by simp [Value.AllValidLifetimes]) (.lit rfl)
          (by simp [BC.Value.Closed, BC.Value.ClosedIn]) hs ?_)
      subst heq
      apply Prod.Lex.left
      simp only [Value.lit.sizeOf_spec]
      subst hty; simp; omega
  | ifThenElseTrue heq hty hs hi =>
      subst heq; subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .ifThenElseTrue rfl rfl
        (recurse hfreshΓ hfreshΓ' hw.1 hv.1 hτ_u.1 hτc.1 hs
          (by apply Prod.Lex.left; simp; omega))
        (SharedSubtypeGhost.addLive hD hfreshΓ hw.2.2.2.2.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2)
          (hw.2.2.2.2.closed _) hi)
  | ifThenElseFalse heq hty hi hs =>
      subst heq; subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .ifThenElseFalse rfl rfl
        (SharedSubtypeGhost.addLive hD hfreshΓ hw.2.2.2.2.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.1)
          (hw.2.2.2.2.closed _) hi)
        (recurse hfreshΓ hfreshΓ' hw.1 hv.1 hτ_u.2 hτc.2 hs
          (by apply Prod.Lex.left; simp; omega))
  | var heq hty hcontains => exact .var heq hty hcontains
  | tuple heq hty hlen hcomponents =>
      subst heq
      subst hty
      rename_i vs τs
      have hτ_u := hτ
      avl_simp at hτ_u
      refine .tuple rfl rfl hlen ?_
      intro i hi
      have hsmall := Values.getElem_sizeOf_lt vs i hi
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw i hi)
        (Values.AllValidLifetimes.get hv i hi)
        (BC.Values.AllValidLifetimes.get hτ_u i (by omega))
        (BC.Values.LC_iff.mp hτc _ (List.getElem_mem (by omega))) (hcomponents i hi)
        (by apply Prod.Lex.left; simp; omega)
  | mutBorrow heq hty hle hc hinner =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      have hwp₀ := (hw.2.2.1.wellFormedL_iff hD).mp hw.2.2.2.2.toL
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hle)
        (SharedSubtypeGhost.addLive hD hfreshΓ ((hc.wellFormedL_iff hD).mpr hwp₀)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.1)
          hτc.2.1 hc)
        (recurse hfreshΓ hfreshΓ' hw.2.2.2.1 hv.2.2.2.2 hτ_u.2.2 hτc.2.2 hinner
          (by apply Prod.Lex.left; simp; omega))
  | adt heq hty hd hα hlenτ hcompat hm hfield hlen hfields =>
      subst heq
      subst hty
      have hτ_u := BC.Value.AllValidLifetimes_adt.mp hτ
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         so it needs no transport to the extended context. Each declared
         field type is live because the target's own arguments are. -/
      refine .adt rfl rfl hd hα hlenτ hcompat hm hfield hlen (fun k hk hk' => ?_)
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.1 k hk)
        (hv.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.TypeDecl.fieldTypes_allLive hD hd
          (fun a ha => BC.LftLiveOptV_ofOpt.mp (hτ_u.1 _ (List.mem_map_of_mem ha))) hτ_u.2 _
          (by rw [hfield]; exact List.getElem_mem hk'))
        (BC.TypeDecl.fieldTypes_closed hD hd (BC.Values.LC_iff.mp hτc.2) _
          (by rw [hfield]; exact List.getElem_mem hk')) (hfields k hk hk')
        (by apply Prod.Lex.left; simp; omega)
  | cons heq hty hlenτ hcompat hlen hfields =>
      subst heq
      subst hty
      have hτ_u := BC.Value.AllValidLifetimes_cons.mp hτ
      /- likewise for `SharedSubtype-Cons`: its header premise is the same
         context-free `BC.Compat`. -/
      refine .cons rfl rfl hlenτ hcompat hlen ?_
      intro k hk
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.1 k hk)
        (hv.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.Values.AllValidLifetimes.get hτ_u k (by omega))
        (BC.Values.LC_iff.mp hτc.2 _ (List.getElem_mem (by omega))) (hfields k hk)
        (by apply Prod.Lex.left; simp; omega)
  | deadMutBorrow heq hty hle hp hc =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .deadMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hle)
        (SharedSubtypeGhost.addLive hD hfreshΓ ((hp.wellFormedL_iff hD).mpr hwv.2.2.2.2.1.toL)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          hτc.2.1 hp)
        (SharedSubtypeCore.addLive hD hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2) hc)
  | cyclicMutBorrow heq hty hle hp hc =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .cyclicMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hle)
        (SharedSubtypeGhost.addLive hD hfreshΓ
          ((hp.wellFormedL_iff hD).mpr hwv.2.2.2.2.2.2.1.toL)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.1)
          hτc.2.1 hp)
        (SharedSubtypeCore.addLive hD hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2) hc)
  | cyclicMutLoan heq hmem hshared =>
      /- `SharedSubtype-CyclicMutableLoan` carries no lower bound on the view's
         lifetime, so — unlike `SharedSubtype-MutableLoan` — the view can simply
         be re-anchored at `∅`, which is dead in every context. -/
      subst heq
      have hwView := (List.forall_mem_cons.mpr
        ⟨hwv.1, fun _ hmem => (hwv.2 _ hmem).1⟩) _ hmem
      rename_i τ_view _
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hv.2.2.1
        · exact hv.2.2.2 _ hmem'
      exact .cyclicMutLoan rfl hmem
        (.mutLoanDeadLeft rfl rfl BC.LftDead.empty
          (SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb
            hwView.toL
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview) (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) (hwView.closed _)
            (SharedSubtypeMixed.mutLoan_source_drop hshared)))
  | shrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hle)
        (SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb hwv.2.1.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2)
          (hwv.2.1.closed _) hshared)
  | deadShrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .deadShrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1) hle)
        (SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb hwv.2.2.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2)
          (hwv.2.2.closed _) hshared)
  | @mutLoan _ _ _ vis ℓ α₀ α₁ β τ_f τ_view τs heq hle hmem hshared =>
      subst heq
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.1
        · exact hv.2.2.2 τ_view hmem
      have hwView : BC.Value.WellFormed D Δ.toBC τ_view := (List.forall_mem_cons.mpr
        ⟨hwv.1, fun _ hmem => (hwv.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftLiveOpt.ne_fresh (β := some α₀) hfreshΓ' hv.1
      by_cases hγ : β = some α
      · subst hγ
        obtain ⟨δ, -, hdead, hle'⟩ := BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe hle
        have hinner' := SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb
          hwView.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview) (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hwView.closed
          (SharedSubtypeMixed.mutLoan_source_drop hshared)
        exact .mutLoan rfl hle' hmem (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource : α ∉ (BC.Value.mutLoan β τ_view).lifetimes := by
          rcases β with _ | b
          · simpa [BC.Value.lifetimes] using
              BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview
          · have hb : b ≠ α := fun h => hγ (h ▸ rfl)
            simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Ne.symm hb,
              BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .mutLoan rfl (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb (BC.Value.WellFormedL.mutLoan_iff.mpr hwView.toL)
            hsource
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) ⟨by cases β <;> trivial, hwView.closed⟩ hshared)
  | @virtualMutLoan _ _ _ α₀ α₁ β v_inner τ_f τ_view τs heq hle hmem hshared =>
      subst heq
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.2.1
        · exact hv.2.2.2.2 τ_view hmem
      have hwView : BC.Value.WellFormed D Δ.toBC τ_view := (List.forall_mem_cons.mpr
        ⟨hwv.2.2.1, fun _ hmem => (hwv.2.2.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftLiveOpt.ne_fresh (β := some α₀) hfreshΓ' hv.1
      by_cases hγ : β = some α
      · subst hγ
        obtain ⟨δ, -, hdead, hle'⟩ := BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe hle
        have hinner' := SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb
          hwView.toL
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview) (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hwView.closed
          (SharedSubtypeMixed.mutLoan_source_drop hshared)
        exact .virtualMutLoan rfl hle' hmem (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource : α ∉ (BC.Value.mutLoan β τ_view).lifetimes := by
          rcases β with _ | b
          · simpa [BC.Value.lifetimes] using
              BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview
          · have hb : b ≠ α := fun h => hγ (h ▸ rfl)
            simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Ne.symm hb,
              BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .virtualMutLoan rfl (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (SharedSubtypeGhostPol.addLive_prot hD hfreshΓ hfreshb (BC.Value.WellFormedL.mutLoan_iff.mpr hwView.toL)
            hsource
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) ⟨by cases β <;> trivial, hwView.closed⟩ hshared)
  | fakeMutLoan heq hty hle hinner =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .fakeMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hv.1) hle)
        (recurse hfreshΓ hfreshΓ' hw hv.2 hτ_u.2 hτc.2 hinner
          (by apply Prod.Lex.left; simp; omega))
  | virtualMutLoanSkip heq hinner =>
      subst heq
      exact .virtualMutLoanSkip rfl
        (recurse hfreshΓ hfreshΓ' hw.1 hv.2.2.1 hτ hτc hinner
          (by apply Prod.Lex.left; simp; omega))
  | fakeMutLoanSkip heq hinner =>
      subst heq
      exact .fakeMutLoanSkip rfl
        (recurse hfreshΓ hfreshΓ' hw hv.2 hτ hτc hinner
          (by apply Prod.Lex.left; simp; omega))
  | shrLoan heq hty hinner =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .shrLoan rfl rfl
        (recurse hfreshΓ hfreshΓ' hw.2 hv.2 hτ_u.2 hτc.2 hinner
          (by apply Prod.Lex.left; simp; omega))
  | box heq hty hinner =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .box rfl rfl (recurse hfreshΓ hfreshΓ' hw hv hτ_u hτc hinner
        (by apply Prod.Lex.left; simp))
  | botBot heq hty hc => exact .botBot heq hty hc
  | botEnter heq hinner =>
      subst heq
      exact .botEnter rfl (recurse hfreshΓ hfreshΓ' hw.2.2.1 hv hτ hτc hinner
        (by apply Prod.Lex.left; simp; omega))
  | bot hty hc => exact .bot hty hc
  | shrLoanLeft heq hinner =>
      subst heq
      exact .shrLoanLeft rfl
        (recurse hfreshΓ hfreshΓ' hw.2 hv.2 hτ hτc hinner
          (by apply Prod.Lex.left; simp; omega))
  | mutLoanRight hty hbody =>
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      have hinner := recurse (BC.LftCtx.fresh_kill hfreshΓ)
        hfreshΓ' hw hv hτ_u.2 hτc.2 hbody (by apply Prod.Lex.right; simp; omega)
      have hbc := BC.LftCtx.addLive_kill hfreshΓ (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ_u.1)
      have heq : (Γ.addLive α).kill _ = (Γ.kill _).addLive α :=
        LftCtx.ext' hbc (by
          change Γ.ghosts ∩ ((Γ.toLftCtx.addLive α).kill _).live =
            Γ.ghosts ∩ (Γ.toLftCtx.kill _).live
          rw [hbc]
          ext x
          simp only [Finset.mem_inter, BC.LftCtx.addLive, Finset.mem_insert]
          constructor
          · rintro ⟨hg, rfl | hx⟩
            · exact absurd (Γ.ghostsLive hg) hfreshΓ.1
            · exact ⟨hg, hx⟩
          · rintro ⟨hg, hx⟩
            exact ⟨hg, Or.inr hx⟩) (by
          change Γ.anchors.filter (fun p => p.1 ∈ ((Γ.toLftCtx.addLive α).kill _).frozen ∧
              p.2 ∈ ((Γ.toLftCtx.addLive α).kill _).frozen) =
            Γ.anchors.filter (fun p => p.1 ∈ (Γ.toLftCtx.kill _).frozen ∧
              p.2 ∈ (Γ.toLftCtx.kill _).frozen)
          rw [hbc]
          rfl)
      rw [← heq] at hinner
      exact .mutLoanRight rfl hinner
  | shrLoanRight hty hinner =>
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .shrLoanRight rfl
        (recurse hfreshΓ hfreshΓ' hw hv hτ_u.2 hτc.2 hinner
          (by apply Prod.Lex.right; simp; omega))
private theorem SharedSubtypeVT.addLive {Δ : TyVarCtx}
    {Γ Γwf : LLBCA.LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {α : Lifetime} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwv : v.WellFormed D Δ Γwf Αwf allowDead) (hfresh : Γ.fresh α)
    (hv : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ) (hτc : τ.Closed)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ :=
  SharedSubtypeVTP.addLiveAux hD hfresh hfresh hfresh hwv hv hτ hτc h

private theorem relatedMutb.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {α α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hwp : τ_p.WellFormed D Δ.toBC)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hp : BC.Value.AllValidLifetimes Γ τ_p)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (Γ.addLive α) α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, SubtypeGhostPol.addLive_pm hD hfresh BC.LftSet.empty_ne hwp.toL
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hp)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hf) (hwp.closed _) h.2⟩

private theorem Env.AnonDroppable.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ (Γ.addLive α) Ω := by
  intro b v hmem hb
  exact ForgettablePol.addLive_pm hwf.declsWf hfresh BC.LftSet.empty_ne
    (hwf.allLive (b, v) hmem) (hwf.bindingsWf (b, v) hmem) (h hmem hb)

private theorem BC.Ctx.Le.frozenOnly_addLive
    {Γ : BC.LftCtx} {α : Lifetime} (hfresh : Γ.fresh α) :
    BC.Ctx.Le Γ.frozenOnly (Γ.addLive α).frozenOnly := by
  constructor
  · intro c hc
    have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
    refine BC.LftLe.assum
      (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr ⟨hc.1, hc.2.1, ?_⟩)
    apply BC.LftLe.addLive_of_ne hfresh
    · intro heq
      have hs : c.shorter = α := by simpa using heq
      exact hfresh.2.1 (hs ▸ hc.1)
    · exact hc.2.2
  · intro β hβ
    exact BC.LftDead.mem hβ

private theorem Env.WellFormedAndLive.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (Γ.addLive α) Ω := by
  have transportPm : ∀ {a b : BC.Value}, a.WellFormed D Δ.toBC → b.WellFormed D Δ.toBC →
      BC.Value.AllValidLifetimes Γ a → BC.Value.AllValidLifetimes Γ b →
      SubtypeGhostPol D Δ Γ (.pm Γ) ∅ a b →
      SubtypeGhostPol D Δ (Γ.addLive α) (.pm (Γ.addLive α)) ∅ a b := by
    intro a b hw hw' ha hb hs
    exact SubtypeGhostPol.addLive_pm h.declsWf hfresh BC.LftSet.empty_ne hw.toL
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh ha)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hb) (hw.closed _) hs
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes
        (fun hlookup => BC.Value.AllFrozen.addLive (h.tyVarsWf.frozen hlookup)) (by
        intro name hconstraint
        obtain ⟨τ, hlookup, hforget⟩ :=
          h.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup,
          hforget.mono (BC.Ctx.Le.frozenOnly_addLive hfresh)⟩)
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := fun hr hr' => h.symbolicAgreement hr hr'
      symbolicConditionalAgreement := fun hr hr' => h.symbolicConditionalAgreement hr hr'
      conditionalAgreement := fun hr hr' => h.conditionalAgreement hr hr'
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact Value.WellFormed.addLive h.declsWf hfresh h.tyVarsWf.frozen
      BC.LftSet.empty_ne (h.allLive p hp)
      (h.bindingsWf p hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    obtain ⟨_, hwfl⟩ := h.toWellFormed.wellFormed_read hloan
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow,
      relatedMutb.addLive h.declsWf hfresh hwfb.2.2.2.2
        hall.2.2.1 halb.2.2.2.1 hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hborrow
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    obtain ⟨_, hwfl⟩ := h.toWellFormed.wellFormed_read hloan
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan,
      relatedMutb.addLive h.declsWf hfresh hwfb.2.2.2.2
        hall.2.2.1 halb.2.2.2.1 hrel⟩
  · intro π_l vis ℓ Α_c α_l τ_f τs hloan
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    obtain ⟨_, hwfl⟩ := h.toWellFormed.wellFormed_read hloan
    refine ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, ?_⟩
    exact SubtypeGhostPol.addLive_pm h.declsWf hfresh BC.LftSet.empty_ne
      (Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf) halb.2.2.2.2.2.2 rfl))
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall.2.2.1)
      (hwfb.2.2.2.1.weak h.declsWf).toBC_closed htype
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
    obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, htype⟩ := h.cmbToCml hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    obtain ⟨_, hwfl⟩ := h.toWellFormed.wellFormed_read hloan
    refine ⟨π_l, vis, α_l, τ_f, τs, hloan, ?_⟩
    exact SubtypeGhostPol.addLive_pm h.declsWf hfresh BC.LftSet.empty_ne
      (Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf) halb.2.2.2.2.2.2 rfl))
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall.2.2.1)
      (hwfb.2.2.2.1.weak h.declsWf).toBC_closed htype
  · intro π_l res vis ℓ a₀ b₀ b γ p f ts c hl
    obtain ⟨π_b, res_b, a, β, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hl
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_b, res_b, a, β, p_b, f_b_0, f_b, ts_b, hb,
      transportPm hwl.2.2.2.2.2.2.2.2.2.1 hwb.2.2.2.2.2.2.2.1 hll.2.2.2.2.2.1 hlb.2.2.2.2.1 hp,
      transportPm hwb.2.2.2.2.2.2.2.2.1 hwl.2.2.2.2.2.2.2.2.2.2.1 hlb.2.2.2.2.2.2.1
        hll.2.2.2.2.2.2.1 hf⟩
  · intro π_b res_b ℓ a₀ a b₀ β p f₀ f ts hb
    obtain ⟨π_l, res, vis, γ, b, p_l, f_l, ts_l, c, hl, hp, hf⟩ := h.rbToRl hb
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_l, res, vis, γ, b, p_l, f_l, ts_l, c, hl,
      transportPm hwl.2.2.2.2.2.2.2.2.2.1 hwb.2.2.2.2.2.2.2.1 hll.2.2.2.2.2.1 hlb.2.2.2.2.1 hp,
      transportPm hwb.2.2.2.2.2.2.2.2.1 hwl.2.2.2.2.2.2.2.2.2.2.1 hlb.2.2.2.2.2.2.1
        hll.2.2.2.2.2.2.1 hf⟩
  · intro π_l vis ℓ Α_c b₀ b f ts c hl
    obtain ⟨π_b, β, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hl
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_b, β, f_b_0, f_b, p, ts_b, hb,
      HasTypeGhostPol.addLive_pm h.declsWf hfresh BC.LftSet.empty_ne hwl.2.2.2.1 hll.2.2.2.1
        hlb.2.2.2.2.2.1 ht,
      transportPm hwb.2.2.2.2.2.1 hwl.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨π_l, vis, b, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrl hb
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_l, vis, b, f_l, ts_l, c, hl,
      HasTypeGhostPol.addLive_pm h.declsWf hfresh BC.LftSet.empty_ne hwl.2.2.2.1 hll.2.2.2.1
        hlb.2.2.2.2.2.1 ht,
      transportPm hwb.2.2.2.2.2.1 hwl.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ α₀ τ₀ β τ hborrow
    obtain ⟨π_l, vis, γ, v_l, hloan, hle, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_read hborrow
    have hall := h.allLive_read hloan
    have hreadValue := hloan.append (.shrLoan rfl rfl (.base rfl rfl))
    obtain ⟨Α_v, hwValue⟩ := h.toWellFormed.wellFormed_read hreadValue
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
      BC.LftLiveOpt.ne_fresh hfresh halb.1
    exact ⟨π_l, vis, γ, v_l, hloan,
      BC.LftLe.addLive_of_ne hfresh hα₀ hle,
      SharedSubtypeVT.addLive h.declsWf hwValue hfresh hall.2 halb.2.1
        (hwfb.2.2.1.closed _) hsub⟩
  · intro p hp
    exact Value.AllValidLifetimes.addLive (h.allLive p hp)

theorem Env.SimInvariant.addLive {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ (Γ.addLive α) [] Ω :=
  ⟨⟨Env.WellFormedAndLive.addLive hfresh h.core.wellFormedAndLive,
    Env.AnonDroppable.addLive hfresh h.core.wellFormedAndLive
      h.core.anonDroppable,
    /- `Γ.addLive α` grows the live set only, so `Γ.frozen` — the whole content
       of the *outer frames are frozen* invariant — is untouched
       (`doc/Proofs/llbca.typ`, § Environments: `Reorg-FreshLifetime` leaves `Ω`
       alone and only grows `Γ`). -/
    Env.OuterFramesFrozen.mono (Γ := Γ) (fun _ hα => hα) h.core.outerFrozen⟩,
    h.closedCycles, h.borrowDepAcyclic, h.ghostsFrozen⟩

theorem TyVarCtx.WellFormed.addLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Lifetime} (h : TyVarCtx.WellFormed D Δ Γ)
    (hfresh : Γ.fresh α) : TyVarCtx.WellFormed D Δ (Γ.addLive α) := by
  apply h.withLifetimes
  · intro name τ ht
    exact BC.Value.AllFrozen.addLive (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono (BC.Ctx.Le.frozenOnly_addLive hfresh)⟩

end BorrowCheck.LLBCA

end
