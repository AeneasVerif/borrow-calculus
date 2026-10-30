module

public import BorrowCheck.LLBCA.Proofs.Typing.SupportedNormalization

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
public import BorrowCheck.BC.Proofs.ExtRename
public import BorrowCheck.BC.Proofs.ExtAddLive
public import BorrowCheck.LLBCA.Proofs.Typing.EndPadding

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
theorem BC.Value.not_mem_fieldTypes_lifetimes
    {α : Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {τs τf : List BC.Value}
    (hfields : T_d.fieldTypes n αs τs γs = τf)
    (h : α ∉ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes)
    (hγ : ∀ γ ∈ γs, γ ≠ some α) :
    ∀ k (hk : k < τf.length), α ∉ τf[k].lifetimes := by
  obtain ⟨hα, hτ⟩ := BC.Value.not_mem_adt_lifetimes_get h
  intro k hk hmem
  subst hfields
  simp only [BC.TypeDecl.fieldTypes] at hmem
  simp only [List.getElem_map] at hmem
  rcases BC.Value.mem_substDecl_lifetimes _ hmem with hlft | ⟨v, hv, hvmem⟩
  · rw [List.map_append, List.mem_append] at hlft
    rcases hlft with hl | hl
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hl
      rw [List.mem_mapIdx] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      cases hget : αs[i]? with
      | none => simp [hget, BC.LftVar.ofOpt] at hxe
      | some y =>
          simp only [hget, Option.getD_some] at hxe
          exact hα _ (List.mem_map_of_mem (List.mem_of_getElem? hget)) hxe
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hl
      cases x with
      | none => simp [BC.LftVar.ofOpt] at hxe
      | some y =>
          simp [BC.LftVar.ofOpt] at hxe
          subst hxe
          exact hγ _ hx rfl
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

/-- Revive a fresh name. The derivation is instantiated through the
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

/-- The empty index trivially mentions no `α`. -/
private theorem BC.LftSet.empty_ne {α : Lifetime} :
    ∀ β ∈ (∅ : BC.LftSet), β ≠ some α := by
  intro β hβ
  exact absurd hβ (Finset.notMem_empty β)

private theorem BC.Subtype.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormedL D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (hlc₀ : τ₀.Closed) (hlc₁ : τ₁.Closed)
    (h : BC.Subtype D Δ.toBC Γ Α τ₀ τ₁) :
    BC.Subtype D Δ.toBC (Γ.addLive α) Α τ₀ τ₁ := by
  let S := τ₀.lifetimes ∪ τ₁.lifetimes ∪ Α.biUnion (fun β => β.toList.toFinset)
  have hS : α ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_biUnion, not_or]
    refine ⟨⟨h₀, h₁⟩, fun ⟨β, hβ, hm⟩ => hΑ β hβ ?_⟩
    simpa only [List.mem_toFinset, Option.mem_toList] using hm
  have hΑS : ∀ β, some β ∈ Α → β ∈ Γ.live ∪ S := by
    intro β hβ
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨some β, hβ, by simp⟩))
  exact BorrowCheck.BC.Subtype.keep (Γ := Γ) (Γ' := Γ.addLive α) (F := Γ.live ∪ S)
    hD Finset.subset_union_left (fun c hc => hc)
    (BC.LftCtx.addLive_dead hS) hΑS (fun x hx => by grind) (fun x hx => by grind)
    hw₀ hlc₀ hlc₁ h

private theorem BC.Forgettable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw : τ.WellFormedL D Δ.toBC) (hτ : α ∉ τ.lifetimes) (hlc : τ.Closed)
    (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    BC.Forgettable D Δ.toBC (Γ.addLive α) Α inside τ := by
  let S := τ.lifetimes ∪ Α.biUnion (fun β => β.toList.toFinset)
  have hS : α ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_biUnion, not_or]
    refine ⟨hτ, fun ⟨β, hβ, hm⟩ => hΑ β hβ ?_⟩
    simpa only [List.mem_toFinset, Option.mem_toList] using hm
  have hΑS : ∀ β, some β ∈ Α → β ∈ Γ.live ∪ S := by
    intro β hβ
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨some β, hβ, by simp⟩))
  exact BorrowCheck.BC.Forgettable.keep (Γ := Γ) (Γ' := Γ.addLive α) (F := Γ.live ∪ S)
    hD Finset.subset_union_left (fun c hc => hc)
    (BC.LftCtx.addLive_dead hS) hΑS (fun x hx => by grind) hw hlc h

/-- **Reviving a fresh lifetime in extended subtyping** (`BC.ExtSubtype.addLive_fresh`), in any
    extended context whose bindable and consumed lifetimes, mode, enclosing set and endpoints
    (layout annotations included) do not mention `α`. -/
private theorem BC.ExtSubtype.addLive {Δ : BC.TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {α : Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.ctx.fresh α) (hX : α ∉ Γ.exists) (hY : α ∉ Γ.consumed)
    (hctx : Γ'.ctx = Γ.ctx.addLive α) (hex : Γ'.exists = Γ.exists)
    (hco : Γ'.consumed = Γ.consumed)
    (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α) (hΑ : ∀ β ∈ Α, β ≠ some α)
    (h₀ : α ∉ τ₀.allLifetimes) (h₁ : α ∉ τ₁.allLifetimes)
    (h : BC.ExtSubtype D Δ Γ Α m τ₀ τ₁) :
    BC.ExtSubtype D Δ Γ' Α m τ₀ τ₁ :=
  BorrowCheck.BC.ExtSubtype.addLive_fresh hfresh hX hY hctx hex hco hm hΑ h₀ h₁ h

/-- A permutation fixing every element of a finite set fixes the set. -/
private theorem image_perm_eq_self {ρ : Equiv.Perm Lifetime} {S : Finset Lifetime}
    (h : ∀ x ∈ S, ρ x = x) : S.image ρ = S := by
  rw [Finset.image_congr (g := id) (fun x hx => h x hx), Finset.image_id]

/-- A fresh lifetime does not occur in the context. -/
private theorem BC.LftCtx.not_mem_lifetimes_of_fresh {Γ : BC.LftCtx} {α : Lifetime}
    (h : Γ.fresh α) : α ∉ Γ.lifetimes := by
  simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
    Finset.mem_image, not_or]
  refine ⟨⟨h.1, h.2.1⟩, ?_, ?_⟩
  · rintro ⟨c, hc, he⟩
    exact (h.2.2 c hc).1 he
  · rintro ⟨c, hc, he⟩
    exact (h.2.2 c hc).2 he

/-- **Moving layout annotations binds nothing**: a well-formed type and its renaming along a
    permutation fixing its non-layout lifetimes are layout equivalent, hence related both ways
    by extended subtyping in every mode, in a context binding nothing in which the type avoids
    the forbidden lifetimes (`BC.ExtSubtype.of_layout`). -/
private theorem extSubtype_substLifetimes_layoutC {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {ρ : Equiv.Perm Lifetime} {a : BC.Value}
    (hD : D.WellFormed) (hX : Γ.exists = ∅) (hnf : Γ.NoForbidden a)
    (hwa : a.WellFormed D Δ.toBC) (hfix : ∀ x ∈ a.lifetimes, ρ x = x) :
    BC.ExtSubtype D Δ.toBC Γ Α m a (a.substLifetimes ρ) ∧
      BC.ExtSubtype D Δ.toBC Γ Α m (a.substLifetimes ρ) a := by
  have hle : BC.Value.LayoutEquivalent D a (a.substLifetimes ρ) := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ) rfl a hwa.toL
      (hwa.closed _) (fun x hx => by rw [Option.map_some, hfix x hx])
  have hwa' := BC.Value.WellFormed.substLifetimes ρ hwa
  have hlt : (a.substLifetimes ρ).lifetimes = a.lifetimes := by
    rw [BC.Value.lifetimes_substLifetimes]
    exact image_perm_eq_self hfix
  have h := BC.ExtSubtype.of_layout hD hle (hwa.closed _) (hwa'.closed _) hwa.toL hwa'.toL Α m hX
    hnf (by rw [BC.ExtLftCtx.NoForbidden, hlt]; exact hnf)
  exact ⟨h.1, h.2⟩

/-- **Reviving a fresh lifetime along a sequence of steps.** The steps `τ_i ≤ τ_{i+1}`
    (binding `X_i`) in a context binding and consuming nothing are renamed along
    `swap(α, δ)` (`BC.ExtSubtype.substLifetimes`, `δ` fresh), which fixes the context (its consumed lifetimes
    avoid `α`) and makes
    the intermediate types and the bound sets avoid `α`; every renamed step then transports
    by `BC.ExtSubtype.addLive`, in its renamed mode (each step has its own mode `m_i`). The
    renamed endpoints differ from the original ones in layout annotations only (`α` occurs in
    neither non-layout part), and are related to them by steps binding nothing, in any
    mode `m` (`extSubtype_substLifetimes_layoutC`, for endpoints avoiding the consumed
    lifetimes). -/
private theorem steps_addLive {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx}
    {α : Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {n : Nat}
    {τs : Fin (n + 1) → BC.Value} {Xs : Fin n → Finset Lifetime}
    {ms : Fin n → BC.ExtSubtypeMode}
    (hD : D.WellFormed) (hfresh : Γ.ctx.fresh α) (hX : Γ.exists = ∅)
    (hco : α ∉ Γ.consumed) (hctx : Γ'.ctx = Γ.ctx.addLive α) (hex : Γ'.exists = Γ.exists)
    (hcons : Γ'.consumed = Γ.consumed)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (E : Finset Lifetime)
    (hwa : (τs 0).WellFormed D Δ.toBC) (h₀ : α ∉ (τs 0).lifetimes)
    (hnf₀ : Γ.NoForbidden (τs 0))
    (hsteps : ∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α (ms i)
      (τs i.castSucc) (τs i.succ)) :
    ∃ δ : Lifetime, (∀ i, δ ∉ Xs i) ∧ δ ∉ E ∧ δ ≠ α ∧
      (∀ i r, ms i = .sharedExists (some r) → r ≠ δ) ∧
      (∀ j, α ∉ ((τs j).substLifetimes (Equiv.swap α δ)).allLifetimes) ∧
      (∀ i, BC.ExtSubtype D Δ.toBC (Γ'.withExists (Γ'.exists ∪ (Xs i).image (Equiv.swap α δ)))
        Α ((ms i).substLifetimes (Equiv.swap α δ))
        ((τs i.castSucc).substLifetimes (Equiv.swap α δ))
        ((τs i.succ).substLifetimes (Equiv.swap α δ))) ∧
      BC.ExtSubtype D Δ.toBC Γ' Α m (τs 0) ((τs 0).substLifetimes (Equiv.swap α δ)) ∧
      (α ∉ (τs (Fin.last n)).lifetimes → Γ.NoForbidden (τs (Fin.last n)) →
        BC.ExtSubtype D Δ.toBC Γ' Α m ((τs (Fin.last n)).substLifetimes (Equiv.swap α δ))
          (τs (Fin.last n))) := by
  have hwb : (τs (Fin.last n)).WellFormed D Δ.toBC := by
    have hall : ∀ i : Fin (n + 1), (τs i).WellFormed D Δ.toBC := by
      intro i
      induction i using Fin.induction with
      | zero => exact hwa
      | succ i ih => exact (hsteps i).wf_fwd hD ih
    exact hall _
  obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset (Γ.ctx.lifetimes ∪ {α} ∪
    Finset.univ.biUnion (fun i => (τs i).allLifetimes) ∪ Finset.univ.biUnion Xs ∪
    Α.biUnion (fun β => β.toList.toFinset) ∪
    Finset.univ.biUnion (fun i => match ms i with
      | .sharedExists r => r.toList.toFinset
      | _ => ∅) ∪ E ∪ Γ.consumed)
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
    true_and, not_or, not_exists] at hδ
  obtain ⟨⟨⟨⟨⟨⟨⟨hδΓ, hδα⟩, hδτ⟩, hδX⟩, hδΑ⟩, hδm⟩, hδE⟩, hδC⟩ := hδ
  have hδms : ∀ i r, ms i = .sharedExists (some r) → r ≠ δ := by
    intro i r hr hrδ
    subst hrδ
    have := hδm i
    rw [hr] at this
    simp at this
  have hfix : ∀ x, x ≠ α → x ≠ δ → Equiv.swap α δ x = x :=
    fun x hxα hxδ => Equiv.swap_apply_of_ne_of_ne hxα hxδ
  have hαΓ := BC.LftCtx.not_mem_lifetimes_of_fresh hfresh
  have hctxfix : ∀ X : Finset Lifetime,
      (Γ.withExists (Γ.exists ∪ X)).substLifetimes (Equiv.swap α δ) =
        Γ.withExists (Γ.exists ∪ X.image (Equiv.swap α δ)) := by
    intro X
    obtain ⟨Γ₀, E, C⟩ := Γ
    simp only at hX hco hαΓ hδΓ hδC
    subst hX
    simp only [BC.ExtLftCtx.withExists, BC.ExtLftCtx.substLifetimes, Finset.empty_union]
    rw [BC.LftCtx.substLifetimes_eq_self (Equiv.swap α δ) (fun x hx => hfix x
      (fun he => hαΓ (he ▸ hx)) (fun he => hδΓ (he ▸ hx))),
      image_perm_eq_self (fun x hx => hfix x (fun he => hco (he ▸ hx))
        (fun he => hδC (he ▸ hx)))]
  have hΑfix : Α.image (Option.map (Equiv.swap α δ)) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => ?_), Finset.image_id]
    rcases β with _ | x
    case none => rfl
    case some =>
      have hxα : x ≠ α := fun he => hΑ _ hβ (he ▸ rfl)
      have hxδ : x ≠ δ := fun he => hδΑ _ ⟨hβ, by simp [he]⟩
      simp only [Option.map_some, id, hfix x hxα hxδ]
  have hmα : ∀ i ρ, (ms i).substLifetimes (Equiv.swap α δ) = .sharedExists ρ →
      ρ ≠ some α := by
    intro i ρ hρ hρα
    subst hρα
    generalize hM : ms i = M at hρ
    cases M with
    | regular => cases hρ
    | fnptr => cases hρ
    | sharedStrict => cases hρ
    | sharedExists r =>
      simp only [BC.ExtSubtypeMode.substLifetimes] at hρ
      injection hρ with hρ
      rcases r with _ | x
      case none => cases hρ
      case some =>
        simp only [Option.map_some, Option.some.injEq, Equiv.swap_apply_eq_iff,
          Equiv.swap_apply_left] at hρ
        exact hδms i x hM hρ
  have havoid : ∀ j, α ∉ ((τs j).substLifetimes (Equiv.swap α δ)).allLifetimes := by
    intro j hj'
    rw [BC.Value.allLifetimes_substLifetimes] at hj'
    obtain ⟨y, hy, hyα⟩ := Finset.mem_image.mp hj'
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hyα
    exact hδτ j (hyα ▸ hy)
  have hαX : ∀ i, α ∉ (Xs i).image (Equiv.swap α δ) := by
    intro i hx
    obtain ⟨y, hy, hyα⟩ := Finset.mem_image.mp hx
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hyα
    exact hδX i (hyα ▸ hy)
  have hX' : Γ'.exists = ∅ := hex.trans hX
  have hnf' : ∀ τ : BC.Value, Γ.NoForbidden τ → Γ'.NoForbidden τ := fun τ h => by
    simp only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, hex, hcons] at h ⊢
    exact h
  have hfixa : ∀ x ∈ (τs 0).lifetimes, Equiv.swap α δ x = x := fun x hx =>
    hfix x (fun he => h₀ (he ▸ hx))
      (fun he => hδτ 0 (he ▸ BC.Value.lifetimes_subset_allLifetimes _ hx))
  have ha := extSubtype_substLifetimes_layoutC (Α := Α) (m := m) hD hX' (hnf' _ hnf₀) hwa hfixa
  refine ⟨δ, hδX, hδE, fun he => hδα he, hδms, havoid, fun i => ?_, ha.1, fun h₁ hnf₁ => ?_⟩
  case refine_2 =>
    have hfixb : ∀ x ∈ (τs (Fin.last n)).lifetimes, Equiv.swap α δ x = x := fun x hx =>
      hfix x (fun he => h₁ (he ▸ hx))
        (fun he => hδτ (Fin.last n) (he ▸ BC.Value.lifetimes_subset_allLifetimes _ hx))
    exact (extSubtype_substLifetimes_layoutC (Α := Α) (m := m) hD hX' (hnf' _ hnf₁) hwb
      hfixb).2
  have hr := (BC.ExtSubtype.substLifetimes (D := D) (Δ := Δ.toBC) (Equiv.swap α δ)).1
    (hsteps i)
  rw [hctxfix (Xs i), hΑfix] at hr
  refine BC.ExtSubtype.addLive (Γ := Γ.withExists (Γ.exists ∪ (Xs i).image (Equiv.swap α δ)))
    (Γ' := Γ'.withExists (Γ'.exists ∪ (Xs i).image (Equiv.swap α δ))) hfresh ?_ ?_ hctx ?_
    hcons (hmα i) hΑ (havoid _) (havoid _) hr
  case refine_1 =>
    simp only [BC.ExtLftCtx.withExists, hX, Finset.empty_union]
    exact hαX i
  case refine_2 =>
    simp only [BC.ExtLftCtx.withExists]
    exact hco
  case refine_3 =>
    simp only [BC.ExtLftCtx.withExists, hex]

/-- **Reviving a fresh lifetime in a chain** (`steps_addLive`): the chain binds no `α`, so the
    renamed steps bind the same sets. In a context consuming lifetimes (avoiding `α`), the
    endpoints avoid the consumed lifetimes, so that the renamed endpoints are reconnected to the
    original ones by layout steps in that context. -/
private theorem Chain.addLive {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {Y : LftMultiset}
    {α : Lifetime} {Α : BC.LftSet} {a b : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.ctx.fresh α) (hX : Γ.exists = ∅) (hYα : Y.count α = 0)
    (hC : α ∉ Γ.consumed) (hctx : Γ'.ctx = Γ.ctx.addLive α) (hex : Γ'.exists = Γ.exists)
    (hcons : Γ'.consumed = Γ.consumed) (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwa : a.WellFormed D Δ.toBC) (h₀ : α ∉ a.lifetimes) (h₁ : α ∉ b.lifetimes)
    (hnfa : Γ.NoForbidden a) (hnfb : Γ.NoForbidden b)
    (h : Chain D Δ Γ Y Α .regular a b) : Chain D Δ Γ' Y Α .regular a b := by
  obtain ⟨n, τs, Xs, h0, hn, hcov, hsteps⟩ := h
  subst h0 hn
  obtain ⟨δ, hδX, -, -, -, -, hstep, ha, hb⟩ := steps_addLive (m := .regular) hD hfresh hX hC
    hctx hex hcons hΑ ∅ hwa h₀ hnfa hsteps
  have hαX : ∀ i, α ∉ Xs i := by
    intro i hx
    have := LftMultiset.Covers.bounds hcov i α hx
    omega
  have himage : ∀ i, (Xs i).image (Equiv.swap α δ) = Xs i := fun i =>
    image_perm_eq_self (fun x hx => Equiv.swap_apply_of_ne_of_ne
      (fun he => hαX i (he ▸ hx)) (fun he => hδX i (he ▸ hx)))
  have hchain : Chain D Δ Γ' Y Α .regular ((τs 0).substLifetimes (Equiv.swap α δ))
      ((τs (Fin.last n)).substLifetimes (Equiv.swap α δ)) :=
    ⟨n, fun i => (τs i).substLifetimes (Equiv.swap α δ), Xs, rfl, rfl, hcov,
      fun i => himage i ▸ hstep i⟩
  exact Chain.cons ha (Chain.snoc hchain (hb h₁ hnfb))

/-- A pinned relation as an explicit sequence of steps, each in its own step mode. -/
private theorem Pin.toSteps {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : Pin D Δ Γ Α m a b) :
    ∃ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime)
      (ms : Fin n → BC.ExtSubtypeMode),
      τs 0 = a ∧ τs (Fin.last n) = b ∧ (∀ i, Pin.StepMode Γ m (ms i)) ∧
      ∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α (ms i)
        (τs i.castSucc) (τs i.succ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, Fin.elim0, Fin.elim0, rfl, rfl, fun i => i.elim0,
      fun i => i.elim0⟩
  | @head a' c hac _ ih =>
    obtain ⟨X, m', hm', hX⟩ := hac
    obtain ⟨n, τs, Xs, ms, h0, hn, hms, hsteps⟩ := ih
    refine ⟨n + 1, Fin.cons a' τs, Fin.cons X Xs, Fin.cons m' ms, rfl, ?_, ?_, ?_⟩
    · rw [← hn, ← Fin.succ_last]
      exact Fin.cons_succ (α := fun _ => BC.Value) a' τs (Fin.last n)
    · intro i
      induction i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact hm'
      | succ i =>
        rw [Fin.cons_succ]
        exact hms i
    · intro i
      induction i using Fin.cases with
      | zero =>
        have e : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [e, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero, Fin.cons_succ, h0]
        exact hX
      | succ i =>
        have e : i.succ.castSucc = i.castSucc.succ := rfl
        have h1 := Fin.cons_succ (α := fun _ => BC.Value) a' τs i.castSucc
        have h2 := Fin.cons_succ (α := fun _ => BC.Value) a' τs i.succ
        have h3 := Fin.cons_succ (α := fun _ => Finset Lifetime) X Xs i
        have h4 := Fin.cons_succ (α := fun _ => BC.ExtSubtypeMode) m' ms i
        rw [e, h1, h2, h3, h4]
        exact hsteps i

/-- A lifetime outside both `hidden_adt(c)` and `retained(c)` is not hidden in `c`. -/
private theorem not_mem_hiddenOf {c : Value} {α : Lifetime}
    (hadt : α ∉ c.hiddenAdt) (hret : α ∉ c.retained) : α ∉ c.hiddenOf := fun h =>
  (Multiset.mem_add.mp h).elim (fun h => hadt (Finset.mem_val.mp h)) hret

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

private theorem Values.AllValidLifetimes.of_get {Γ : LftCtx}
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

private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LftCtx}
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

private theorem Value.AllValidLifetimes.addLive {Γ : LftCtx}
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
        | ifThenElse | fnPtr | ghost =>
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
            | none => exact ⟨hfields, fun η hη => BC.LftLive.addLive (h.2 η hη)⟩
            | some lfts =>
                exact ⟨fun β hβ => hopt β (h.1 β hβ),
                  fun τ hτ => BC.Value.AllValidLifetimes.addLive (h.2.1 τ hτ), hfields,
                  fun η hη => BC.LftLive.addLive (h.2.2.2 η hη)⟩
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

private theorem PlaceEval.addLive {Γ : LftCtx} {Ω : Env}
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
  | enterGhost hv hi ih => exact .enterGhost hv (ih hk)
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
    {Γ : LftCtx} {Ω : Env} {π π' : Path}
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
  | enterGhost he hi ih =>
      subst he
      exact ih hv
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


private theorem avl_mutLoan {Γ : LftCtx} {b : Option Lifetime} {τ : BC.Value}
    (hb : BC.LftLiveOpt Γ b) (hτ : BC.Value.AllValidLifetimes Γ τ) :
    BC.Value.AllValidLifetimes Γ (.mutLoan ↑b τ) :=
  BC.Value.AllValidLifetimes_mutLoan.mpr
    ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftLiveOptV_ofOpt] using hb, hτ⟩

private theorem avl_mutBorrow {Γ : LftCtx} {b : Option Lifetime} {p τ : BC.Value}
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

private theorem subtypeSequence.addLive {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : τ_f.WellFormed D Δ.toBC) (hws : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ)
    (h : subtypeSequence D Δ (.ext Γ) Α τ_f τs) :
    subtypeSequence D Δ (.ext (Γ.addLive α)) Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      have h₁ : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ_f τ := by
        simpa only [BC.ExtLftCtx.seal_ext] using h.1
      have h₁' : BC.ExtSubtype D Δ.toBC (.ext (Γ.addLive α).toLftCtx) Α .regular τ_f τ :=
        BorrowCheck.BC.ExtSubtype.addLive_ext (m := .regular) hD hfresh
        (fun _ he => by cases he) hΑ hwf
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hf)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh (hs τ (by simp))) h₁
      exact ⟨by simpa only [BC.ExtLftCtx.seal_ext] using h₁',
        ih (hws τ (by simp)) (fun τ' hτ' => hws τ' (by simp [hτ'])) (hs τ (by simp))
          (fun τ' hτ' => hs τ' (by simp [hτ'])) h.2⟩

private theorem BC.LftSet.filterLe_ne_fresh {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} (hfresh : Γ.fresh α) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, β ≠ some α :=
  fun _ hβ => BC.LftLiveOpt.ne_fresh hfresh (BC.LftSet.mem_filterLe.mp hβ).1.valid

/-- The filter of an index in `Γ` is kept in the filter in `Γ.addLive α` (`α` fresh). -/
private theorem filterLe_addLive_kept {Γ : BC.LftCtx} {α : Lifetime} (hfresh : Γ.fresh α)
    {μ : Option Lifetime} {Α : BC.LftSet} {S : Finset Lifetime} :
    AlphaRetargetHidden (Γ.addLive α) S (BC.LftSet.filterLe Γ μ Α)
      (BC.LftSet.filterLe (Γ.addLive α) μ Α) :=
  .of_kept fun β hβ => by
    have hne := BC.LftSet.filterLe_ne_fresh hfresh β hβ
    obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
    obtain ⟨b, rfl, hb⟩ := BC.LftLiveNonempty.iff_exists.mp hl
    refine Or.inr (BC.LftSet.mem_filterLe.mpr ⟨BC.LftLiveNonempty.iff_exists.mpr
      ⟨b, rfl, Finset.mem_insert_of_mem hb⟩, BC.LftLe.addLive_of_ne hfresh hne hle, γ, hγ,
      BC.LftLe.addLive_of_ne hfresh hne hβγ⟩)

mutual
/-- The hidden lifetimes of a value whose lifetimes are valid are live. -/
private theorem Value.hiddenAdt_live {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes Γ → ∀ x ∈ v.hiddenAdt, BC.LftLive Γ x
  | .lit .., _, x, hx | .mutLoan .., _, x, hx | .deadMutBorrow .., _, x, hx
  | .cyclicMutLoan .., _, x, hx | .shrBorrow .., _, x, hx | .deadShrBorrow .., _, x, hx
  | .resBorrow .., _, x, hx | .cyclicResBorrow .., _, x, hx | .bot none _, _, x, hx
  | .fnPtr .., _, x, hx => by simp [Value.hiddenAdt] at hx
  | .var _ v, h, x, hx => Value.hiddenAdt_live (v := v) h x (by simpa only [Value.hiddenAdt] using hx)
  | .mutBorrow _ _ _ _ _ v, h, x, hx => Value.hiddenAdt_live (v := v) h.2.2.2.2 x (by simpa only [Value.hiddenAdt] using hx)
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h, x, hx =>
      Value.hiddenAdt_live (v := v) h.2.2.2.2.2.2 x (by simpa only [Value.hiddenAdt] using hx)
  | .virtualMutLoan _ _ v _ _, h, x, hx => Value.hiddenAdt_live (v := v) h.2.2.1 x (by simpa only [Value.hiddenAdt] using hx)
  | .fakeMutLoan _ v, h, x, hx => Value.hiddenAdt_live (v := v) h.2 x (by simpa only [Value.hiddenAdt] using hx)
  | .shrLoan _ _ _ v, h, x, hx => Value.hiddenAdt_live (v := v) h.2 x (by simpa only [Value.hiddenAdt] using hx)
  | .activatedResBorrow _ _ _ _ v, h, x, hx => Value.hiddenAdt_live (v := v) h.2.2.1 x (by simpa only [Value.hiddenAdt] using hx)
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h, x, hx => Value.hiddenAdt_live (v := v) h.2.2.2.2.1 x (by simpa only [Value.hiddenAdt] using hx)
  | .activatedResLoan _ _ _ _ _ v _, h, x, hx => Value.hiddenAdt_live (v := v) h.2.2.1 x (by simpa only [Value.hiddenAdt] using hx)
  | .ghost v _, h, x, hx => Value.hiddenAdt_live (v := v) h x (by simpa only [Value.hiddenAdt] using hx)
  | .cyclicResLoan _ _ _ _ _ _ _ v, h, x, hx => Value.hiddenAdt_live (v := v) h.2.2.2.1 x (by simpa only [Value.hiddenAdt] using hx)
  | .box v, h, x, hx => Value.hiddenAdt_live (v := v) h x (by simpa only [Value.hiddenAdt] using hx)
  | .bot (some v) _, h, x, hx => Value.hiddenAdt_live (v := v) h x (by simpa only [Value.hiddenAdt] using hx)
  | .ifThenElse _ _ v _ _, h, x, hx => Value.hiddenAdt_live (v := v) h.1 x (by simpa only [Value.hiddenAdt] using hx)
  | .tuple vs, h, x, hx =>
      Values.hiddenAdt_live vs ∅ (fun _ hy => absurd hy (Finset.notMem_empty _)) h x
        (by simpa only [Value.hiddenAdt] using hx)
  | .adt _ _ _ none _ vs _, h, x, hx => by
      simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset] at hx
      rcases hx with hx | hx
      · exact Values.hiddenAdt_live vs ∅ (fun _ hy => absurd hy (Finset.notMem_empty _)) h.1 x hx
      · exact h.2 x hx
  | .adt _ _ _ (some _) _ vs _, h, x, hx => by
      simp only [Value.hiddenAdt, Finset.mem_union, List.mem_toFinset] at hx
      rcases hx with hx | hx
      · exact Values.hiddenAdt_live vs ∅ (fun _ hy => absurd hy (Finset.notMem_empty _))
          h.2.2.1 x hx
      · exact h.2.2.2 x hx

/-- `Value.hiddenAdt_live`, folded over a list of values. -/
private theorem Values.hiddenAdt_live {Γ : BC.LftCtx} :
    ∀ (vs : List Value) (acc : Finset Lifetime), (∀ x ∈ acc, BC.LftLive Γ x) →
      Values.AllValidLifetimes Γ vs →
      ∀ x ∈ vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc, BC.LftLive Γ x
  | [], _, hacc, _, x, hx => hacc x hx
  | v :: vs, acc, hacc, h, x, hx => by
      simp only [List.foldl_cons] at hx
      exact Values.hiddenAdt_live vs _ (fun y hy => by
        rcases Finset.mem_union.mp hy with hy | hy
        · exact hacc y hy
        · exact Value.hiddenAdt_live h.1 y hy) h.2 x hx
end

private theorem retained_foldl_ge (vs : List Value) (acc : Multiset Lifetime) :
    acc ≤ vs.foldl (fun acc v => acc + v.retained) acc := by
  induction vs generalizing acc with
  | nil => exact le_refl _
  | cons v vs ih => exact (Multiset.le_add_right _ _).trans (ih _)

private theorem retained_get_le_foldl {vs : List Value} {i : Nat} (hi : i < vs.length)
    (acc : Multiset Lifetime) :
    vs[i].retained ≤ vs.foldl (fun acc v => acc + v.retained) acc := by
  induction vs generalizing i acc with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact (Multiset.le_add_left _ _).trans (retained_foldl_ge vs _)
      | succ i => exact ih (by simpa using hi) _

/-- A lifetime retained by no element of a tuple or ADT field list is retained by none of
    them. -/
private theorem not_mem_retained_get {vs : List Value} {α : Lifetime} {i : Nat}
    (hi : i < vs.length) (h : α ∉ vs.foldl (fun acc v => acc + v.retained) 0) :
    α ∉ vs[i].retained :=
  fun hm => h (Multiset.mem_of_le (retained_get_le_foldl hi 0) hm)

/-- A fresh lifetime is not a hidden lifetime of a value whose lifetimes are valid and which
    does not retain it. -/
private theorem count_hidden_zero_of {Γ : LftCtx} {α : Lifetime} {c : Value}
    (hfresh : Γ.fresh α) (hal : Value.AllValidLifetimes Γ c) (hret : α ∉ c.retained) :
    c.hiddenOf.count α = 0 :=
  Multiset.count_eq_zero.mpr
    (not_mem_hiddenOf (fun hx => hfresh.1 (Value.hiddenAdt_live hal α hx)) hret)

/-- A sub-budget of a budget avoiding `α` avoids `α`. -/
private theorem count_zero_of_le {α : Lifetime} {Y₁ Y : Multiset Lifetime} (h : Y₁ ≤ Y)
    (hY : Y.count α = 0) : (Y₁ : LftMultiset).count α = 0 := by
  rw [LftMultiset.count_ofMultiset]
  exact Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le α h).trans_eq hY)

/-- The future type of a well-formed reserved-loan type is well formed. -/
private theorem bcwf_resLoan_future {Δ : TyVarCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value}
    (h : BC.Value.WellFormed D Δ.toBC (.resLoan α τ_p τ_c β τ_f)) :
    τ_f.WellFormed D Δ.toBC := by
  generalize hx : (BC.Value.resLoan α τ_p τ_c β τ_f : BC.Value) = x at h
  cases h with
  | resLoan he _ _ _ _ hwf =>
    rw [he] at hx
    injection hx with _ _ _ _ h5
    subst h5
    exact hwf
  | _ =>
    rename_i he
    rw [he] at hx
    simp only [reduceCtorEq] at hx

/-- The image `mut_loan(b, latest(τ_f, τ⃗))` of a loan with well-formed future types. -/
private theorem wf_mutLoan_latest {Δ : TyVarCtx} {b : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormed D Δ.toBC) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (BC.Value.mutLoan b (latestFuture τ_f τs)).WellFormed D Δ.toBC :=
  .mutLoan rfl (BC.Value.WellFormed.latestFuture hf hs)

/-- **Reviving a fresh lifetime at a forgettability leaf** (`chainForget`), in a context binding
    and consuming nothing, for a well-formed image whose lifetimes are valid and a budget
    avoiding `α`. The chain and the forgettability witness are renamed along `swap(α, δ)`
    (`steps_addLive`, `δ` avoiding the bound set, `μ^?` and `Α`), so that the new chain target
    avoids `α`; the first renamed type is reconnected to the image by a layout step. -/
private theorem chainForget.addLive {Δ : TyVarCtx} {Γ : LftCtx} {C : Finset Lifetime}
    {α : Lifetime} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {τ : BC.Value}
    (hYα : Y.count α = 0) (hD : D.WellFormed) (hfresh : Γ.fresh α) (hC : C = ∅)
    (hμ : μ ≠ some α) (hΑ : ∀ β ∈ Α, β ≠ some α) (hτ : BC.Value.AllValidLifetimes Γ τ)
    (hwτ : τ.WellFormed D Δ.toBC)
    (h : chainForget D Δ ⟨Γ, ∅, C⟩ μ Α Y inside τ) :
    chainForget D Δ ⟨Γ.addLive α, ∅, C⟩ μ Α Y inside τ := by
  subst hC
  obtain ⟨Y₁, X, τ', hY, hc, hch, hxf⟩ := h
  have hαYX : (Y₁ + X.val).count α = 0 :=
    Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le α hY).trans_eq hYα)
  have hαX : α ∉ X := fun hx => by
    have hx' : α ∈ Y₁ + X.val := Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx))
    have := Multiset.count_pos.mpr hx'
    omega
  obtain ⟨n, τs, Xs, h0, hn, hcov, hsteps⟩ := hch
  subst h0 hn
  obtain ⟨δ, hδX, hδE, -, -, havoid, hstep, ha, -⟩ :=
    steps_addLive (m := .regular) (Γ := ⟨Γ, ∅, ∅⟩) (Γ' := ⟨Γ.addLive α, ∅, ∅⟩)
      (hnf₀ := (BC.ExtLftCtx.noForbidden_ext _ _)) hD hfresh rfl (Finset.notMem_empty α) rfl rfl rfl hΑ
      (X ∪ (Γ : BC.LftCtx).lifetimes ∪ μ.toList.toFinset ∪ Α.biUnion (fun β => β.toList.toFinset))
      hwτ (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ) hsteps
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hδE
  obtain ⟨⟨⟨hδX', hδΓ⟩, hδμ⟩, hδΑ⟩ := hδE
  have hfix : ∀ x, x ≠ α → x ≠ δ → Equiv.swap α δ x = x :=
    fun x hxα hxδ => Equiv.swap_apply_of_ne_of_ne hxα hxδ
  have hαXs : ∀ i, α ∉ Xs i := by
    intro i hx
    have := LftMultiset.Covers.bounds hcov i α hx
    rw [LftMultiset.count_ofMultiset] at this
    have h1 := (Multiset.count_le_of_le α (Multiset.le_add_right Y₁ X.val)).trans_eq hαYX
    omega
  have himage : ∀ i, (Xs i).image (Equiv.swap α δ) = Xs i := fun i =>
    image_perm_eq_self (fun x hx => Equiv.swap_apply_of_ne_of_ne
      (fun he => hαXs i (he ▸ hx)) (fun he => hδX i (he ▸ hx)))
  have hchain : Chain D Δ ⟨Γ.addLive α, ∅, ∅⟩ Y₁ Α .regular (τs 0)
      ((τs (Fin.last n)).substLifetimes (Equiv.swap α δ)) :=
    Chain.cons ha ⟨n, fun i => (τs i).substLifetimes (Equiv.swap α δ), Xs, rfl, rfl, hcov,
      fun i => himage i ▸ hstep i⟩
  have hr := (BC.ExtSubtype.substLifetimes (D := D) (Δ := Δ.toBC) (Equiv.swap α δ)).2 hxf
  have hαΓ := BC.LftCtx.not_mem_lifetimes_of_fresh hfresh
  have hctxeq : ((⟨Γ, ∅, ∅⟩ : BC.ExtLftCtx).withExists (∅ ∪ X)).substLifetimes
      (Equiv.swap α δ) = (⟨Γ, ∅, ∅⟩ : BC.ExtLftCtx).withExists (∅ ∪ X) := by
    simp only [BC.ExtLftCtx.withExists, BC.ExtLftCtx.substLifetimes, Finset.empty_union,
      Finset.image_empty]
    rw [BC.LftCtx.substLifetimes_eq_self (Equiv.swap α δ) (fun x hx => hfix x
      (fun he => hαΓ (he ▸ hx)) (fun he => hδΓ (he ▸ hx))),
      image_perm_eq_self (fun x hx => hfix x (fun he => hαX (he ▸ hx))
        (fun he => hδX' (he ▸ hx)))]
  have hμeq : μ.map (Equiv.swap α δ) = μ := by
    rcases μ with _ | x
    case none => rfl
    case some =>
      have hxα : x ≠ α := fun he => hμ (he ▸ rfl)
      have hxδ : x ≠ δ := fun he => hδμ (by simp [he])
      simp only [Option.map_some, hfix x hxα hxδ]
  have hΑeq : Α.image (Option.map (Equiv.swap α δ)) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => ?_), Finset.image_id]
    rcases β with _ | x
    case none => rfl
    case some =>
      have hxα : x ≠ α := fun he => hΑ _ hβ (he ▸ rfl)
      have hxδ : x ≠ δ := fun he => hδΑ _ hβ (by simp [he])
      simp only [Option.map_some, id, hfix x hxα hxδ]
  rw [hctxeq, hμeq, hΑeq] at hr
  refine ⟨Y₁, X, (τs (Fin.last n)).substLifetimes (Equiv.swap α δ), hY, hc, hchain, ?_⟩
  exact BorrowCheck.BC.ExtForgettable.addLive_fresh (Γ := (⟨Γ, ∅, ∅⟩ : BC.ExtLftCtx).withExists (∅ ∪ X))
    hfresh (by simpa [BC.ExtLftCtx.withExists] using hαX) (by simp [BC.ExtLftCtx.withExists])
    rfl rfl rfl hμ hΑ (havoid _) hr

private theorem Forgettable.addLive {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Lifetime} {μ : Option Lifetime} {Α Α_w : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α) (hμ : μ ≠ some α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hal : Value.AllValidLifetimes Γ v)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside v) (hret : α ∉ v.retained)
    (hYα : Y.count α = 0) :
    Forgettable D Δ (.ext (Γ.addLive α)) μ Α Y inside v := by
  show Forgettable D Δ ⟨Γ.addLive α, ∅, ∅⟩ μ Α Y inside v
  /- Well-formedness is only consulted for the BC types a value stores, so its
     own index is independent of the forgettability index and is quantified
     inside the motive: the two indices are grown by different rules (for
     example `Value.WellFormed` grows its index at hidden shared loans too). The components
     of a tuple are checked with their siblings' budgets consumed, so the context is
     `⟨Γ, ∅, C⟩` for a consumed set `C` avoiding `α`. -/
  apply ForgettableU.rec (t := h)
    (motive := fun Γx μ Α Y U inside v _ =>
      ∀ C : Finset Lifetime, Γx = ⟨Γ, ∅, C⟩ → C = ∅ →
      μ ≠ some α →
      (∀ β ∈ Α, β ≠ some α) →
      Value.AllValidLifetimes Γ v →
      (∃ Α_w : BC.LftSet, Value.WellFormed D Δ Γ Α_w v true) →
      α ∉ v.retained →
      U.count α = 0 →
      ForgettableU D Δ ⟨Γ.addLive α, ∅, C⟩ μ Α Y U inside v)
  case fnPtr =>
    intro _ _ _ Y U inside v f τs τ_fn τ_fn_0 hv _ _ _ _ _ _ _ _ _
    exact .fnPtr hv
  case resLoan =>
    intro Γx μ Α Y U inside source c res vis ℓ a₀ b₀ γ b p f ts Y₁ hv hY₁ hcs ht hnf hc hf ih C hΓx hC
      hμ hΑ hal hw hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hfutureLive := BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.2.1
      hal.2.2.2.2.2.2.2
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan b (latestFuture f ts)) :=
      avl_mutLoan hal.2.2.2.1 hfutureLive
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.2.1
    have hf' := chainForget.addLive hYα hD hfresh hC hμ hΑ hmlLive
      (by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, hwf, hws⟩ := hw
        exact wf_mutLoan_latest hwf hws) hf
    have hcLive := toBC_allLive (hw.2.2.2.1.weak hD) hal.2.2.2.2.1 rfl
    have ht' := Chain.addLive
      (Γ := (⟨Γ, ∅, C⟩ : BC.ExtLftCtx).kill γ) (Γ' := (⟨Γ.addLive α, ∅, C⟩ : BC.ExtLftCtx).kill γ)
      (hnfa := (by simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, hC])) (hnfb := (by simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, hC]))
      hD (BC.LftCtx.fresh_kill hfresh)
      (by simp [BC.ExtLftCtx.kill])
      (count_zero_of_le hY₁ hYα)
      (by simp [BC.ExtLftCtx.kill, hC]) (BC.LftCtx.addLive_kill hfresh hne)
      (by simp [BC.ExtLftCtx.kill]) rfl
      BC.LftSet.empty_ne
      (BC.Value.WellFormed.iff_closed_L.mpr ⟨hw.2.2.2.1.toBC_closed, hw.2.2.2.1.toBC⟩)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hcLive)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1) ht
    exact .resLoan rfl hY₁ hcs ht' (by simpa only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, Finset.empty_inter, Finset.empty_union] using hnf)
      ((ih C rfl hC hne (BC.LftSet.filterLe_ne_fresh hfresh) hal.2.2.2.2.1
        ⟨_, hw.2.2.2.1⟩ (by simpa only [Value.retained] using hret) hYα).change_alpha_wc (filterLe_addLive_kept hfresh)) hf'
  case resBorrow =>
    intro Γx μ Α Y U inside res_b source ℓ a₀ a b₀ β p f₀ f ts hv hfT hfF C hΓx hC hμ hΑ hal hw
      hret hYα
    subst hΓx
    subst hv
    have hcurrentLive :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2.2.2
    refine .resBorrow rfl (fun hr => ?_) (fun hr => ?_)
    · have hrbLive : BC.Value.AllValidLifetimes Γ
          (.resBorrow (some (BC.LftVar.free a)) (latestFuture p ts) β f) :=
        BC.Value.AllValidLifetimes_resBorrow.mpr
          ⟨BC.LftLiveOptV_free.mpr hal.2.1,
            by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftLiveOptV_ofOpt] using hal.2.2.2.1,
            hcurrentLive, hal.2.2.2.2.2.2.1⟩
      obtain ⟨Α_w, hw⟩ := hw
      obtain ⟨-, -, -, -, -, hcp, -, hwp, hwf, hws⟩ := hw
      exact chainForget.addLive hYα hD hfresh hC hμ hΑ hrbLive
        (.resBorrow (α := some a) rfl hcp (BC.Value.WellFormed.latestFuture hwp hws) hwf) (hfT hr)
    · have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
        avl_mutBorrow hal.2.2.2.1 hal.2.2.2.2.2.2.1 hcurrentLive
      obtain ⟨Α_w, hw⟩ := hw
      obtain ⟨-, -, -, -, -, hcp, -, hwp, hwf, hws⟩ := hw
      exact chainForget.addLive hYα hD hfresh hC hμ hΑ hmbLive
        (.mutBorrow rfl (BC.Compat.symm hcp) hwf (BC.Value.WellFormed.latestFuture hwp hws))
        (hfF hr)
  case cyclicResLoan =>
    intro Γx μ Α Y U inside source c vis ℓ Α_c b₀ b f ts hv hf C hΓx hC hμ hΑ hal hw hret hYα
    subst hΓx
    subst hv
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan (some b) (latestFuture f ts)) :=
      avl_mutLoan (b := some b) hal.2.1
        (BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2)
    obtain ⟨Α_w, hw⟩ := hw
    obtain ⟨-, -, -, -, -, hwf, hws⟩ := hw
    exact .cyclicResLoan rfl (chainForget.addLive hYα hD hfresh hC hμ hΑ hmlLive
      (wf_mutLoan_latest (b := some _) hwf hws) hf)
  case cyclicResBorrow =>
    intro Γx μ Α Y U inside source ℓ Α_c b₀ β f₀ f p ts hv hf C hΓx hC hμ hΑ hal hw hret hYα
    subst hΓx
    subst hv
    have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      avl_mutBorrow hal.2.1 hal.2.2.2.2.1
        (BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.1 hal.2.2.2.2.2.2)
    obtain ⟨Α_w, hw⟩ := hw
    obtain ⟨-, -, hcp, -, -, hwf, hwp, hws⟩ := hw
    exact .cyclicResBorrow rfl (chainForget.addLive hYα hD hfresh hC hμ hΑ hmbLive
      (.mutBorrow rfl hcp hwf (BC.Value.WellFormed.latestFuture hwp hws)) hf)
  case activatedResLoan =>
    intro Γx μ Α Y U inside source child γ β p c f ηs hv hnf hloan hi ih C hΓx hC hμ hΑ hal hw hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan β f) :=
      avl_mutLoan hal.2.1 hal.2.2.2.2.2
    exact .activatedResLoan rfl hnf
      (chainForget.addLive hYα hD hfresh hC hμ hΑ hmlLive
        (.mutLoan rfl (bcwf_resLoan_future hw.2.1)) hloan)
      (ih C rfl hC hμ hΑ hal.2.2.1 ⟨Α_w, hw.2.2.1⟩
        (fun h => hret (by
          simp only [Value.retained]
          exact Multiset.mem_add.mpr (Or.inl h)))
        hYα)
  case ghost =>
    intro Γx μ Α Y U inside source child ηs hv hi ih C hΓx hC hμ hΑ hal hw hret hYα
    subst hΓx
    subst hv
    exact .ghost rfl (ih C rfl hC hμ hΑ hal hw (fun h => hret (by
      simp only [Value.retained]
      exact Multiset.mem_add.mpr (Or.inl h))) hYα)
  case activatedResBorrow =>
    intro Γx μ Α Y U inside source child γ β p f hv hf hi ih C hΓx hC hμ hΑ hal hw hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Value.AllValidLifetimes Γ (.resBorrow γ p β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    exact .activatedResBorrow rfl
      (chainForget.addLive hYα hD hfresh hC hμ hΑ htypeLive hw.1 hf)
      (ih C rfl hC hμ hΑ hal.2.2.1 ⟨Α_w, hw.2.1⟩ (by simpa only [Value.retained] using hret)
        hYα)
  case ifThenElse =>
    intro Γx μ Α Y U inside source child s b τ_i_0 τ hv hc ht ih C hΓx hC hμ hΑ hal hw hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    exact .ifThenElse rfl
      (ih C rfl hC hμ hΑ hal.1 ⟨Α_w, hw.1⟩ (by simpa only [Value.retained] using hret) hYα)
      (chainForget.addLive hYα hD hfresh hC hμ hΑ hal.2.2 hw.2.1 ht)
  case lit =>
    intro _ _ _ Y U inside v q lv hv _ _ _ _ _ _ _ _ _
    exact .lit hv
  case var =>
    intro _ _ _ Y U inside v v_inner name hv hconstraint _ _ _ _ _ _ _ _ _
    exact .var hv hconstraint
  case tuple =>
    intro Γx μ _ Y U inside v vs Ys Us hv hlenY hsumY hfund hlenU hsumU hUs hcomponents ih C hΓx hC hμ
      hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .tuple rfl hlenY hsumY hfund hlenU hsumU hUs (fun i hi hi' hi'' =>
      ih i hi hi' hi'' _ rfl hC hμ hΑ
        (Values.AllValidLifetimes.get hal i hi)
        ⟨Α_w, Values.WellFormed.get hwf i hi⟩
        (not_mem_retained_get hi (by simpa only [Value.retained] using hret))
        (Nat.eq_zero_of_le_zero (((Multiset.count_le_of_le α (lftBudgetSum_ge hi'')).trans
          (Multiset.count_le_of_le α hsumU)).trans_eq hYα)))
  case adt =>
    intro Γx μ _ Y U inside v T T_d n cns αs τs vs ηs γs Γ' Ys Us
      hv hd hshape hlenτ hm hlenvs hclause hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs hfields
      ih C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    refine .adt rfl hd hshape hlenτ hm hlenvs ?_ hnil hγ (by simpa [BC.ExtLftCtx.ext] using hγcs)
      rfl hlenY hlenU hconsY hnconsY hUs ?_
    · intro hc
      obtain ⟨lfts, he, hα, hhead⟩ := hclause hc
      have hall : BC.Value.AllValidLifetimes Γ (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        rw [he] at hal
        refine BC.Value.AllValidLifetimes_adt.mpr ⟨fun β hβ => ?_, hal.2.1⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hβ
        exact BC.LftLiveOptV_ofOpt.mpr (hal.1 _ ha)
      have hwτ : BC.Value.WellFormed D Δ.toBC (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        have h := BC.Value.WellFormed.iff_closed_L.mpr
          ⟨(hwf.weak hD).toBC_closed, (hwf.weak hD).toBC⟩
        subst he
        cases hc
        simp only [Value.toBC] at h
        convert h using 2
        simp [List.map_eq_flatMap]
      exact ⟨lfts, he, hα, chainForget.addLive hYα hD hfresh hC hμ hΑ hall hwτ hhead⟩
    · intro k hk hk' hk''
      -- TODO(exadt-w3): Forgettable-Adt types the fields in `Γ ∪ {μ^? ≤ η⃗}`
      -- (`extendC`), which is not of the form `ext(Γ)` this induction tracks; reviving a
      -- fresh lifetime commutes with `extendC` when the constraints do not mention it
      -- (ExtForgettable metatheory for `Γ ∪ {μ^? ≤ η⃗}`).
      sorry
  case mutBorrow =>
    intro Γx μ _ Y U inside v v_c ℓ β₀ β τ_p_0 τ_p Y₁ hv hY₁ hcs hsub hnf hinner ih C hΓx hC hμ _ hal hwf
      hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hτ_c : BC.Value.AllValidLifetimes Γ v_c.toBC :=
      toBC_allLive (hwf.2.2.2.1.weak hD) hal.2.2.2.2 rfl
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.2.1
    have hsub' := Chain.addLive
      (Γ := (⟨Γ, ∅, C⟩ : BC.ExtLftCtx).kill β) (Γ' := (⟨Γ.addLive α, ∅, C⟩ : BC.ExtLftCtx).kill β)
      (hnfa := (by simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, hC])) (hnfb := (by simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, hC]))
      hD (BC.LftCtx.fresh_kill hfresh)
      (by simp [BC.ExtLftCtx.kill])
      (count_zero_of_le hY₁ hYα)
      (by simp [BC.ExtLftCtx.kill, hC]) (BC.LftCtx.addLive_kill hfresh hne)
      (by simp [BC.ExtLftCtx.kill]) rfl
      BC.LftSet.empty_ne
      (BC.Value.WellFormed.iff_closed_L.mpr ⟨hwf.2.2.2.1.toBC_closed, hwf.2.2.2.1.toBC⟩)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ_c)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1) hsub
    exact .mutBorrow rfl hY₁ hcs hsub' (by simpa only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, Finset.empty_inter, Finset.empty_union] using hnf)
      ((ih C rfl hC hne (BC.LftSet.filterLe_ne_fresh hfresh) hal.2.2.2.2
        ⟨_, hwf.2.2.2.1⟩ (by simpa only [Value.retained] using hret) hYα).change_alpha_wc (filterLe_addLive_kept hfresh))
  case deadMutBorrow =>
    intro Γx μ _ Y U inside v β τ_p_0 τ_p τ_c_0 τ_c ηs hv hnf C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    exact .deadMutBorrow rfl hnf
  case mutLoan =>
    intro Γx μ _ Y U inside v vis ℓ β₀ β τ_f τs hv hforget C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) hal.2.1 hlatest
    obtain ⟨Α_w, hwf⟩ := hwf
    obtain ⟨-, -, -, hwff, hws⟩ := hwf
    exact .mutLoan rfl (chainForget.addLive hYα hD hfresh hC hμ hΑ hall
      (wf_mutLoan_latest (b := some _) hwff hws) hforget)
  case cyclicMutLoan =>
    /- Mirrors `Forgettable-MutableLoan`; a cyclic loan's lifetime Y is optional,
       so the BC image is `mut_loan β (latest τ_f τs)` with `β : Option`. -/
    intro Γx μ _ Y U inside v vis ℓ Α_c β τ_f τs hv hforget C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ (.mutLoan β (latestFuture τ_f τs)) :=
      avl_mutLoan hal.1 hlatest
    obtain ⟨Α_w, hwf⟩ := hwf
    obtain ⟨-, -, -, hwff, hws⟩ := hwf
    exact .cyclicMutLoan rfl (chainForget.addLive hYα hD hfresh hC hμ hΑ hall
      (wf_mutLoan_latest hwff hws) hforget)
  case cyclicMutBorrow =>
    intro Γx μ _ Y U inside v v_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c Y₁ hv hY₁ hcs hsub hin ih C hΓx hC hμ
      hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .cyclicMutBorrow rfl hY₁ hcs
      (Chain.addLive
        (Γ := ⟨Γ, ∅, C⟩) (Γ' := ⟨Γ.addLive α, ∅, C⟩)
        (hnfa := by simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, hC])
        (hnfb := by simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, hC])
        hD hfresh rfl
        (count_zero_of_le hY₁ hYα)
        (by simp [hC]) rfl rfl rfl BC.LftSet.empty_ne hwf.2.2.2.2.2.1
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1) hsub)
      (ih C rfl hC (BC.LftLiveOpt.ne_fresh hfresh hal.1)
        (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.1 γ hγ))
        hal.2.2.2.2.2.2 ⟨_, hwf.2.2.2.1⟩ (by simpa only [Value.retained] using hret)
        (by
          rw [Multiset.count_add, hYα, count_hidden_zero_of hfresh hal.2.2.2.2.2.2
            (by simpa only [Value.retained] using hret)]))
  case virtualMutLoan =>
    intro Γx μ _ Y U inside v v_inner β₀ β τ_f τs hv hforget hinner ih C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) hal.2.1 hlatest
    exact .virtualMutLoan rfl (chainForget.addLive hYα hD hfresh hC hμ hΑ hall
      (wf_mutLoan_latest (b := some _) hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2) hforget)
      (ih C rfl hC hμ hΑ hal.2.2.1 ⟨Α_w, hwf.1⟩ (by simpa only [Value.retained] using hret) hYα)
  case fakeMutLoan =>
    intro Γx μ _ Y U inside v v_inner β hv hallow hinner ih C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .fakeMutLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih C rfl hC hμ hΑ hal.2 ⟨Α_w, hwf⟩ (by simpa only [Value.retained] using hret) hYα)
  case shrLoan =>
    /- `Forgettable-SharedLoan`'s side condition now also allows the loan's
       lifetime to sit below an element of `Α`; that `LftLe` transports by
       `BC.LftLe.addLive_of_ne`, exactly as the deadness disjunct does. -/
    intro Γx μ Α₀ Y U inside v v_inner vis ℓ β hv hallow hinner ih C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.1
    have hΑ' : ∀ b ∈ (if vis = true then insert β Α₀ else Α₀), b ≠ some α := by
      intro b hb
      by_cases hvt : vis = true
      case pos =>
        rw [if_pos hvt] at hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        case inl => exact hne
        case inr => exact hΑ b hb
      case neg =>
        rw [if_neg hvt] at hb
        exact hΑ b hb
    refine .shrLoan rfl (fun hvis => ?_) (ih C rfl hC hμ hΑ' hal.2 ⟨_, hwf.2⟩
      (by simpa only [Value.retained] using hret) hYα)
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (BC.LftDead.addLive_of_ne hfresh hne hdead))
    · exact Or.inr (Or.inr
        ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle⟩)
  case shrBorrow =>
    intro _ _ _ Y U inside v ℓ β₀ τ₀ β τ hv _ _ _ _ _ _ _ _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro _ _ _ Y U inside v β τ₀ τ hv _ _ _ _ _ _ _ _ _
    exact .deadShrBorrow hv
  case box =>
    intro Γx μ _ Y U inside v v_inner hv hinner ih C hΓx hC hμ hΑ hal hwf hret hYα
    subst hΓx
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .box rfl (ih C rfl hC hμ hΑ hal ⟨Α_w, hwf⟩ (by simpa only [Value.retained] using hret) hYα)
  case bot =>
    intro _ _ _ Y U inside v v_inner τ hv _ _ _ _ _ _ _ _ _
    exact .bot hv
  case a => rfl
  case a => rfl
  case a => exact hμ
  case a => exact hΑ
  case a => exact hal
  case a => exact ⟨Α_w, hwf.to_allowDead⟩
  case a => exact hret
  case a => exact hYα

/-! ### Positional typing across the addition of a fresh live lifetime

A derivation of the positional typing may mention the fresh lifetime `α` (dead in `Γ`) in its
intermediate types. The induction therefore concludes at the endings of the target in `Γ`,
which avoid `α`: the chains are padded at both ends by steps relating an ending to its type
(`EndPad.extSubtype_endLifetimes_selfC`) and transported by `Chain.addLive` (whose renaming
handles the intermediate occurrences of `α`). -/

/-- `⟨Γ.ctx + α, Γ.exists, Γ.consumed⟩`: the extended context whose underlying context gets the
    live lifetime `α`. Proof-only. -/
private abbrev addLiveX (Γ : BC.ExtLftCtx) (α : Lifetime) : BC.ExtLftCtx :=
  ⟨Γ.ctx.addLive α, Γ.exists, Γ.consumed⟩

/-- A sub-budget of a budget avoiding `α` avoids `α`. -/
private theorem mcount_zero {α : Lifetime} {Y₁ Y : Multiset Lifetime} (h : Y₁ ≤ Y)
    (hY : Y.count α = 0) : Y₁.count α = 0 :=
  Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le α h).trans_eq hY)

/-- Ending never yields a fresh (hence dead) lifetime. -/
private theorem endLft_ne_fresh {Γ : BC.LftCtx} {α : Lifetime} (h : Γ.fresh α)
    (x : Option Lifetime) : Γ.endLft x ≠ some α := by
  intro he
  have hx := EndPad.endLft_eq_some he
  subst hx
  rw [BC.LftCtx.endLft, if_pos (.mem h.1)] at he
  cases he

/-- An ending avoids a fresh lifetime. -/
private theorem bcEnd_not_mem_fresh {Δ : BC.TyVarCtx} (hD : D.WellFormed) {Γ : BC.LftCtx}
    {α : Lifetime} (h : Γ.fresh α) {τ τ' : BC.Value} (he : τ.EndLifetimes D Γ τ')
    (hw : τ.WellFormed D Δ) : α ∉ τ'.lifetimes := by
  intro hx
  have hx' := EndPad.layoutEquiv_lifetimes_subset
    (he.layoutEquivalent_mapOpt hD (Δ := Δ) hw.toL hw.closed) hx
  rcases BC.Value.mem_lifetimes_mapOpt Γ.endLft τ hx' with h0 | ⟨y, -, hy⟩
  case inl =>
    rw [BC.LftCtx.endLft_none] at h0
    cases h0
  case inr => exact endLft_ne_fresh h _ hy

/-- Ending the shorter side of an outlives relation keeps it. -/
private theorem lftLe_endLft_left {Γ : BC.LftCtx} {a b : Option Lifetime}
    (h : BC.LftLe Γ b a) : BC.LftLe Γ (Γ.endLft b) a := by
  by_cases hb : BC.LftDead Γ b
  case pos =>
    rw [BC.LftCtx.endLft, if_pos hb]
    exact .deadLe .empty
  case neg =>
    rw [BC.LftCtx.endLft, if_neg hb]
    exact h

/-- Ending the longer side of an outlives relation keeps it. -/
private theorem lftLe_endLft_right {Γ : BC.LftCtx} {a b : Option Lifetime}
    (h : BC.LftLe Γ a b) : BC.LftLe Γ a (Γ.endLft b) := by
  by_cases hb : BC.LftDead Γ b
  case pos =>
    rw [BC.LftCtx.endLft, if_pos hb]
    exact .deadLe (BC.LftDead.leDead hb h)
  case neg =>
    rw [BC.LftCtx.endLft, if_neg hb]
    exact h

/-- A member of a filter in `Γ` is a member of the filter in `Γ.addLive α` (`α` fresh). -/
private theorem filterLe_mem_addLive {Γ : BC.LftCtx} {α : Lifetime} (hfresh : Γ.fresh α)
    {μ : Option Lifetime} {Α : BC.LftSet} {β : Option Lifetime}
    (hβ : β ∈ BC.LftSet.filterLe Γ μ Α) : β ∈ BC.LftSet.filterLe (Γ.addLive α) μ Α := by
  have hne := BC.LftSet.filterLe_ne_fresh hfresh β hβ
  obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  obtain ⟨b, rfl, hb⟩ := BC.LftLiveNonempty.iff_exists.mp hl
  exact BC.LftSet.mem_filterLe.mpr ⟨BC.LftLiveNonempty.iff_exists.mpr
    ⟨b, rfl, Finset.mem_insert_of_mem hb⟩, BC.LftLe.addLive_of_ne hfresh hne hle, γ, hγ,
    BC.LftLe.addLive_of_ne hfresh hne hβγ⟩

/-- `Chain.addLive` towards `addLiveX Γ α`. -/
private theorem Chain.addLiveExt {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    {α : Lifetime} {Α : BC.LftSet} {a b : BC.Value}
    (hD : D.WellFormed) (hfr : Γ.ctx.fresh α) (hX : Γ.exists = ∅) (hYα : Y.count α = 0)
    (hC : α ∉ Γ.consumed) (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwa : a.WellFormed D Δ.toBC) (h₀ : α ∉ a.lifetimes) (h₁ : α ∉ b.lifetimes)
    (hnfa : Γ.NoForbidden a) (hnfb : Γ.NoForbidden b)
    (h : Chain D Δ Γ Y Α .regular a b) : Chain D Δ (addLiveX Γ α) Y Α .regular a b :=
  Chain.addLive (Γ' := addLiveX Γ α) hD hfr hX (by rw [LftMultiset.count_ofMultiset]; exact hYα)
    hC rfl rfl rfl hΑ hwa h₀ h₁ hnfa hnfb h

/-- A chain binding nothing in a sealed context is one step. -/
private theorem Chain.toExt_seal {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : Chain D Δ Γ.seal ((0 : Multiset Lifetime) : LftMultiset) Α m a b)
    (hnf : Γ.seal.NoForbidden a) : BC.ExtSubtype D Δ.toBC Γ.seal Α m a b := by
  refine (Chain.induction (fun c => c = a ∨ BC.ExtSubtype D Δ.toBC Γ.seal Α m a c) h
    (Or.inl rfl) ?_).elim (fun he => by subst he; exact .refl rfl rfl hnf) id
  intro X hX c d hcd hc
  have hX0 : X = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ => by
    have := hX γ hγ
    simp [LftMultiset.count_ofMultiset] at this
  subst hX0
  rw [Chain.empty_ctx] at hcd
  rcases hc with rfl | hac
  · exact Or.inr hcd
  · exact Or.inr (BC.ExtSubtype.trans_seal hac hcd)

/-- Two steps through an intermediate type mentioning `α`, in a sealed context, transported to
    `addLiveX Γ α`. -/
private theorem extSubtype2_addLive {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {α : Lifetime}
    {Α : BC.LftSet} {a b c : BC.Value}
    (hD : D.WellFormed) (hfr : Γ.ctx.fresh α) (hX : Γ.exists = ∅) (hC : α ∉ Γ.consumed)
    (hΑ : ∀ β ∈ Α, β ≠ some α) (hwa : a.WellFormed D Δ.toBC)
    (h₀ : α ∉ a.lifetimes) (h₂ : α ∉ c.lifetimes)
    (hnfa : Γ.NoForbidden a) (hnfc : Γ.NoForbidden c)
    (hab : BC.ExtSubtype D Δ.toBC Γ.seal Α .regular a b)
    (hbc : BC.ExtSubtype D Δ.toBC Γ.seal Α .regular b c) :
    BC.ExtSubtype D Δ.toBC (addLiveX Γ α).seal Α .regular a c := by
  have hCs : α ∉ Γ.seal.consumed := by
    simp only [BC.ExtLftCtx.seal, BC.ExtLftCtx.forbidden, hX, Finset.empty_union]
    exact hC
  have hch := Chain.addLiveExt (Γ := Γ.seal) (Y := 0) hD hfr rfl (by simp) hCs hΑ hwa h₀ h₂
    (EndPad.noForbidden_seal hnfa) (EndPad.noForbidden_seal hnfc)
    (Chain.cons hab (Chain.of_ext hbc))
  exact Chain.toExt_seal (Γ := addLiveX Γ α) hch (EndPad.noForbidden_seal hnfa)

/-- HasType-Bot across the addition of a fresh live lifetime, at an ending of its target. -/
private theorem HasTypeY.addLiveBot {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {α : Lifetime}
    {Α : BC.LftSet} {Y U Y₁ : Multiset Lifetime} {v : Value} {τ_b τ'_b τ' : BC.Value}
    {X : Finset Lifetime}
    (hfr : Γ.ctx.fresh α) (hX : Γ.exists = ∅) (hC : α ∉ Γ.consumed) (hYα : Y.count α = 0)
    (hΑ : ∀ β ∈ Α, β ≠ some α) (hww : v.WeakWellFormed D Δ) (h₀ : α ∉ v.toBC.lifetimes)
    (hYX : Y₁ + X.val ≤ U) (hYh : Y₁ + X.val ≤ v.hiddenOf)
    (hcons : (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅)
    (hch : Chain D Δ Γ Y₁ Α .regular v.toBC τ')
    (hforg : BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ')
    (hcompat : BC.Compat D τ' τ_b)
    (hforgU : Forgettable₀ D Δ (.ext Γ.ctx) Α false v)
    (hct : CompatType D v τ_b) (hnf : Γ.NoForbidden v.toBC) (hbb : BC.Compat D τ_b τ'_b) :
    HasTypeY D Δ (addLiveX Γ α) Α Y U v (.bot τ'_b) := by
  -- TODO(exadt-w3): HasType-Bot across `addLive α`. The chain `v.toBC ≤* τ'` and the BC
  -- forgettability of `τ'` (in `Γ[exists := Γ.exists ∪ X]`) transport after renaming `α` away
  -- along `swap(α, δ)` as in `chainForget.addLive` (keeping `τ' ~ τ_b` by
  -- `Compat.substLifetimes`), but `chainForget.addLive` is stated for `ext(Γ)` of an LLBCα
  -- context with `AllValidLifetimes` of the image; and the LLBCα forgettability, in
  -- `ext(Γ.ctx)` at `hidden(v)` (HasType-Bot), transports by `Forgettable.addLive` only with
  -- `Value.WellFormed` / `AllValidLifetimes` of `v`. Missing: the chain / BC transport in a
  -- context `⟨Γ, ∅, C⟩` with `α ∉ C` (possibly `kill(Γ, α₀)`), and the forgettability
  -- transport from the weak well-formedness of `v`.
  sorry

/-- **Positional typing across the addition of a fresh live lifetime**, at the endings of the
    target. Induction on the typing, in contexts binding nothing whose consumed lifetimes and
    budgets avoid `α`, for a value whose image avoids `α`. -/
private theorem HasTypeY.addLive {Δ : TyVarCtx} (hD : D.WellFormed) {α : Lifetime} :
    ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value}
      {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U v τ →
      Γ.ctx.fresh α → Γ.exists = ∅ → α ∉ Γ.consumed → Y.count α = 0 → U ≤ Y →
      (∀ β ∈ Α, β ≠ some α) → v.WeakWellFormed D Δ → α ∉ v.toBC.lifetimes → α ∉ v.hiddenOf →
      ∀ {τ_e : BC.Value}, τ.EndLifetimes D Γ.ctx τ_e →
        HasTypeY D Δ (addLiveX Γ α) Α Y U v τ_e := by
  intro Γ Α Y U v τ h
  induction h with
  | exact ht hY hnf =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have hnfe : _ := hnf.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hend hwbc hx
    exact .tail (Y₂ := 0) (.exact rfl hY hnf)
      (Chain.addLiveExt hD hfr hX (by simp) hC hΑ hwbc h₀ (bcEnd_not_mem_fresh hD hfr hend hwbc)
        hnf hnfe (Chain.of_ext (EndPad.extSubtype_endLifetimes_selfC hD (fun _ hx => hx) _
          .regular hwbc hnf hend).2))
      (by simp) (by simp) hUY (by simp) (by simp) hnfe
  | tail hsub hch hY hU hU₁ hbind hcons hnf ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have hwτ := (hsub.toChain hX).wf_fwd hD hwbc
    have hwτ' := hch.wf_fwd hD hwτ
    obtain ⟨τm, hτm⟩ := BC.Value.exists_endLifetimes hD _ _ hwτ
    have hnfτ := hsub.noForbidden_target
    have hnfm : _ := hnfτ.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hτm hwτ hx
    have hnfe : _ := hnf.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hend hwτ' hx
    exact .tail (ih hfr hX hC (mcount_zero ((Multiset.le_add_right _ _).trans hY) hYα) hU₁ hΑ
        hww h₀ hhv hτm)
      (Chain.addLiveExt hD hfr hX (mcount_zero ((Multiset.le_add_left _ _).trans hY) hYα) hC hΑ
        (hτm.wf_fwd hD hwτ) (bcEnd_not_mem_fresh hD hfr hτm hwτ)
        (bcEnd_not_mem_fresh hD hfr hend hwτ') hnfm hnfe
        (Chain.cons (EndPad.extSubtype_endLifetimes_selfC hD (fun _ hx => hx) _ .regular hwτ
            hnfτ hτm).1
          (hch.snoc (EndPad.extSubtype_endLifetimes_selfC hD (fun _ hx => hx) _ .regular hwτ'
            hnf hend).2)))
      hY hU hU₁ hbind hcons hnfe
  | tuple hs ht hlen hlenY hsum hfund hlenU hsumU hUs hall ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs ht
    obtain ⟨τs', rfl, hlenτ, hallτ⟩ := EndPad.bcEnd_tuple_inv hend
    refine .tuple rfl rfl (by omega) hlenY hsum hfund hlenU hsumU hUs
      (fun i hi hi' hi'' hi''' => ?_)
    have hsumα : (lftBudgetSum _).count α = 0 := mcount_zero (hsumU.trans hUY) hYα
    refine ih i hi (by omega) hi'' hi''' hfr hX ?_
      (mcount_zero ((lftBudgetSum_ge hi'').trans hsum) hYα) (hUs i hi''' hi'') hΑ
      (Values.WeakWellFormed.get hww (List.getElem?_eq_getElem hi)) ?_
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (u := .tuple _) (e := .field i)
        (List.getElem?_eq_getElem hi) hx)) (hallτ i (by omega))
    · simp only [BC.ExtLftCtx.withConsumed, Finset.mem_union, Multiset.mem_toFinset, not_or]
      refine ⟨hC, fun hm => ?_⟩
      have := Multiset.count_pos.mpr (Multiset.mem_of_le (lftBudgetSumExcept_le_sum _ i) hm)
      omega
    · intro hx
      apply h₀
      simp only [Value.toBC, BC.Value.lifetimes]
      exact BC.Values.mem_lifetimes_of_mem (List.mem_map_of_mem (List.getElem_mem hi)) hx
  | @cons Γ Α Y U _ _ T n αs? τs υs ηs τs' Ys Us hs ht hlen hlenY hsum hfund hlenU hsumU
      hUs hall ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.adt T n true αs? τs υs ηs) (.cons T n τs τs') :=
      .cons rfl rfl hlen hlenY hsum hfund hlenU hsumU hUs hall
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hnfT := horig.noForbidden_target
    obtain ⟨τs₂, τs'', rfl, ⟨hlenτ₂, hcompτ₂⟩, hlenf, hallf⟩ := EndPad.bcEnd_cons_inv hend
    have hnew : HasTypeY D Δ (addLiveX Γ α) Α Y U (.adt T n true αs? τs υs ηs)
        (.cons T n τs τs'') := by
      refine .cons rfl rfl (by omega) hlenY hsum hfund hlenU hsumU hUs
        (fun k hk hk' hk'' hk''' => ?_)
      refine ih k hk (by omega) hk'' hk''' hfr hX ?_
        (mcount_zero ((lftBudgetSum_ge hk'').trans hsum) hYα) (hUs k hk''' hk'') hΑ
        (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hk)) ?_
        (fun hx => hhv (Value.mem_hiddenOf_of_childAt (u := .adt _ _ _ _ _ _ _) (e := .field k)
          (List.getElem?_eq_getElem hk) hx)) (hallf k (by omega))
      · simp only [BC.ExtLftCtx.withConsumed, Finset.mem_union, Multiset.mem_toFinset,
          List.mem_toFinset, not_or]
        refine ⟨⟨hC, fun hη => hhv (Value.mem_hiddenOf_adt_own hη)⟩, fun hm => ?_⟩
        have hsumα : (lftBudgetSum Us).count α = 0 := mcount_zero (hsumU.trans hUY) hYα
        have := Multiset.count_pos.mpr (Multiset.mem_of_le (lftBudgetSumExcept_le_sum _ k) hm)
        omega
      · intro hx
        apply h₀
        simp only [Value.toBC, BC.Value.lifetimes]
        exact BC.Values.mem_lifetimes_of_mem (List.mem_map_of_mem (List.getElem_mem hk)) hx
    have hwX : (BC.Value.cons T n τs τs'').WellFormed D Δ.toBC :=
      (BC.Value.EndLifetimes.cons rfl rfl rfl (fun j _ => BC.Compat.refl rfl) hlenf hallf).wf_fwd
        hD hwT
    have hwY := hend.wf_fwd hD hwT
    have hnfY : (addLiveX Γ α).NoForbidden (.cons T n τs₂ τs'') :=
      hnfT.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hend hwT hx
    have hlt : (BC.Value.cons T n τs τs'').lifetimes = (BC.Value.cons T n τs₂ τs'').lifetimes := by
      simp only [BC.Value.lifetimes]
    have hstep := BC.ExtSubtype.of_layout (Γ := addLiveX Γ α) hD
      (.cons rfl rfl hlenτ₂ hcompτ₂ rfl (fun k _ => .refl rfl)) hwX.closed hwY.closed hwX.toL
      hwY.toL Α .regular hX (by rw [BC.ExtLftCtx.NoForbidden, hlt]; exact hnfY) hnfY
    exact HasTypeY.tail_ext hnew hUY hstep.1 hnfY
  | fold =>
    intro _ _ _ _ _ _ _ _ _ _ _
    -- TODO(exadt-w3): HasType-Fold across `addLive α`, at an ending `T⟨α⃗'_e⟩⟨τ⃗'_e⟩` of the
    -- folded target. The fields are typed at `σ(field_k)` and the induction hypothesis only
    -- types them at endings of these; missing: the fields' typings at the field types of the
    -- ended arguments (`T_d.fieldTypes n α⃗'_e τ⃗'_e η⃗`), or a retyping of the folded value at
    -- `T⟨α⃗'⟩⟨τ⃗'⟩` in `addLive(Γ, α)` followed by the ending step (as for HasType-Cons).
    sorry
  | cyclicMutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _
    -- TODO(exadt-w3): HasType-CyclicMutableBorrow across `addLive α`. As HasType-MutableBorrow,
    -- except the content typing `has_type(Γ, ∅, v_c, τ'_c)` must be transported by the
    -- induction hypothesis, which needs `α ∉ lifetimes(toBC(v_c))`: the image of a cyclic
    -- mutable borrow does not contain `toBC(v_c)`, so this is not given by `h₀`; missing:
    -- `α ∉ lifetimes(toBC(v_c))` from the weak well-formedness (or `AllValidLifetimes`).
    sorry
  | @mutBorrow Γ Α Y U Y_c U_c _ _ ℓ α₀ a β τ_p_0 τ_p τ'_p τ'_c v_c hs ht hge hnfαβ hsub hnfp
      hnfp' hYc hUc hUcY hdisj hchild ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.mutBorrow ℓ α₀ a τ_p_0 τ_p v_c) (.mutBorrow β τ'_p τ'_c) :=
      .mutBorrow rfl rfl hge hnfαβ hsub hnfp hnfp' hYc hUc hUcY hdisj hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwp' := (BC.Value.WellFormed.mutBorrow_iff.mp hwT).2.1
    have hwp : BC.Value.WellFormed D Δ.toBC τ_p := hww.2.2.1
    obtain ⟨τ'_pe, τ'_ce, rfl, hpe', hce'⟩ := EndPad.bcEnd_mutBorrow_inv hend
    simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or] at h₀
    have hnfpe' := hnfp'.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe' hwp' hx
    have hchild' := ih hfr hX hC (mcount_zero hYc hYα) hUcY
      (fun γ hγ => BC.LftSet.filterLe_ne_fresh hfr γ hγ) hww.2.1 h₀.2
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (e := .deref) rfl hx)) hce'
    refine .mutBorrow rfl rfl
      (BC.LftLe.addLive_of_ne hfr (endLft_ne_fresh hfr β) (lftLe_endLft_left hge))
      ⟨hnfαβ.1, EndPad.notForbidden_endLft hnfαβ.2⟩
      (extSubtype2_addLive hD hfr hX hC BC.LftSet.empty_ne (hpe'.wf_fwd hD hwp')
        (bcEnd_not_mem_fresh hD hfr hpe' hwp') h₀.1.2 hnfpe' hnfp
        (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) (fun _ hx => hx) ∅ .regular hwp'
          (EndPad.noForbidden_seal hnfp') hpe').1 hsub)
      hnfp hnfpe' hYc hUc hUcY (EndPad.inter_eq_empty_of_subset hdisj ?_) ?_
    · refine Finset.union_subset_union (Finset.union_subset_union
        (EndPad.optLftSet_subset fun x hx => ?_) (Finset.Subset.refl _))
        (EndPad.bcEnd_lifetimes_subset hD hpe' hwp')
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (EndPad.endLft_eq_some hx.symm).symm
    · refine HasTypeY.retarget_alpha hchild' hUcY
        (S := Y_c.toFinset ∪ Γ.consumed ∪ v_c.hiddenOf.toFinset) hX ?_ ?_ ?_ ?_
      · intro γ hγ
        simp [hγ]
      · intro γ hγ
        simp [hγ]
      · intro γ hγ
        simp [hγ]
      · intro γ hγ
        exact Or.inr (Or.inl (filterLe_mem_addLive hfr hγ))
  | @resLoan Γ Α Y U Y_c U_c _ _ ℓ α₀ β₀ a a' b b' vis τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c hs ht hge
      hle hnf4 hsubp hsubf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hchild ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.resLoan true ℓ α₀ a τ_p v_c vis β₀ b τ_f τ_s)
        (.resLoan a' τ'_p τ'_c b' τ'_f) :=
      .resLoan rfl rfl hge hle hnf4 hsubp hsubf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwT' := BC.Value.WellFormed.resLoan_iff.mp hwT
    have hwp : BC.Value.WellFormed D Δ.toBC τ_p := hww.2.2.2.1
    have hwlf : (latestFuture τ_f τ_s).WellFormed D Δ.toBC := by
      rcases List.mem_cons.mp (latestFuture_mem τ_f τ_s) with he | hm
      · rw [he]
        exact hww.2.2.2.2.1
      · exact (hww.2.2.2.2.2 _ hm).1
    obtain ⟨τ'_pe, τ'_ce, τ'_fe, rfl, hpe', hce', hfe'⟩ := EndPad.bcEnd_resLoan_inv hend
    simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or] at h₀
    have hnfpe' := hnfp'.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe' hwT'.2.2.1 hx
    have hnffe' := hnff'.of_subset fun _ hx =>
      EndPad.bcEnd_lifetimes_subset hD hfe' hwT'.2.2.2.2.1 hx
    have hchild' := ih hfr hX hC (mcount_zero hYc hYα) hUcY
      (fun γ hγ => BC.LftSet.filterLe_ne_fresh hfr γ hγ) hww.1 h₀.1.1.2
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (e := .loan) rfl hx)) hce'
    have hbne : b ≠ some α := fun he => h₀.1.2 (by
      subst he
      simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    refine .resLoan rfl rfl
      (BC.LftLe.addLive_of_ne hfr (endLft_ne_fresh hfr a') (lftLe_endLft_left hge))
      (BC.LftLe.addLive_of_ne hfr hbne (lftLe_endLft_right hle))
      ⟨hnf4.1, EndPad.notForbidden_endLft hnf4.2.1, hnf4.2.2.1,
        EndPad.notForbidden_endLft hnf4.2.2.2⟩
      (extSubtype2_addLive hD hfr hX hC BC.LftSet.empty_ne (hpe'.wf_fwd hD hwT'.2.2.1)
        (bcEnd_not_mem_fresh hD hfr hpe' hwT'.2.2.1) h₀.1.1.1.2 hnfpe' hnfp
        (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) (fun _ hx => hx) ∅ .regular
          hwT'.2.2.1 (EndPad.noForbidden_seal hnfp') hpe').1 hsubp)
      (extSubtype2_addLive hD hfr hX hC hΑ hwlf h₀.2
        (bcEnd_not_mem_fresh hD hfr hfe' hwT'.2.2.2.2.1) hnff hnffe' hsubf
        (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) (fun _ hx => hx) Α .regular
          hwT'.2.2.2.2.1 (EndPad.noForbidden_seal hnff') hfe').2)
      hnfp hnfpe' hnff hnffe' hYc hUc hUcY (EndPad.inter_eq_empty_of_subset hdisj ?_) ?_
    · refine Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (EndPad.optLftSet_subset fun x hx => ?_) (Finset.Subset.refl _))
        (EndPad.bcEnd_lifetimes_subset hD hpe' hwT'.2.2.1)) (Finset.Subset.refl _))
        (EndPad.bcEnd_lifetimes_subset hD hfe' hwT'.2.2.2.2.1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with hx | hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl (EndPad.endLft_eq_some hx.symm).symm)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr (EndPad.endLft_eq_some hx.symm).symm))
    · refine HasTypeY.retarget_alpha hchild' hUcY
        (S := Y_c.toFinset ∪ Γ.consumed ∪ v_c.hiddenOf.toFinset) hX ?_ ?_ ?_ ?_
      · intro γ hγ
        simp [hγ]
      · intro γ hγ
        simp [hγ]
      · intro γ hγ
        simp [hγ]
      · intro γ hγ
        exact Or.inr (Or.inl (filterLe_mem_addLive hfr hγ))
  | shrLoanHidden hs hchild ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs
    simp only [Value.toBC] at h₀
    exact .shrLoanHidden rfl (ih hfr hX hC hYα hUY hΑ hww h₀
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (e := .loan) rfl hx)) hend)
  | ghost hs hchild ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs
    simp only [Value.toBC] at h₀
    exact .ghost rfl (ih hfr hX hC hYα hUY hΑ hww h₀
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (e := .loan) rfl hx)) hend)
  | box hs ht hchild ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs ht
    obtain ⟨τ'', rfl, hendτ⟩ := EndPad.bcEnd_box_inv hend
    simp only [Value.toBC, BC.Value.lifetimes] at h₀
    exact .box rfl rfl (ih hfr hX hC hYα hUY hΑ hww h₀
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (e := .deref) rfl hx)) hendτ)
  | bot ht hYX hYh hcons hch hforg hcompat hforgU hct hnf =>
    intro hfr hX hC hYα hUY hΑ hww h₀ _ τ_e hend
    subst ht
    obtain ⟨τ_b', rfl, hbb'⟩ := EndPad.bcEnd_bot_inv hend
    exact HasTypeY.addLiveBot hfr hX hC hYα hΑ hww h₀ hYX hYh hcons hch hforg hcompat hforgU hct
      hnf hbb'
  | @ifThenElseTrue Γ Α Y U Y_v U_v _ v _ τ_i_0 τ τ'' s hs ht hYv hUv hUvY hdisj hnfτ hchild
      ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.ifThenElse s true v τ_i_0 τ) (.ifThenElse s τ'' τ) :=
      .ifThenElseTrue rfl rfl hYv hUv hUvY hdisj hnfτ hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwT' := BC.Value.WellFormed.ifThenElse_iff.mp hwT
    have hwτ : BC.Value.WellFormed D Δ.toBC τ := hww.2.1
    simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or, reduceIte] at h₀
    have hwτ'' := hwT'.2.1
    obtain ⟨τ''e, τe₂, rfl, hend'', hτe₂⟩ := EndPad.bcEnd_ifThenElse_inv hend
    have hwe := hend''.wf_fwd hD hwτ''
    have hce : BC.Compat D τ'' τ''e := (hend''.wellFormedL_compat hD hwτ''.closed).2 hwτ''.toL
    have hchild' := ih hfr hX hC (mcount_zero hYv hYα) hUvY hΑ hww.1 h₀.1
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (e := .ifThenElse) rfl hx)) hend''
    have hnfe : _ := (hchild.noForbidden_target).of_subset fun _ hx =>
      EndPad.bcEnd_lifetimes_subset hD hend'' hwτ'' hx
    have hwX : (BC.Value.ifThenElse s τ''e τ).WellFormed D Δ.toBC :=
      BC.Value.WellFormed.ifThenElse_iff.mpr ⟨hce.symm.trans hwT'.1, hwe, hwτ⟩
    have hnfX : Γ.NoForbidden (.ifThenElse s τ''e τ) := by
      refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hnfe.not_mem hx
      · exact hnfτ.not_mem hx
    have hnfY : Γ.NoForbidden (.ifThenElse s τ''e τe₂) :=
      horig.noForbidden_target.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hend hwT hx
    have hα₀X : α ∉ (BC.Value.ifThenElse s τ''e τ).lifetimes := by
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨bcEnd_not_mem_fresh hD hfr hend'' hwτ'', h₀.2⟩
    have hstep : BC.ExtSubtype D Δ.toBC Γ Α .regular (.ifThenElse s τ''e τ)
        (.ifThenElse s τ''e τe₂) := .ifThenElse rfl rfl (.refl rfl rfl hnfe) (EndPad.extSubtype_endLifetimes_selfC hD (fun _ hx => hx) Α .regular hwτ hnfτ hτe₂).2
    exact .tail (Y₂ := 0) (.ifThenElseTrue rfl rfl hYv hUv hUvY hdisj hnfτ hchild')
      (Chain.addLiveExt hD hfr hX (by simp) hC hΑ hwX hα₀X
        (bcEnd_not_mem_fresh hD hfr hend hwT) hnfX hnfY (Chain.of_ext hstep))
      (by simp) (by simp) hUY (by simp) (by simp) hnfY
  | @ifThenElseFalse Γ Α Y U Y_v U_v _ v _ τ_i_0 τ τ'' s hs ht hYv hUv hUvY hdisj hnfτ hchild
      ih =>
    intro hfr hX hC hYα hUY hΑ hww h₀ hhv τ_e hend
    subst hs ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.ifThenElse s false v τ_i_0 τ) (.ifThenElse s τ τ'') :=
      .ifThenElseFalse rfl rfl hYv hUv hUvY hdisj hnfτ hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwT' := BC.Value.WellFormed.ifThenElse_iff.mp hwT
    have hwτ : BC.Value.WellFormed D Δ.toBC τ := hww.2.1
    simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union, not_or, reduceIte,
      Bool.false_eq_true] at h₀
    have hwτ'' := hwT'.2.2
    obtain ⟨τe₂, τ''e, rfl, hτe₂, hend''⟩ := EndPad.bcEnd_ifThenElse_inv hend
    have hwe := hend''.wf_fwd hD hwτ''
    have hce : BC.Compat D τ'' τ''e := (hend''.wellFormedL_compat hD hwτ''.closed).2 hwτ''.toL
    have hchild' := ih hfr hX hC (mcount_zero hYv hYα) hUvY hΑ hww.1 h₀.2
      (fun hx => hhv (Value.mem_hiddenOf_of_childAt (e := .ifThenElse) rfl hx)) hend''
    have hnfe : _ := (hchild.noForbidden_target).of_subset fun _ hx =>
      EndPad.bcEnd_lifetimes_subset hD hend'' hwτ'' hx
    have hwX : (BC.Value.ifThenElse s τ τ''e).WellFormed D Δ.toBC :=
      BC.Value.WellFormed.ifThenElse_iff.mpr ⟨hwT'.1.trans hce, hwτ, hwe⟩
    have hnfX : Γ.NoForbidden (.ifThenElse s τ τ''e) := by
      refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hnfτ.not_mem hx
      · exact hnfe.not_mem hx
    have hnfY : Γ.NoForbidden (.ifThenElse s τe₂ τ''e) :=
      horig.noForbidden_target.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hend hwT hx
    have hα₀X : α ∉ (BC.Value.ifThenElse s τ τ''e).lifetimes := by
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      exact ⟨h₀.1, bcEnd_not_mem_fresh hD hfr hend'' hwτ''⟩
    have hstep : BC.ExtSubtype D Δ.toBC Γ Α .regular (.ifThenElse s τ τ''e)
        (.ifThenElse s τe₂ τ''e) := .ifThenElse rfl rfl (EndPad.extSubtype_endLifetimes_selfC hD (fun _ hx => hx) Α .regular hwτ hnfτ hτe₂).2 (.refl rfl rfl hnfe)
    exact .tail (Y₂ := 0) (.ifThenElseFalse rfl rfl hYv hUv hUvY hdisj hnfτ hchild')
      (Chain.addLiveExt hD hfr hX (by simp) hC hΑ hwX hα₀X
        (bcEnd_not_mem_fresh hD hfr hend hwT) hnfX hnfY (Chain.of_ext hstep))
      (by simp) (by simp) hUY (by simp) (by simp) hnfY

/-- Typing transports to a context with a fresh live lifetime that occurs neither in the
    image of the value, nor in the type, nor among the bindable hidden lifetimes of the
    value: `HasTypeY.addLive` at an ending of the type, followed by one step back to the type
    (transported by `Chain.addLive`). -/
private theorem HasType.addLive_of_not_mem {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α) (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hww : v.WeakWellFormed D Δ) (hhid : α ∉ v.hiddenOf)
    (h₀ : α ∉ v.toBC.lifetimes) (h₁ : α ∉ τ.lifetimes)
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (Γ.addLive α) Α v τ := by
  have hwbc := Value.WeakWellFormed.toBCWF hww hD
  have hwτ := h.toChain.wf_fwd hD hwbc
  obtain ⟨τe, hτe⟩ := BC.Value.exists_endLifetimes hD Γ τ hwτ
  have h' := HasTypeY.addLive hD h hfresh rfl (Finset.notMem_empty α)
    (Multiset.count_eq_zero.mpr hhid) le_rfl hΑ hww h₀ hhid hτe
  have hnf : (BC.ExtLftCtx.ext Γ).NoForbidden τ := BC.ExtLftCtx.noForbidden_ext _ _
  exact .tail (Y₂ := 0) h'
    (Chain.addLiveExt (Γ := .ext Γ) hD hfresh rfl (by simp) (Finset.notMem_empty α) hΑ
      (hτe.wf_fwd hD hwτ) (bcEnd_not_mem_fresh hD hfresh hτe hwτ) h₁
      (BC.ExtLftCtx.noForbidden_ext _ _) hnf
      (Chain.of_ext (EndPad.extSubtype_endLifetimes_selfC hD (fun _ hx => hx) Α .regular hwτ hnf
        hτe).1))
    (by simp) (by simp) le_rfl (by simp) (by simp) (BC.ExtLftCtx.noForbidden_ext _ _)

/-- Typing transports to an extended lifetime context: exact conversion is
    context-free, and the typing transports by `HasType.addLive_of_not_mem` once the fresh
    lifetime is known to occur in neither side nor among the bindable hidden lifetimes of
    the value (which are live). -/
private theorem HasType.addLive {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Lifetime} {Α Α_w : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ)
    (hret : α ∉ v.retained)
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (Γ.addLive α) Α v τ := by
  have hv := toBC_allLive (hwf.weak hD) hal rfl
  exact HasType.addLive_of_not_mem hD hfresh hΑ (hwf.weak hD)
    (not_mem_hiddenOf (fun hx => hfresh.1 (Value.hiddenAdt_live hal α hx)) hret)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hv)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ) h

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

private theorem filterLe_addLive_retargetHidden {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} {S : Finset Lifetime} (hfresh : Γ.fresh α) :
    AlphaRetargetHidden (Γ.addLive α) S (BC.LftSet.filterLe Γ μ Α)
      (BC.LftSet.filterLe (Γ.addLive α) μ Α) := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  have hne := BC.LftLiveOpt.ne_fresh hfresh hv.valid
  have hv' : BC.LftLiveNonempty (Γ.addLive α) β := by
    rcases β with _ | b
    · exact hv.elim
    · exact BC.LftLive.addLive hv
  exact Or.inr (Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv', BC.LftLe.addLive_of_ne hfresh hne hle,
    γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hβγ⟩))

/-- Adding a fresh live lifetime preserves the coverage conjunct of the cyclic
    clauses, as for the hidden shared loan's justification. -/
private theorem CyclicCover.addLive {Γ : LftCtx} {α : Lifetime}
    {Α Α_c : BC.LftSet} {allowDead : Bool} (hfresh : Γ.fresh α)
    (hne : ∀ γ ∈ Α_c, γ ≠ some α) (h : CyclicCover Γ Α Α_c allowDead) :
    CyclicCover (Γ.addLive α) Α Α_c allowDead := by
  intro g hg
  rcases h g hg with hdead | ⟨γ, hγ, hle, hnd⟩
  · exact Or.inl ⟨hdead.1, BC.LftDead.addLive_of_ne hfresh (hne _ hg) hdead.2⟩
  · exact Or.inr ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh (hne _ hg) hle,
      fun hd => hnd ((BC.Ctx.Le.addLive_rev α).lftDead hd)⟩

/-- `BC.ExtSubtype.addLive` in `ext(Γ)`. -/
private theorem extSubtype_addLive_ext {Δ : TyVarCtx} {Γ : LftCtx} {α : Lifetime}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α) (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormed D Δ.toBC)
    (h₀ : BC.Value.AllValidLifetimes Γ τ₀) (h₁ : BC.Value.AllValidLifetimes Γ τ₁)
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α m τ₀ τ₁) :
    BC.ExtSubtype D Δ.toBC (.ext (Γ.addLive α)) Α m τ₀ τ₁ :=
  BorrowCheck.BC.ExtSubtype.addLive_ext hD hfresh hm hΑ hw₀
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh h₀)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh h₁) h

/-- `BC.ExtSubtype.addLive` for a pinned view (budget `Lifetime`). -/
private theorem pinned_addLive {Δ : TyVarCtx} {Γ : LftCtx} {α : Lifetime}
    {m : BC.ExtSubtypeMode} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α) (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α)
    (hw₀ : τ₀.WellFormed D Δ.toBC)
    (h₀ : BC.Value.AllValidLifetimes Γ τ₀) (h₁ : BC.Value.AllValidLifetimes Γ τ₁)
    (h : Pin D Δ (.ext Γ) ∅ m τ₀ τ₁) :
    Pin D Δ (.ext (Γ.addLive α)) ∅ m τ₀ τ₁ := by
  obtain ⟨n, τs, Xs, ms, h0, hn, hms, hsteps⟩ := Pin.toSteps h
  subst h0 hn
  obtain ⟨δ, -, -, hδα, hδms, -, hstep, ha, hb⟩ := steps_addLive (m := m) (Γ := .ext Γ)
    (Γ' := .ext (Γ.addLive α)) (hnf₀ := (BC.ExtLftCtx.noForbidden_ext _ _)) hD hfresh rfl (Finset.notMem_empty α) rfl rfl
    rfl BC.LftSet.empty_ne ∅ hw₀
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh h₀) hsteps
  -- the renamed step modes are step modes of `m` in the revived context: a longer mode
  -- `shared-exists(α)` (above a dead `ρ`, as `α` is dead in `Γ`) becomes `shared-exists(δ)`
  have hmode : ∀ i, Pin.StepMode (.ext (Γ.addLive α)) m
      ((ms i).substLifetimes (Equiv.swap α δ)) := by
    intro i
    have hfixρ : ∀ ρ : Option Lifetime, (∀ r, ρ = some r → r ≠ δ) → ρ ≠ some α →
        ρ.map (Equiv.swap α δ) = ρ := by
      intro ρ hρδ hρα
      rcases ρ with _ | x
      case none => rfl
      case some =>
        have hxα : x ≠ α := fun he => hρα (he ▸ rfl)
        simp only [Option.map_some, Equiv.swap_apply_of_ne_of_ne hxα (hρδ x rfl)]
    rcases hms i with hmi | ⟨ρ, μ, hmρ, hmμ, hρμ⟩
    case inl =>
      refine Or.inl ?_
      rw [hmi]
      cases m with
      | regular => rfl
      | fnptr => rfl
      | sharedStrict => rfl
      | sharedExists ρ =>
        simp only [BC.ExtSubtypeMode.substLifetimes]
        rw [hfixρ ρ (fun r hr => hδms i r (hmi ▸ hr ▸ rfl)) (hm ρ rfl)]
    case inr =>
      refine Or.inr ⟨ρ, μ.map (Equiv.swap α δ), hmρ, by rw [hmμ]; rfl, ?_⟩
      have hρα := hm ρ hmρ
      by_cases hμα : μ = some α
      case pos =>
        subst hμα
        have hdead : BC.LftDead Γ ρ := BC.LftDead.leDead (.mem hfresh.1) hρμ
        exact .deadLe (BC.LftDead.addLive_of_ne hfresh hρα hdead)
      case neg =>
        rw [hfixρ μ (fun r hr => hδms i r (hmμ ▸ hr ▸ rfl)) hμα]
        exact BC.LftLe.addLive_of_ne hfresh hρα hρμ
  have hall : ∀ i : Fin (n + 1), Pin D Δ (.ext (Γ.addLive α)) ∅ m
      ((τs 0).substLifetimes (Equiv.swap α δ)) ((τs i).substLifetimes (Equiv.swap α δ)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ i ih => exact ih.trans (.of_stepMode (hmode i) (hstep i))
  exact Pin.cons ha (Pin.snoc (hall _) (hb (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh h₁)
    (BC.ExtLftCtx.noForbidden_ext _ _)))

/-- A well-formed function pointer stays well formed when a fresh lifetime
    is added as live. -/
private theorem Value.WellFormed.fnPtr_addLive {Δ : TyVarCtx} {Γ : LftCtx}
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
  obtain ⟨f_d, hf, hlτ, -, -, -, -, -, -, -, hwfs, -, -, -, -, -, hpin, hw₀, -⟩ :=
    id h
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
  -- the signature condition, at valid arguments and opening lifetimes avoiding `α`
  have hsig : FnPtrSig D Δ (Γ.addLive α) false f_d τs τ_fn_0 := by
    obtain ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hκv⟩ :=
      (h.fnPtr_sig0 hf).validArgs hD hf hlτ hwfs hτv hw₀ hv₀
    let K : Finset BC.Lifetime := κs.toFinset.biUnion (fun κ => κ.toList.toFinset)
    obtain ⟨βs', ρ, hfr', hmap, -, -, hfix⟩ :=
      BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {α} ∪ BC.Values.allLifetimes τs ∪ K) hfr
    have hτβ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.allLifetimes := by
      intro x hx v hv hxv
      exact hfr.not_mem hx (Finset.mem_union_right _
        (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩)))
    have hτβ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.allLifetimes := by
      intro x hx v hv hxv
      exact hfr'.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _
        (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩))))
    have hκβ' : ∀ x ∈ βs', some x ∉ κs := by
      intro x hx hκ
      exact hfr'.not_mem hx (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨some x, List.mem_toFinset.mpr hκ, by simp⟩))
    have hsigeq := BC.FunDecl.sig_rename_fresh f_d ρ hmap hfix hκβ' hτβ' hτβ
    have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
      (hfr.mono Finset.subset_union_left).1 ▸ hfr.mono Finset.subset_union_left
    have hvsig := hκv.1
    have hwsig := BC.FunDecl.sig_wellFormedLayout hD hf (Δ := Δ.toBC) βs κs hlτ (fun τ hτ => (hwfs τ hτ).toLayout)
    refine ⟨n, C₀, τs_fn, τ', heq, βs', κs.map (Option.map ρ), hfr'.mono fun x hx => ?_,
      by simpa using hlenκ, ?_, ?_⟩
    · simp only [Finset.mem_union, Finset.mem_singleton, BC.LftCtx.mem_lifetimes_iff_live,
        LftCtx.mem_lifetimes_iff_live, hliveA] at hx ⊢
      tauto
    · rw [hsigeq]
      exact BC.SharedSubtype.addLive hD hwsig.toL (hαlft hvsig) (hαlft hv₀) (hwsig.closed _)
        hw₀.closed hsub
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsigeq]
      exact BC.Value.AllValidLifetimes.monoLive hlive hvsig
  have hsig' : FnPtrSig D Δ (Γ.addLive α) allowDead f_d τs τ_fn_0 := by
    cases allowDead with
    | false => exact hsig
    | true => exact hsig.toPermissive hD hf hτc
  have hτv' : ∀ τ ∈ τs, τ.AllValidLifetimes (Γ.addLive α) :=
    fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hτv τ hτ)
  have hstar := Value.WellFormed.fnPtr_star hf h
  rw [FnPtrStar.ofValid hτv] at hstar
  refine Value.WellFormed.fnPtr_of_star hf h hsig'
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => ?_) ?_
    (extSubtype_addLive_ext hD hfresh (fun _ he => by cases he) BC.LftSet.empty_ne hw₀ hv₀ hvfn
      hpin)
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
    obtain ⟨-, hγcl⟩ := hstar
    refine ⟨hτv', ?_⟩
    intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
    have hγα : γ ≠ α := fun he => hγ.1 (he ▸ Finset.mem_insert_self _ _)
    have hγ₀ : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr (fun h' => hγ.1 (hlive γ h'))
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    obtain ⟨βs, τ'_j, hfr, hinst, hw, hmove, hforget⟩ := hγcl n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
    obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
      (τs := τs_fn) (τ := τ')
    rw [← heq] at hCv
    obtain ⟨βs₁, hfr₁, hinst₁, hF₁⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC)
      (X := τ_fn_0.allLifetimes ∪ τ'_j.allLifetimes) ({α} ∪ insert γ τ_j.allLifetimes)
      (P := f_d.forgetClause j = true)
      (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
      (by rwa [← Finset.union_assoc]) hinst hforget
    have hαβ₁ : α ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    -- `α` does not occur in the instance: it is dead in the extension of `Γ`
    have hατ : α ∉ τ'_j.lifetimes := by
      intro hm
      rcases BC.allLifetimes_replaceDead (hinst₁ ▸ BC.Value.lifetimes_subset_allLifetimes _ hm)
        with h' | ⟨-, hnd⟩
      · exact hγα h'.symm
      · exact hnd (BC.LftDead.some_iff.mpr (BC.LftCtx.not_mem_extend_live
          (C := BC.LftVarConstraint.openFree (βs₁.map some) C₀) hαΓ hαβ₁))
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
      · exact hατ h
    have hF₂ : f_d.forgetClause j = true → BC.Forgettable D Δ.toBC (((Γ.addLive α).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).freshBelow γ) ∅ false τ'_j :=
      fun hc => BC.Forgettable.freshBelow_keep hD Finset.subset_union_left hcon hlv
        (fun x hx hxn => hdead x (fun he => hαF (he ▸ hx)) hxn) Finset.subset_union_right
        hw.toL hw.closed (hF₁ hc)
    -- the instance in the extension of `Γ + α` only differs in the layout annotations
    have hF₃ : f_d.forgetClause j = true → BC.Forgettable D Δ.toBC (((Γ.addLive α).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).freshBelow γ) ∅ false
        (BC.Value.replaceDead ((Γ.addLive α).extend βs₁
          (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ τ_j) := by
      intro hc
      have h := hF₂ hc
      rw [hinst₁] at h
      refine forgettable_mapOpt_agree (k₁ := (Γ.extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).substDead γ) hD (hwfs τ_j hτj)
        (fun x hx => ?_) (Or.inl (by simp only [BC.LftCtx.substDead, if_pos BC.LftDead.empty])) h
      have hxα : x ≠ α := fun he => hαlft (hτv τ_j hτj) (he ▸ hx)
      have hiff : BC.LftDead (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀))
          (some x) ↔ BC.LftDead ((Γ.addLive α).extend βs₁
            (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) (some x) := by
        simp only [BC.LftDead.some_iff, BC.LftLive]
        exact ⟨fun h h' => hdead x hxα h h', fun h h' => h (hlv h')⟩
      simp only [BC.LftCtx.substDead, hiff]
    have hfr₂ : BC.Fresh n βs₁ ((Γ.addLive α).lifetimes ∪ {γ} ∪ τ_fn_0.allLifetimes ∪
        (BC.Value.replaceDead ((Γ.addLive α).extend βs₁
          (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ τ_j).allLifetimes) := by
      refine hfr₁.mono fun x hx => ?_
      have hx' : (x = α ∨ x ∈ Γ.lifetimes) ∨ x = γ ∨ x ∈ τ_fn_0.allLifetimes ∨ x = γ ∨
          x ∈ τ_j.allLifetimes := by
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_union.mp hx with hx | hx
            · rcases (hliveA x).mp ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx) with h' | h'
              · exact Or.inl (Or.inl h')
              · exact Or.inl (Or.inr ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr h'))
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx))
          · exact Or.inr (Or.inr (Or.inl hx))
        · have h' := BC.Value.allLifetimes_mapOpt_substDead_subset _ γ τ_j hx
          rw [Finset.mem_insert] at h'
          exact Or.inr (Or.inr (Or.inr h'))
      rcases hx' with (h' | h') | h' | h' | h' | h'
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h'))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h'))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton.mpr h')))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h'))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton.mpr h')))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem h'))
    exact ⟨βs₁, _, hfr₂, rfl, BC.Value.wellFormed_mapOptLifetimes hD _ (hwfs τ_j hτj),
      fun hm => by
        have hmv := hmove hm
        rw [hinst] at hmv
        exact isMoveable_replaceDead_transfer hmv, hF₃⟩

private theorem Value.WellFormed.addLive {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hfrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Value.WellFormed D Δ Γ Α v allowDead) (hret : α ∉ v.retained) :
    Value.WellFormed D Δ (Γ.addLive α) Α v allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      (∀ β ∈ Α, β ≠ some α) →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ Α v allowDead →
      α ∉ v.retained →
      Value.WellFormed D Δ (Γ.addLive α) Α v allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hsize
        omega
    | succ n ih =>
        intro v Α allowDead hsize hΑ hal h hret
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            exact ⟨ih inner Α allowDead (by simp at hsize; omega) hΑ hal.1 h.1 (by simpa only [Value.retained] using hret), h.2.1,
              h.2.2.1,
              pinned_addLive hD hfresh (fun _ h => by cases h) h.2.2.2.2 hal.2.1 hal.2.2 h.2.2.2.1,
              h.2.2.2.2⟩
        | resLoan res ℓ a₀ γ p c vis b₀ b f ts =>
            obtain ⟨hγ, hb, hab, hc, hcp, hpf, hseq, hhidden, hvis, hp, hf, hs⟩ := h
            obtain ⟨hla, hlγ, hlb₀, hlb, hlc, hlp, hlf, hls⟩ := hal
            refine ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlγ) hγ,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb₀) hb,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hla) hab,
              (ih c _ _ (by simp at hsize; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hlc hc (by simpa only [Value.retained] using hret)).change_alpha_core (filterLe_addLive_retargetHidden hfresh),
              hcp, hpf, subtypeSequence.addLive hD hfresh hΑ hf hs hlf hls hseq, ?_,
              (fun hv => (((hvis hv).leDead hb).not_live hlb₀).elim), hp, hf, hs⟩
            intro hvis
            obtain ⟨hd, ht, hfc⟩ := hhidden hvis
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlγ) hd,
              HasType.addLive hD hfresh BC.LftSet.empty_ne hc hlc
                hlp (by simpa only [Value.retained] using hret) ht,
              (Forgettable.addLive hD hfresh (by simp) (BC.LftSet.filterLe_ne_fresh hfresh) hlc hc
                hfc (by simpa only [Value.retained] using hret)
                (count_hidden_zero_of hfresh hlc (by simpa only [Value.retained] using hret))
                ).change_alpha_wc (filterLe_addLive_kept hfresh)⟩
        | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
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
              extSubtype_addLive_ext hD hfresh (fun _ he => by cases he) BC.LftSet.empty_ne hf hlf hlf₀ hpin,
              hp, hf, hs⟩
        | cyclicResLoan vis ℓ Α_c b₀ b f ts c =>
            obtain ⟨hb, hhidden, hseq, hc, hforget, hf, hs⟩ := h
            obtain ⟨hlb₀, hlb, hlA, hlc, hlf, hls⟩ := hal
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb₀) hb,
              fun hv => BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb)
              (hhidden hv),
              subtypeSequence.addLive hD hfresh hΑ hf hs hlf hls hseq,
              ih c Α_c _ (by simp at hsize; omega)
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hlA γ hγ)) hlc hc (by simpa only [Value.retained] using hret),
              Forgettable.addLive hD hfresh (by simp)
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hlA γ hγ)) hlc hc hforget
                (by simpa only [Value.retained] using hret)
                (count_hidden_zero_of hfresh hlc (by simpa only [Value.retained] using hret)),
              hf, hs⟩
        | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
            obtain ⟨hβ, hcov, hcompat, hpin, hseq, hf, hp, hs⟩ := h
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) hβ,
              (CyclicCover.addLive hfresh
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.2.1 γ hγ)) hcov).retarget
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcompat,
              extSubtype_addLive_ext hD hfresh (fun _ he => by cases he) BC.LftSet.empty_ne hf
                hal.2.2.2.2.1 hal.2.2.2.1 hpin,
              (subtypeSequence.addLive hD hfresh (BC.LftSet.filterLe_ne_fresh hfresh)
                hp hs hal.2.2.2.2.2.1 hal.2.2.2.2.2.2 hseq).retarget_alpha
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hf, hp, hs⟩
        | activatedResLoan γ p c β f inner =>
            have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan β f) :=
              avl_mutLoan hal.2.1 hal.2.2.2.2.2
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
              h.2.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.2.1 (fun hm => hret (by simp only [Value.retained]; exact Multiset.mem_add.mpr (Or.inl hm))),
              HasType.addLive hD hfresh hΑ h.2.2.1 hal.2.2.1
                hmlLive (fun hm => hret (by simp only [Value.retained]; exact Multiset.mem_add.mpr (Or.inl hm))) h.2.2.2⟩
        | ghost inner ηs =>
            exact ih inner Α _ (by simp at hsize; omega) hΑ hal h
              (fun hm => hret (by simp only [Value.retained]; exact Multiset.mem_add.mpr (Or.inl hm)))
        | activatedResBorrow γ p β f inner =>
            have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f p) :=
              avl_mutBorrow hal.2.1 hal.2.2.2.2 hal.2.2.2.1
            exact ⟨h.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.1 (by simpa only [Value.retained] using hret),
              HasType.addLive hD hfresh hΑ h.2.1 hal.2.2.1
                hmbLive (by simpa only [Value.retained] using hret) h.2.2⟩
        | lit => trivial
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozenInner, hwfτ⟩ := h
            simp only [Value.AllValidLifetimes] at hal
            refine ⟨τ, hlookup,
              ih v Α _ (by simp_all; omega) hΑ hal hwfInner (by simpa only [Value.retained] using hret),
              ?_,
              Value.FrozenValue.mono (Γ := Γ) (Γ' := Γ.addLive α) (fun _ hβ => hβ)
                (fun _ hβ => hβ) hfrozenInner,
              hwfτ.1,
              fun hconstraint =>
                Forgettable.addLive hD hfresh (by simp) BC.LftSet.empty_ne hal hwfInner
                  (hwfτ.2 hconstraint) (by simpa only [Value.retained] using hret)
                  (count_hidden_zero_of hfresh hal (by simpa only [Value.retained] using hret))⟩
            exact HasType.addLive_of_not_mem hD hfresh hΑ (hwfInner.weak hD)
              (not_mem_hiddenOf (fun hx => hfresh.1 (Value.hiddenAdt_live hal α hx)) (by simpa only [Value.retained] using hret))
              (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                (toBC_allLive (hwfInner.weak hD) hal rfl))
              (BC.Value.AllFrozen.not_mem_lifetimes hfresh
                (hfrozen hlookup))
              htype
        | tuple vs =>
            exact Values.WellFormed.of_get (fun i hi =>
              ih vs[i] Α _ (by
                have hlt := Value.getElem_size_lt vs i hi
                omega) hΑ
                (Values.AllValidLifetimes.get hal i hi)
                (Values.WellFormed.get h i hi)
                (not_mem_retained_get hi (by simpa only [Value.retained] using hret)))
        | adt T n? cns αs τs vs ηs =>
            simp only [Value.WellFormed] at h ⊢
            have hfieldsLive : ∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ :=
              fun i hi => hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hn, hηs, hrest⟩, hvs, hwfA⟩ := h
            refine ⟨⟨T_d, hd, hshape, hα, hτ, hn, hηs, ?_⟩,
              Values.WellFormed.of_get (fun i hi => ?_), hwfA⟩
            · intro τf hτf
              obtain ⟨hlen, hcompat, htype₀⟩ := hrest τf hτf
              refine ⟨hlen, hcompat, fun hc => ⟨(htype₀ hc).1, (htype₀ hc).2.1,
                fun k hk hk' => ?_⟩⟩
              have hsubk := (htype₀ hc).2.2 k hk hk'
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
                  have hfieldsEq : T_d.fieldTypes n? lfts τs (ηs.map some) = τf := by
                    simpa only [Option.getD_some] using hτf
                  have hηα : ∀ γ ∈ ηs.map some, γ ≠ some α := by
                    intro γ hγ
                    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
                    intro he
                    cases he
                    exact hfresh.1 (hal.2.2.2 _ hη)
                  exact HasType.addLive_of_not_mem hD hfresh hΑ
                    ((Values.WellFormed.get hvs k hk).weak hD)
                    (not_mem_hiddenOf
                      (fun hx => hfresh.1 (Value.hiddenAdt_live (hfieldsLive k hk) α hx)) (not_mem_retained_get hk (by simpa only [Value.retained] using hret)))
                    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                      (toBC_allLive ((Values.WellFormed.get hvs k hk).weak hD)
                        (hfieldsLive k hk) rfl))
                    (BC.Value.not_mem_fieldTypes_lifetimes hfieldsEq hadtLive hηα k hk')
                    hsubk
            · refine ih vs[i] Α _ ?_ hΑ
                (hfieldsLive i hi)
                (Values.WellFormed.get hvs i hi)
                (not_mem_retained_get hi (by simpa only [Value.retained] using hret))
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
              extSubtype_addLive_ext hD hfresh (fun _ he => by cases he) BC.LftSet.empty_ne
                h.2.2.2.2 hal.2.2.2.1 hal.2.2.1 h.2.2.1,
              (ih v _ _ (by simp_all; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hal.2.2.2.2 h.2.2.2.1 (by simpa only [Value.retained] using hret)).change_alpha_core
                  (filterLe_addLive_retargetHidden hfresh),
              h.2.2.2.2⟩
        | deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c =>
            exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              h.2.2.1, h.2.2.2.1,
              extSubtype_addLive_ext hD hfresh (fun _ he => by cases he) BC.LftSet.empty_ne h.2.2.1
                hal.2.2.1 hal.2.1 h.2.2.2.2.1,
              pinned_addLive hD hfresh (fun _ he => by cases he) h.2.2.2.2.2.2 hal.2.2.2.1 hal.2.2.2.2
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
              HasType.addLive hD hfresh BC.LftSet.empty_ne h.2.2.2.1 hal.2.2.2.2.2.2
                hal.2.2.2.2.2.1 (by simpa only [Value.retained] using hret) h.2.2.1,
              ih v Α_c _ (by simp_all; omega)
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.1 γ hγ)) hal.2.2.2.2.2.2
                h.2.2.2.1 (by simpa only [Value.retained] using hret),
              h.2.2.2.2.1, h.2.2.2.2.2.1,
              extSubtype_addLive_ext hD hfresh (fun _ he => by cases he) BC.LftSet.empty_ne
                h.2.2.2.2.1 hal.2.2.2.1 hal.2.2.1 h.2.2.2.2.2.2.1,
              pinned_addLive hD hfresh (fun _ he => by cases he) h.2.2.2.2.2.2.2.2 hal.2.2.2.2.1
                hal.2.2.2.2.2.1
                h.2.2.2.2.2.2.2.1,
              h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ β v τ_f τs =>
            have hty := h.2.2.1
            have hτ_v := toBC_allLive (h.1.weak hD) hal.2.2.1 rfl
            have hty' : HasType D Δ (Γ.toLftCtx.kill (some α₀)) Α v τ_f := by
              rw [← LftCtx.kill_toLftCtx]
              exact hty
            have hsub' := HasType.addLive_of_not_mem hD
              (BC.LftCtx.fresh_kill (β := some α₀) hfresh) hΑ (h.1.weak hD)
              (not_mem_hiddenOf (fun hx => hfresh.1 (Value.hiddenAdt_live hal.2.2.1 α hx)) (by simpa only [Value.retained] using hret))
              (BC.Value.AllValidLifetimes.not_mem_lifetimes
                hfresh hτ_v)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes
                hfresh hal.2.2.2.1) hty'
            rw [← BC.LftCtx.addLive_kill (β := some α₀) hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1)] at hsub'
            replace hsub' : HasType D Δ ((Γ.addLive α).kill (some α₀)) Α v τ_f := by
              rw [LftCtx.kill_toLftCtx]
              exact hsub'
            exact ⟨ih v Α _ (by simp_all; omega) hΑ hal.2.2.1 h.1 (by simpa only [Value.retained] using hret),
              BC.LftLe.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              hsub',
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.2.2.1 h.2.2.2.2.2.2 hal.2.2.2.1
                hal.2.2.2.2 h.2.2.2.1,
              Forgettable.addLive hD hfresh (by simp) hΑ hal.2.2.1 h.1
                h.2.2.2.2.1 (by simpa only [Value.retained] using hret)
                (count_hidden_zero_of hfresh hal.2.2.1 (by simpa only [Value.retained] using hret)),
              h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | fakeMutLoan β v =>
            exact ih v Α _ (by simp_all; omega) hΑ hal.2 h (by simpa only [Value.retained] using hret)
        | shrLoan vis ℓ β v =>
            /- A shared loan is where the index grows, and it grows by the
               loan's own lifetime, which is live in `Γ` and so distinct from
               the fresh `α`. -/
            have hne := BC.LftLiveOpt.ne_fresh hfresh hal.1
            have hsz : sizeOf v < n := by simp_all; omega
            cases vis with
            | true =>
                refine ⟨fun hvis => absurd hvis (by simp), ?_⟩
                refine ih v (insert β Α) _ hsz ?_ hal.2 h.2 (by simpa only [Value.retained] using hret)
                intro δ hδ
                rcases Finset.mem_insert.mp hδ with rfl | hδ'
                · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hne
                · exact hΑ δ hδ'
            | false =>
                refine ⟨fun _ => ?_, ih v Α _ hsz hΑ hal.2 h.2 (by simpa only [Value.retained] using hret)⟩
                rcases h.1 rfl with hdead | ⟨γ, hγ, hle, hnd⟩
                · exact Or.inl ⟨hdead.1,
                    BC.LftDead.addLive_of_ne hfresh hne hdead.2⟩
                · exact Or.inr ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle,
                    fun hd => hnd ((BC.Ctx.Le.addLive_rev α).lftDead hd)⟩
        | shrBorrow ℓ α₀ τ₀ β τ =>
            exact ⟨extSubtype_addLive_ext hD hfresh (fun _ he => by cases he)
                BC.LftSet.empty_ne (.shrBorrow (α := some α₀) rfl h.2.2.1)
                (.shrBorrow (α := some α₀) rfl hal.1 hal.2.1) (.shrBorrow rfl hal.2.2.1 hal.2.2.2)
                h.1,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.2.2.1) h.2.1,
              h.2.2.1, h.2.2.2⟩
        | deadShrBorrow β τ₀ τ =>
            exact ⟨extSubtype_addLive_ext hD hfresh (fun _ he => by cases he)
                BC.LftSet.empty_ne (.shrBorrow rfl h.2.2.2) (.shrBorrow rfl hal.1 hal.2.1)
                (.shrBorrow rfl hal.1 hal.2.2) h.1,
              BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              h.2.2.1, h.2.2.2⟩
        | box v =>
            exact ih v Α _ (by simp_all; omega) hΑ hal h (by simpa only [Value.retained] using hret)
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ⟨Forgettable.addLive hD hfresh (by simp) hΑ hal h.2.2.1 h.1
                    (by simpa only [Value.retained] using hret)
                    (count_hidden_zero_of hfresh hal (by simpa only [Value.retained] using hret)),
                  h.2.1, ih v Α _ (by simp_all; omega) hΑ hal h.2.2.1 (by simpa only [Value.retained] using hret),
                  h.2.2.2⟩
        | fnPtr f τs τ_fn τ_fn_0 => exact Value.WellFormed.fnPtr_addLive hD hfresh hal h
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hΑ hal h hret

/-- **Dropping a mutable loan on the source of a shared subtyping.**

`SharedSubtype-MutableLoan-Right` makes the payload a shared subtype of the loan.
The accepted core transRule composes that derivation with the supplied view. -/
private theorem BC.SharedSubtype.mutLoan_source_inv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Option Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan ↑α τ) τ') :
    BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  exact .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h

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

/-- A shared subtyping, moved onto the erased types and the revived context. -/
private theorem BC.SharedSubtype.addLive_killRel {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {α : Lifetime} {a b a' b' : BC.Value}
    (hD : D.WellFormed) (hfresh : FreshSupport Γ Ξ α)
    (h : BC.SharedSubtype D Δ.toBC Γ a b)
    (hwa : a.WellFormed D Δ.toBC) (hwb : b.WellFormed D Δ.toBC)
    (hwa' : a'.WellFormed D Δ.toBC) (hwb' : b'.WellFormed D Δ.toBC)
    (hra : BC.KillRel Ξ a a') (hrb : BC.KillRel Ξ b b') :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α) a' b' :=
  FrozenForget.sharedSubtypeRec_morphism hD h _ (BC.addLive_morphism hfresh)
    hwa.toL hwb.toL hwa'.toL hwb'.toL hra hrb hwa.closed hwb.closed hwa'.closed hwb'.closed

private theorem FreshSupport.twoContexts {Γ Γ' : LftCtx} {α : Lifetime}
    (hΓ : Γ.fresh α) (hΓ' : Γ'.fresh α) :
    FreshSupport Γ (BC.LftCtx.without (Γ.live ∪ Γ'.live) α) α ∧
      ∀ {x}, BC.LftLive Γ' x → BC.LftLive (BC.LftCtx.without (Γ.live ∪ Γ'.live) α) x :=
  ⟨⟨hΓ, BC.LftCtx.fresh_without _ α, fun _ hx =>
      BC.LftCtx.live_without.mpr ⟨Finset.mem_union_left _ hx, fun heq => hΓ.1 (heq ▸ hx)⟩⟩,
    fun {_} hx => BC.LftCtx.live_without.mpr
      ⟨Finset.mem_union_right _ hx, fun heq => hΓ'.1 (heq ▸ hx)⟩⟩

/-- The `killOutside` image of a well-formed type is well formed. -/
private theorem BC.Value.wellFormed_killOutside' {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {τ : BC.Value} (hwf : τ.WellFormed D Δ) :
    (τ.killOutside Ξ).WellFormed D Δ := by
  rw [BC.Value.killOutside_eq_mapOptLifetimesNoLayout]
  exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ hwf

/-- A valid type and its `killOutside` image (the type itself) are shared
    subtypes of each other. -/
private theorem BC.SharedSubtype.killOutside_both {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {τ : BC.Value} (hv : BC.Value.AllValidLifetimes Ξ τ) :
    BC.SharedSubtype D Δ.toBC Γ₀ τ (τ.killOutside Ξ) ∧
      BC.SharedSubtype D Δ.toBC Γ₀ (τ.killOutside Ξ) τ := by
  rw [BC.Value.killOutside_eq_of_valid hv]
  exact ⟨.refl rfl, .refl rfl⟩

/-- **Reviving a fresh lifetime in shared typing** (for the views up to the saturation of the
    hidden constraints: in an extension `Γ'` of `Γ.addLive α` by hidden constraints, the view of
    `v`, which does not mention `α`, is the view in the extension of `Γ` by the same constraints
    not mentioning `α`). -/
private theorem SharedSubtypeVTB.addLive {Δ : TyVarCtx}
    {Γ Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {α : Lifetime} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwv : v.WellFormed D Δ Γwf Αwf allowDead) (hfresh : Γ.fresh α)
    (hv : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ) (hτc : τ.Closed)
    {U : List (Option Lifetime)} (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) :
    SharedSubtypeVTB.UpToSat U D Δ (Γ.addLive α) m v τ := by
  -- TODO(exadt-w3): the wave-6 proof (induction on the value and the derivation,
  -- normalizing the BC witnesses that may mention `α` by `killOutside`, see
  -- `BC.SharedSubtype.addLive_killRel`) must be redone for the moded rules: the premises
  -- are `BC.ExtSubtype` in `ext(Γ)` (and pinned views) in the modes `m`, `strict(m)`,
  -- `cross(Γ, m, γ)`, so it needs the `killOutside` morphism for extended subtyping
  -- (ExtSubtype metatheory) and the `-Exists`/`-View` cases, whose mode lifetime `ρ` may
  -- itself be the revived `α` (then `shared-exists(α)` must be normalized as well).
  sorry

private theorem relatedMutb.addLive {Δ : TyVarCtx} {Γ : LftCtx}
    {α α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hp : BC.Value.AllValidLifetimes Γ τ_p) (hwp : τ_p.WellFormed D Δ.toBC)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (Γ.addLive α) α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, extSubtype_addLive_ext hD hfresh (fun _ he => by cases he) BC.LftSet.empty_ne hwp hp hf
    h.2⟩

private theorem Env.AnonDroppable.addLive {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α) (hΩ : α ∉ Ω.lifetimesNL)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ (Γ.addLive α) Ω := by
  intro b v hmem hb
  exact Forgettable.addLive hwf.declsWf hfresh (by simp) BC.LftSet.empty_ne
    (hwf.allLive (b, v) hmem) (hwf.bindingsWf (b, v) hmem) (h hmem hb)
    (fun hr => hΩ (Env.lifetimesNL_subset_lifetimesNL hmem
      (Value.retained_subset_lifetimesNL _ hr)))
    (count_hidden_zero_of hfresh (hwf.allLive (b, v) hmem)
      (fun hr => hΩ (Env.lifetimesNL_subset_lifetimesNL hmem
        (Value.retained_subset_lifetimesNL _ hr))))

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

private theorem Env.WellFormedAndLive.addLive {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α) (hΩ : α ∉ Ω.lifetimesNL)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (Γ.addLive α) Ω := by
  have hretR : ∀ {π : Path} {w : Value}, EnvRead Ω π w → α ∉ w.retained :=
    fun hr hm => hΩ (hr.lifetimesNL_subset (Value.retained_subset_lifetimesNL _ hm))
  have transport : ∀ {a b : BC.Value}, a.WellFormed D Δ.toBC →
      BC.Value.AllValidLifetimes Γ a → BC.Value.AllValidLifetimes Γ b →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular a b →
      BC.ExtSubtype D Δ.toBC (.ext (Γ.addLive α)) ∅ .regular a b := by
    intro a b hwa ha hb hs
    exact extSubtype_addLive_ext h.declsWf hfresh (fun _ he => by cases he)
      (fun _ hβ => absurd hβ (Finset.notMem_empty _)) hwa ha hb hs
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
      cmbContent := by
        intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
        obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, htype⟩ := h.cmbContent hborrow
        have hall := h.allLive_read hloan
        have halb := h.allLive_read hborrow
        obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
        refine ⟨π_l, vis, α_l, τ_f, τs, hloan, ?_⟩
        exact HasType.addLive_of_not_mem h.declsWf hfresh BC.LftSet.empty_ne
          (hwfb.2.2.2.1.weak h.declsWf)
          (not_mem_hiddenOf (fun hx => hfresh.1 (Value.hiddenAdt_live halb.2.2.2.2.2.2 α hx))
            (by simpa only [Value.retained] using hretR hborrow))
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
            (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf) halb.2.2.2.2.2.2 rfl))
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall.2.2.1)
          htype
      crlContent := by
        intro π_l vis ℓ Α_c b₀ b f ts c hl
        obtain ⟨π_b, β, f_b_0, f_b, p, ts_b, hb, ht⟩ := h.crlContent hl
        have hll := h.allLive_read hl
        have hlb := h.allLive_read hb
        obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
        exact ⟨π_b, β, f_b_0, f_b, p, ts_b, hb,
          HasType.addLive h.declsWf hfresh BC.LftSet.empty_ne hwl.2.2.2.1 hll.2.2.2.1
            hlb.2.2.2.2.2.1 (by simpa only [Value.retained] using hretR hl) ht⟩
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact Value.WellFormed.addLive h.declsWf hfresh h.tyVarsWf.frozen
      BC.LftSet.empty_ne (h.allLive p hp)
      (h.bindingsWf p hp)
      (fun hr => hΩ (Env.lifetimesNL_subset_lifetimesNL hp
        (Value.retained_subset_lifetimesNL _ hr)))
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hborrow
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow,
      relatedMutb.addLive h.declsWf hfresh hall.2.2.1 halb.2.2.2.1 hwb.2.2.2.2 hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hborrow
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hborrow
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan,
      relatedMutb.addLive h.declsWf hfresh hall.2.2.1 halb.2.2.2.1 hwb.2.2.2.2 hrel⟩
  · intro π_l vis ℓ Α_c α_l τ_f τs hloan
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hloan
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
    obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, htype⟩ := h.cmbToCml hborrow
    exact ⟨π_l, vis, α_l, τ_f, τs, hloan, htype⟩
  · intro π_l res vis ℓ a₀ b₀ b γ p f ts c hl
    obtain ⟨π_b, res_b, a, β, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hl
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_b, res_b, a, β, p_b, f_b_0, f_b, ts_b, hb,
      transport hwl.2.2.2.2.2.2.2.2.2.1 hll.2.2.2.2.2.1 hlb.2.2.2.2.1 hp,
      transport hwb.2.2.2.2.2.2.2.2.1 hlb.2.2.2.2.2.2.1 hll.2.2.2.2.2.2.1 hf⟩
  · intro π_b res_b ℓ a₀ a b₀ β p f₀ f ts hb
    obtain ⟨π_l, res, vis, γ, b, p_l, f_l, ts_l, c, hl, hp, hf⟩ := h.rbToRl hb
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_l, res, vis, γ, b, p_l, f_l, ts_l, c, hl,
      transport hwl.2.2.2.2.2.2.2.2.2.1 hll.2.2.2.2.2.1 hlb.2.2.2.2.1 hp,
      transport hwb.2.2.2.2.2.2.2.2.1 hlb.2.2.2.2.2.2.1 hll.2.2.2.2.2.2.1 hf⟩
  · intro π_l vis ℓ Α_c b₀ b f ts c hl
    obtain ⟨π_b, β, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hl
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_b, β, f_b_0, f_b, p, ts_b, hb,
      CompatType.reservedPayload
        (HasType.reservedCompat h.declsWf (hwl.2.2.2.1.weak h.declsWf) ht),
      transport hwb.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨π_l, vis, b, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrl hb
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_l, vis, b, f_l, ts_l, c, hl,
      CompatType.reservedPayload
        (HasType.reservedCompat h.declsWf (hwl.2.2.2.1.weak h.declsWf) ht),
      transport hwb.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ α₀ τ₀ β τ hborrow
    obtain ⟨π_l, vis, γ, v_l, hloan, hle, U, hαU, hU, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_read hborrow
    have hall := h.allLive_read hloan
    have hreadValue := hloan.append (.shrLoan rfl rfl (.base rfl rfl))
    obtain ⟨Α_v, hwValue⟩ := h.toWellFormed.wellFormed_read hreadValue
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
      BC.LftLiveOpt.ne_fresh hfresh halb.1
    exact ⟨π_l, vis, γ, v_l, hloan,
      BC.LftLe.addLive_of_ne hfresh hα₀ hle, U,
      fun u hu => BC.LftLe.addLive_of_ne hfresh hα₀ (hαU u hu), hU,
      SharedSubtypeVTB.addLive h.declsWf hwValue hfresh hall.2 halb.2.1
        (hwfb.2.2.1.closed _) hsub⟩
  · intro p hp
    exact Value.AllValidLifetimes.addLive (h.allLive p hp)

/-- `cyclic_sets_covered` survives adding a fresh live lifetime: the anchor walks keep (or
    grow) their sets, since every filter member and every bound of `Ω` is live, hence not the
    fresh `α`; and the members of the stored sets are valid, hence not `α` either. -/
private theorem CyclicSetsCovered.addLive {Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hfresh : Γ.fresh α)
    (hval : ∀ {π : Path} {v : Value}, EnvRead Ω π v → Value.AllValidLifetimes Γ v)
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered (Γ.addLive α) Ω := by
  have hfilter : ∀ (μ : Option Lifetime) (A B : BC.LftSet), A ⊆ B →
      BC.LftSet.filterLe Γ μ A ⊆ BC.LftSet.filterLe (Γ.addLive α) μ B := by
    intro μ A B hAB β hβ
    obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
    obtain ⟨b, rfl, hb⟩ := BC.LftLiveNonempty.iff_exists.mp hl
    have hne : (some b : Option Lifetime) ≠ some α :=
      BC.LftLiveOpt.ne_fresh hfresh (β := some b) hb
    exact BC.LftSet.mem_filterLe.mpr ⟨Finset.mem_insert_of_mem hb,
      BC.LftLe.addLive_of_ne hfresh hne hle, γ, hAB hγ, BC.LftLe.addLive_of_ne hfresh hne hβγ⟩
  have hcover : ∀ {Α_c Α_l Α_l' : BC.LftSet}, (∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) → Α_l ⊆ Α_l' →
      (∀ γ ∈ Α_c, BC.LftDead Γ γ ∨ γ ∈ Α_l ∨
        ∃ x, some x ∈ Α_l ∧ BC.LftLe Γ γ (some x) ∧ x ∈ Γ.toBC.live) →
      ∀ γ ∈ Α_c, BC.LftDead (Γ.addLive α) γ ∨ γ ∈ Α_l' ∨
        ∃ x, some x ∈ Α_l' ∧ BC.LftLe (Γ.addLive α) γ (some x) ∧
          x ∈ (Γ.addLive α).toBC.live := by
    intro Α_c Α_l Α_l' hvalid hsub hcov γ hγ
    have hne := BC.LftLiveOpt.ne_fresh hfresh (hvalid γ hγ)
    rcases hcov γ hγ with hdead | hmem | ⟨x, hx, hle, hxl⟩
    · exact Or.inl (BC.LftDead.addLive_of_ne hfresh hne hdead)
    · exact Or.inr (Or.inl (hsub hmem))
    · refine Or.inr (Or.inr ⟨x, hsub hx, BC.LftLe.addLive_of_ne hfresh hne hle, ?_⟩)
      have hxl' : x ∈ Γ.live ∧ x ∉ Γ.hidden := by
        simpa only [LftCtx.toBC, Finset.mem_sdiff] using hxl
      simp only [LftCtx.toBC, Finset.mem_sdiff]
      exact ⟨Finset.mem_insert_of_mem hxl'.1, hxl'.2⟩
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α' τ_f τs hb hl
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α' τ_f τs hb hl
    obtain ⟨B', hw, hs⟩ := hwalk.mono_ctx hfilter (subset_refl _)
    exact ⟨π_src, v_src, P_src, B', hsrc, hw, hcover (hval hb).2.1 hs hcov⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨B', hw, hs⟩ := hwalk.mono_ctx hfilter (subset_refl _)
    exact ⟨π_src, v_src, P_src, B', hsrc, hw,
      hcover (hval hl).2.2.1 (hfilter _ _ _ hs) hcov⟩

/-- `cross` only depends on the orderings between the lifetimes it compares. -/
private theorem BC.ExtSubtypeMode.cross_congr_fresh {Γ Γ' : BC.LftCtx} {α α₀ : Lifetime}
    (hiff : ∀ a b : Lifetime, a ≠ α → b ≠ α →
      (BC.LftLe Γ' (some a) (some b) ↔ BC.LftLe Γ (some a) (some b)))
    (m : BC.ExtSubtypeMode) (hmρ : ∀ ρ, m = .sharedExists (some ρ) → ρ ≠ α) (hα₀ : α₀ ≠ α) :
    BC.ExtSubtypeMode.cross Γ' m (some α₀) = BC.ExtSubtypeMode.cross Γ m (some α₀) ∧
      ∀ ρ', BC.ExtSubtypeMode.cross Γ m (some α₀) = .sharedExists (some ρ') → ρ' ≠ α := by
  cases m with
  | regular => exact ⟨rfl, fun _ h => by cases h⟩
  | fnptr => exact ⟨rfl, fun _ h => by cases h⟩
  | sharedStrict => exact ⟨rfl, fun _ h => by cases h⟩
  | sharedExists ρ =>
      cases ρ with
      | none =>
          simp only [BC.ExtSubtypeMode.cross, if_pos (BC.LftLe.deadLe BC.LftDead.empty)]
          exact ⟨trivial, fun _ h => by cases h⟩
      | some ρ =>
          have hρ := hmρ ρ rfl
          simp only [BC.ExtSubtypeMode.cross]
          by_cases h₁ : BC.LftLe Γ (some ρ) (some α₀)
          · rw [if_pos ((hiff ρ α₀ hρ hα₀).mpr h₁), if_pos h₁]
            exact ⟨rfl, fun ρ' h => by cases h; exact hρ⟩
          · rw [if_neg (fun h => h₁ ((hiff ρ α₀ hρ hα₀).mp h)), if_neg h₁]
            by_cases h₂ : BC.LftLe Γ (some α₀) (some ρ)
            · rw [if_pos ((hiff α₀ ρ hα₀ hρ).mpr h₂), if_pos h₂]
              exact ⟨rfl, fun ρ' h => by cases h; exact hα₀⟩
            · rw [if_neg (fun h => h₂ ((hiff α₀ ρ hα₀ hρ).mp h)), if_neg h₂]
              exact ⟨rfl, fun _ h => by cases h⟩

/-- `shared_hidden_constraints` only depends on the orderings between the lifetimes of the value
    and of the mode, and the shorter lifetimes it records are among them. -/
private theorem Value.sharedHiddenConstraints_congr_fresh {Γ Γ' : LftCtx} {α : Lifetime}
    (hiff : ∀ a b : Lifetime, a ≠ α → b ≠ α →
      (BC.LftLe Γ' (some a) (some b) ↔ BC.LftLe Γ (some a) (some b))) :
    ∀ (m : BC.ExtSubtypeMode) (v : Value), α ∉ v.lifetimesNL →
      (∀ ρ, m = .sharedExists (some ρ) → ρ ≠ α) →
      Value.sharedHiddenConstraints Γ' m v = Value.sharedHiddenConstraints Γ m v ∧
        ∀ c ∈ Value.sharedHiddenConstraints Γ m v, c.shorter ≠ α := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → ∀ (m : BC.ExtSubtypeMode), α ∉ v.lifetimesNL →
      (∀ ρ, m = .sharedExists (some ρ) → ρ ≠ α) →
      Value.sharedHiddenConstraints Γ' m v = Value.sharedHiddenConstraints Γ m v ∧
        ∀ c ∈ Value.sharedHiddenConstraints Γ m v, c.shorter ≠ α := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv m hfree hmρ
        by_cases hm : m = .sharedStrict
        · subst hm
          simp [Value.sharedHiddenConstraints]
        have hfold : ∀ (m' : BC.ExtSubtypeMode) (vs : List Value), sizeOf vs < sizeOf v →
            (∀ w ∈ vs, α ∉ w.lifetimesNL) → (∀ ρ, m' = .sharedExists (some ρ) → ρ ≠ α) →
            vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m' w) ∅ =
              vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ ∧
            ∀ c ∈ vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅,
              c.shorter ≠ α := by
          intro m' vs hvs hws hm'
          refine ⟨?_, ?_⟩
          · apply List.foldl_ext
            intro acc w hw
            have := List.sizeOf_lt_of_mem hw
            rw [(ih w (by omega) m' (hws w hw) hm').1]
          · intro c hc
            rcases (mem_foldl_union _ vs ∅ c).mp hc with h | ⟨w, hw, hcw⟩
            · exact absurd h (Finset.notMem_empty c)
            · have := List.sizeOf_lt_of_mem hw
              exact (ih w (by omega) m' (hws w hw) hm').2 c hcw
        have hmemfold : ∀ (vs : List Value) (w : Value), w ∈ vs →
            α ∈ w.lifetimesNL → α ∈ vs.foldl (fun acc v => acc ∪ v.lifetimesNL) ∅ :=
          fun vs w hw h => (mem_foldl_union Value.lifetimesNL vs ∅ α).mpr (Or.inr ⟨w, hw, h⟩)
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            simp [Value.sharedHiddenConstraints]
        | bot v_b τ =>
            cases v_b with
            | none => simp [Value.sharedHiddenConstraints]
            | some w =>
                simp only [Value.sharedHiddenConstraints]
                refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
                simpa only [Value.lifetimesNL] using h
        | box w =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL]
            tauto
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
        | fakeMutLoan α w =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL, Finset.mem_union]
            tauto
        | shrLoan vis ℓ α w =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL, Finset.mem_union]
            tauto
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL, Finset.mem_union]
            tauto
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL, Finset.mem_union]
            tauto
        | ghost w ηs =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL, Finset.mem_union]
            tauto
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.sharedHiddenConstraints]
            refine ih w (by simp at hv; omega) m (fun h => hfree ?_) hmρ
            simp only [Value.lifetimesNL, Finset.mem_union]
            tauto
        | mutBorrow ℓ α₀ α' τ_p_0 τ_p w =>
            have hα₀ : α₀ ≠ α := fun he => hfree (by
              subst he
              simp only [Value.lifetimesNL, Finset.mem_union, Finset.mem_singleton]
              tauto)
            obtain ⟨hcr, hcm⟩ := BC.ExtSubtypeMode.cross_congr_fresh hiff m hmρ hα₀
            simp only [Value.sharedHiddenConstraints]
            rw [hcr]
            refine ih w (by simp at hv; omega) _ (fun h => hfree ?_) hcm
            simp only [Value.lifetimesNL, Finset.mem_union, Finset.mem_singleton]
            tauto
        | resLoan res ℓ α₀ α' τ_p w vis β₀ β τ_f τs =>
            have hα₀ : α₀ ≠ α := fun he => hfree (by
              subst he
              simp only [Value.lifetimesNL, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]
              tauto)
            obtain ⟨hcr, hcm⟩ := BC.ExtSubtypeMode.cross_congr_fresh hiff m hmρ hα₀
            simp only [Value.sharedHiddenConstraints]
            rw [hcr]
            refine ih w (by simp at hv; omega) _ (fun h => hfree ?_) hcm
            simp only [Value.lifetimesNL, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton]
            tauto
        | tuple vs =>
            simp only [Value.sharedHiddenConstraints]
            refine hfold m vs (by simp) (fun w hw h => hfree ?_) hmρ
            simpa only [Value.lifetimesNL] using hmemfold vs w hw h
        | adt T n cons αs? τs vs ηs =>
            match m, hm, hmρ with
            | .sharedExists (some ρ), _, hmρ =>
                have hws : ∀ w ∈ vs, α ∉ w.lifetimesNL := fun w hw h => hfree (by
                  simp only [Value.lifetimesNL, Finset.mem_union]
                  exact Or.inl (Or.inr (hmemfold vs w hw h)))
                obtain ⟨hf₁, hf₂⟩ := hfold _ vs (by simp; omega) hws hmρ
                simp only [Value.sharedHiddenConstraints]
                rw [hf₁]
                refine ⟨rfl, fun c hc => ?_⟩
                rcases Finset.mem_union.mp hc with hc | hc
                · simp only [List.mem_toFinset, List.mem_map] at hc
                  obtain ⟨η, -, rfl⟩ := hc
                  exact hmρ ρ rfl
                · exact hf₂ c hc
            | .sharedExists none, _, _ => simp [Value.sharedHiddenConstraints]
            | .regular, _, _ => simp [Value.sharedHiddenConstraints]
            | .fnptr, _, _ => simp [Value.sharedHiddenConstraints]
  intro m v hfree hmρ
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) m hfree hmρ

private theorem foldl_union_lifetimes_mono {τs : List BC.Value} {s t : Finset Lifetime}
    (h : s ⊆ t) :
    τs.foldl (fun acc τ => acc ∪ τ.lifetimes) s ⊆
      τs.foldl (fun acc τ => acc ∪ τ.lifetimes) t := by
  induction τs generalizing s t with
  | nil => exact h
  | cons τ τs ih => exact ih (Finset.union_subset_union h subset_rfl)

private theorem subset_foldl_union_lifetimes (τs : List BC.Value) (s : Finset Lifetime) :
    s ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) s := by
  induction τs generalizing s with
  | nil => exact subset_rfl
  | cons τ τs ih => exact Finset.subset_union_left.trans (ih _)

private theorem lifetimes_subset_foldl_union {τs : List BC.Value} {τ : BC.Value}
    (hτ : τ ∈ τs) (s : Finset Lifetime) :
    τ.lifetimes ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) s := by
  induction τs generalizing s with
  | nil => cases hτ
  | cons σ τs ih =>
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact Finset.subset_union_right.trans (subset_foldl_union_lifetimes τs _)
    · exact ih hτ _

/-- The type read by `ReadTy` is a subterm: its lifetimes are lifetimes of the read type. -/
theorem ReadTy.lifetimes_subset {τ τ' : BC.Value} {P : PathElems} (h : ReadTy τ P τ') :
    τ'.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | base _ he => subst he; exact subset_rfl
  | derefBox hv _ _ ih => subst hv; simpa only [BC.Value.lifetimes] using ih
  | derefMutBorrow hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans Finset.subset_union_right
  | cycleMutBorrow hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans Finset.subset_union_right
  | mutLoan hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans Finset.subset_union_right
  | derefShrBorrow hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans Finset.subset_union_right
  | shrLoan hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans Finset.subset_union_right
  | resLoan hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans (Finset.subset_union_right.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  | fieldTuple hv hi _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans (lifetimes_subset_foldl_union (List.mem_of_getElem? hi) _)
  | fieldCons hv hi _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans (lifetimes_subset_foldl_union (List.mem_of_getElem? hi) _)
  | ifThenElseThen hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans Finset.subset_union_left
  | ifThenElseElse hv _ _ ih =>
    subst hv
    simp only [BC.Value.lifetimes]
    exact ih.trans Finset.subset_union_right

/-- The lifetimes of a stored view are lifetimes of the stored views. -/
theorem mem_views_lifetimes_subset {τ_v τ_f : BC.Value} {τs : List BC.Value}
    (hm : τ_v ∈ τ_f :: τs) :
    τ_v.lifetimes ⊆ τ_f.lifetimes ∪ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  rcases List.mem_cons.mp hm with rfl | hm
  · exact Finset.subset_union_left
  · exact (lifetimes_subset_foldl_union hm ∅).trans Finset.subset_union_right

/-- The stored contents and the views of `StoredContentView` only mention
    lifetimes of `lifetimes_nl(Ω)`. -/
theorem StoredContentView.lifetimes_subset {Ω : Env} {v_c : Value} {τ_v : BC.Value}
    (h : StoredContentView Ω v_c τ_v) :
    v_c.lifetimesNL ⊆ Ω.lifetimesNL ∧ τ_v.lifetimes ⊆ Ω.lifetimesNL := by
  cases h with
  | virtualMutLoan hr hτ =>
    have hs := hr.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs
    refine ⟨fun x hx => hs (by simp only [Finset.mem_union]; tauto),
      (mem_views_lifetimes_subset hτ).trans fun x hx => hs ?_⟩
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | mutLoan hr hr' hτ =>
    have hs := hr.lifetimesNL_subset
    have hs' := hr'.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs hs'
    refine ⟨fun x hx => hs' (by simp only [Finset.mem_union]; tauto),
      (mem_views_lifetimes_subset hτ).trans fun x hx => hs ?_⟩
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | cyclicMutLoan hr hr' hτ =>
    have hs := hr.lifetimesNL_subset
    have hs' := hr'.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs hs'
    refine ⟨fun x hx => hs' (by simp only [Finset.mem_union]; tauto),
      (mem_views_lifetimes_subset hτ).trans fun x hx => hs ?_⟩
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | resLoan hr hτ =>
    have hs := hr.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs
    refine ⟨fun x hx => hs (by simp only [Finset.mem_union]; tauto),
      (mem_views_lifetimes_subset hτ).trans fun x hx => hs ?_⟩
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | resLoanResBorrow hr hr' hτ =>
    have hs := hr.lifetimesNL_subset
    have hs' := hr'.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs hs'
    refine ⟨fun x hx => hs (by simp only [Finset.mem_union]; tauto),
      (mem_views_lifetimes_subset hτ).trans fun x hx => hs' ?_⟩
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | cyclicResLoan hr hτ =>
    have hs := hr.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs
    refine ⟨fun x hx => hs (by simp only [Finset.mem_union]; tauto),
      (mem_views_lifetimes_subset hτ).trans fun x hx => hs ?_⟩
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | cyclicResLoanCyclicResBorrow hr hr' hτ =>
    have hs := hr.lifetimesNL_subset
    have hs' := hr'.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs hs'
    refine ⟨fun x hx => hs (by simp only [Finset.mem_union]; tauto),
      (mem_views_lifetimes_subset hτ).trans fun x hx => hs' ?_⟩
    simp only [Finset.mem_union] at hx ⊢
    tauto
  | activatedResBorrow hr hτ =>
    subst hτ
    have hs := hr.lifetimesNL_subset
    simp only [Value.lifetimesNL] at hs
    refine ⟨fun x hx => hs (by simp only [Finset.mem_union]; tauto), fun x hx => hs ?_⟩
    simp only [BC.Value.lifetimes, Finset.mem_union, BC.LftVar.monadLift_eq_ofOpt,
      BC.LftVar.freeLifetimes_ofOpt] at hx ⊢
    rename_i β _ _
    have hβ : ∀ y, y ∈ β.toList.toFinset → y ∈ optionalLifetimeSet β := by
      intro y hy
      cases β with
      | none => simp at hy
      | some b => simpa [optionalLifetimeSet] using hy
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (Or.inl (Or.inr (hβ x hx))))
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl (Or.inr hx))

/-- Adding a fresh live lifetime absent from `Ω` keeps `hidden_wf`: the reserved borrows
    of `Ω` do not mention it, so their orderings and deadness transport. -/
private theorem HiddenWf.addLive {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α) (hΩ : α ∉ Ω.lifetimesNL)
    (h : HiddenWf D Γ Ω) : HiddenWf D (Γ.addLive α) Ω := by
  obtain ⟨h₁, h₂, hnamed, hrbs, hfv⟩ := h
  refine ⟨h₁, h₂, hnamed, ?_, ?_⟩
  rotate_right
  · intro v_c τ_v hv Pi_v Pi_t he res ℓ α₀ α'' τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
    obtain ⟨hvc, hτv⟩ := hv.lifetimes_subset
    have hα₀ : α₀ ≠ α := fun he' => hΩ (hvc (hr.lifetimesNL_subset (by
      subst he'
      simp [Value.lifetimesNL])))
    have hτr : α ∉ τ_r.lifetimes := fun hx => hΩ (hτv (ht.lifetimes_subset hx))
    have hlive : Γ.toBC.live ⊆ (Γ.addLive α).toBC.live := by
      intro γ hγ
      simp only [LftCtx.toBC, Finset.mem_sdiff] at hγ ⊢
      exact ⟨Finset.mem_insert_of_mem hγ.1, hγ.2⟩
    obtain ⟨hrb, hmb⟩ := hfv v_c τ_v hv Pi_v Pi_t he res ℓ α₀ α'' τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
    refine ⟨fun a' τ'_p β' τ'_f he₁ => ?_, fun β' τ'_p τ'_c he₁ => ?_⟩
    · have hβ' : β' ≠ some α := by
        intro he₂
        subst he₁ he₂
        exact hτr (by simp [BC.Value.lifetimes])
      exact HiddenRBOk.mono (Γ' := Γ.addLive α)
        (BC.LftLe.addLive_of_ne hfresh (by simpa using hα₀))
        (BC.LftLe.addLive_of_ne hfresh hβ') (fun _ hm => hm) hlive
        (BC.LftDead.addLive_of_ne hfresh hβ') (hrb a' τ'_p β' τ'_f he₁)
    · obtain ⟨h₂, h₃⟩ := hmb β' τ'_p τ'_c he₁
      have hβ' : β' ≠ some α := by
        intro he₂
        subst he₁ he₂
        exact hτr (by simp [BC.Value.lifetimes])
      refine ⟨h₂, ?_⟩
      rcases h₃ with hd | hl | ⟨γ, hγ, hne, hl₁, hl₂⟩
      · exact Or.inl (BC.LftDead.addLive_of_ne hfresh hβ' hd)
      · exact Or.inr (Or.inl (BC.LftLe.addLive_of_ne hfresh (by simpa using hα₀) hl))
      · exact Or.inr (Or.inr ⟨γ, hlive hγ, hne,
          BC.LftLe.addLive_of_ne hfresh (by simpa using hα₀) hl₁,
          BC.LftLe.addLive_of_ne hfresh hβ' hl₂⟩)
  intro π res ℓ α₀ α' τ_p τ_s β₀ β τ_f_0 τ_f hr
  have hsub := hr.lifetimesNL_subset
  have hα₀ : α₀ ≠ α := fun he => hΩ (hsub (by subst he; simp [Value.lifetimesNL]))
  have hβ : β ≠ some α := fun he => hΩ (hsub (by
    subst he; simp [Value.lifetimesNL, optionalLifetimeSet]))
  refine HiddenRBOk.mono (Γ' := Γ.addLive α)
    (BC.LftLe.addLive_of_ne hfresh (by simpa using hα₀)) (BC.LftLe.addLive_of_ne hfresh hβ)
    (fun _ hm => hm) ?_ (BC.LftDead.addLive_of_ne hfresh hβ)
    (hrbs π res ℓ α₀ α' τ_p τ_s β₀ β τ_f_0 τ_f hr)
  · intro γ hγ
    simp only [LftCtx.toBC, Finset.mem_sdiff] at hγ ⊢
    exact ⟨Finset.mem_insert_of_mem hγ.1, hγ.2⟩

theorem Env.SimInvariant.addLive {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α) (hΩ : α ∉ Ω.lifetimesNL)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ (Γ.addLive α) [] Ω := by
  refine ⟨⟨Env.WellFormedAndLive.addLive hfresh hΩ h.core.wellFormedAndLive,
    Env.AnonDroppable.addLive hfresh hΩ h.core.wellFormedAndLive
      h.core.anonDroppable,
    /- `Γ.addLive α` grows the live set only, so `Γ.frozen` — the whole content
       of the *outer frames are frozen* invariant — is untouched
       (`doc/Proofs/llbca.typ`, § Environments: `Reorg-FreshLifetime` leaves `Ω`
       alone and only grows `Γ`). -/
    Env.OuterFramesFrozen.mono (Γ := Γ) (fun _ hα => hα) (fun _ hα => hα)
      h.core.outerFrozen⟩,
    h.closedCycles, h.borrowDepAcyclic, HiddenWf.addLive hfresh hΩ h.hiddenWf, ?_, ?cyclic, ?_⟩
  case cyclic =>
    exact CyclicSetsCovered.addLive hfresh
      (fun hr => h.core.wellFormedAndLive.allLive_read hr) h.cyclicSetsCovered
  -- `Γ.addLive α` keeps the hidden lifetimes and the constraints; the justifying
  -- orderings transport since the shorter lifetime of a constraint is not `α`.
  intro c hc
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle, hadt, hlog⟩ := h.hiddenConstraintsValid c hc
  have hne : (some c.shorter : Option Lifetime) ≠ some α := fun he =>
    (hfresh.2.2 c (Finset.mem_filter.mp hc).1).1 (Option.some.inj he)
  exact ⟨π_l, vis, ℓ, ρ, v_l, v, hr, BC.LftLe.addLive_of_ne hfresh hne hle,
    hadt, hlog.map_le (fun _ hx => BC.LftLe.addLive_of_ne hfresh hne hx)⟩
  · -- `shc_closed`: a fresh live lifetime changes no ordering between the lifetimes of `Ω`
    -- (`addLive_rev` and `addLive_of_ne`), hence neither the recorded constraints.
    have hiff : ∀ a b : Lifetime, a ≠ α → b ≠ α →
        (BC.LftLe (Γ.addLive α) (some a) (some b) ↔ BC.LftLe Γ (some a) (some b)) :=
      fun a b ha _ => ⟨fun h => (BC.Ctx.Le.addLive_rev α).lftLe h,
        fun h => BC.LftLe.addLive_of_ne hfresh (fun he => ha (Option.some.inj he)) h⟩
    intro π_b ℓ α₀ τ₀ α' τ π_l vis ρ v_l hb hh hl c hc
    have hα₀ : α₀ ≠ α := fun he => hΩ (by
      subst he
      exact hb.lifetimesNL_subset (by simp [Value.lifetimesNL]))
    have hvl : α ∉ v_l.lifetimesNL := fun h => hΩ ((hl.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))).lifetimesNL_subset h)
    obtain ⟨hceq, hshort⟩ := Value.sharedHiddenConstraints_congr_fresh hiff
      (.sharedExists (some α₀)) v_l hvl
      (fun ρ' h => by
        simp only [BC.ExtSubtypeMode.sharedExists.injEq, Option.some.injEq] at h
        exact h ▸ hα₀)
    rw [hceq] at hc
    have hc' := h.shcClosed π_b ℓ α₀ τ₀ α' τ π_l vis ρ v_l hb hh hl c hc
    exact BC.LftLe.addLive_of_ne hfresh (fun he => hshort c hc (Option.some.inj he)) hc'

theorem TyVarCtx.WellFormed.addLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Lifetime} (h : TyVarCtx.WellFormed D Δ Γ)
    (hfresh : Γ.fresh α) : TyVarCtx.WellFormed D Δ (Γ.addLive α) := by
  apply h.withLifetimes
  · intro name τ ht
    exact BC.Value.AllFrozen.addLive (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono (BC.Ctx.Le.frozenOnly_addLive hfresh)⟩

end BorrowCheck.LLBCA

end
