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
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- Head inversion of the validity of a BC type, lifetimes in normal form. -/
local macro "avl_simp" " at " h:ident : tactic =>
  `(tactic| simp only [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_shrBorrow,
    BC.Ty.ValidLifetimes_mutLoan, BC.Ty.ValidLifetimes_shrLoan,
    BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resLoan,
    BC.Ty.ValidLifetimes_box, BC.Ty.ValidLifetimes_tuple,
    BC.Ty.ValidLifetimes_ifThenElse, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftValidV_ofOpt, BC.LftValidV_free] at $h:ident)

private theorem avl_deadMutBorrow_base {Γ : BC.LftCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).AllValidLifetimes Γ) :
    BC.LftValid Γ α ∧ τ_p_0.ValidLifetimes Γ ∧ τ_p.ValidLifetimes Γ ∧
      τ_c_0.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ := by
  cases v? with
  | none => exact h
  | some w => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem avl_deadShrBorrow_base {Γ : BC.LftCtx} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {v? : Option Value}
    (h : (Value.deadShrBorrow α τ₀ τ v?).AllValidLifetimes Γ) :
    BC.LftValid Γ α ∧ τ₀.ValidLifetimes Γ ∧ τ.ValidLifetimes Γ := by
  cases v? with
  | none => exact h
  | some w => exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem BC.LftLe.addLive_aux {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    (β ≠ some α → BC.LftLe (Γ.addLive α) β γ) ∧
    (γ = some α → β ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) β δ) := by
  induction h with
  | refl heq =>
      exact ⟨fun _ => .reflOld heq, fun hb ha => (ha (heq.trans hb)).elim⟩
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
        | dead hmem₀ hnot =>
            subst hmem₀
            apply BorrowCheck.BC.LftDead.dead rfl
            intro hlive
            rcases Finset.mem_insert.mp hlive with heq | hlive
            · exact ha (by rw [heq])
            · exact hnot hlive
        | emptyDead hempty₀ =>
            subst hempty₀
            exact (.emptyDead rfl)
      exact ⟨fun ha => .deadLe (hdead ha),
        fun _ ha => ⟨_, ha, hdead ha, .refl⟩⟩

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
  exact .leDead (.emptyDead rfl) (BC.LftLe.addLive_of_ne hfresh hβ (.deadLe h))

/-- Adding a *live* lifetime is a weakening in the **reverse** direction: it
    only ever makes fewer lifetimes dead, and leaves the constraints alone. This
    is what transports the strict mode's "no dead shared loan" condition, which
    is anti-monotone in the context. -/
private theorem BC.Ctx.Le.addLive_rev {Γ : BC.LftCtx} (α : Lifetime) :
    BC.Ctx.Le (Γ.addLive α) Γ :=
  BC.Ctx.Le.of_subset Finset.Subset.rfl
    (fun _ hlive => BC.LftDead.dead rfl (fun hc => hlive (Finset.mem_insert_of_mem hc)))

private theorem BC.LftCtx.fresh_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) :
    (Γ.killOpt β).fresh α := by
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
    (Γ.addLive α).killOpt β = (Γ.killOpt β).addLive α := by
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
      change BC.LftLive ((Γ.addLive α).killOpt (some β)) x ↔
        x ∈ insert α (Γ.killOpt (some β)).live
      rw [BorrowCheck.BC.LftLive.kill_some_iff]
      change (x ∈ insert α Γ.live ∧
        ¬ BC.LftLe (Γ.addLive α) (some x) (some β)) ↔
        x ∈ insert α (Γ.killOpt (some β)).live
      by_cases hxa : x = α
      · subst x
        simp only [Finset.mem_insert, true_or, true_and, hnot, iff_true]
        trivial
      · simp only [Finset.mem_insert, hxa, false_or]
        change (BC.LftLive Γ x ∧
          ¬ BC.LftLe (Γ.addLive α) (some x) (some β)) ↔
          BC.LftLive (Γ.killOpt (some β)) x
        rw [BorrowCheck.BC.LftLive.kill_some_iff, horder x hxa]
    · ext x
      change x ∈ ((Γ.addLive α).killOpt (some β)).frozen ↔
        x ∈ (Γ.killOpt (some β)).frozen
      rw [BorrowCheck.BC.LftCtx.mem_frozen_kill_some,
        BorrowCheck.BC.LftCtx.mem_frozen_kill_some]
      change (x ∈ Γ.frozen ∧
        ¬ BC.LftLe (Γ.addLive α) (some x) (some β)) ↔
        (x ∈ Γ.frozen ∧ ¬ BC.LftLe Γ (some x) (some β))
      by_cases hx : x ∈ Γ.frozen
      · rw [horder x (fun heq => hfresh.2.1 (heq ▸ hx))]
      · simp [hx]
    · ext c
      change c ∈ ((Γ.addLive α).killOpt (some β)).constraints ↔
        c ∈ (Γ.killOpt (some β)).constraints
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
    {τs : List BC.Ty} (h : α ∈ acc) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => exact h
  | cons τ τs ih =>
      exact ih (Finset.mem_union.mpr (Or.inl h))

private theorem BC.mem_foldl_lifetimes_of_get
    {α : Lifetime} {acc : Finset Lifetime}
    {τs : List BC.Ty} (i : Nat) (hi : i < τs.length)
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

private theorem BC.Ty.not_mem_lifetimes_get
    {α : Lifetime} {τs : List BC.Ty}
    (h : α ∉ (BC.Ty.tuple τs).lifetimes)
    (i : Nat) (hi : i < τs.length) :
    α ∉ τs[i].lifetimes := by
  intro hmem
  apply h
  simpa only [BC.Ty.lifetimes] using
    (BC.mem_foldl_lifetimes_of_get (acc := ∅) i hi hmem)

private theorem BC.not_mem_foldl_lifetimes
    {α : Lifetime} {acc : Finset Lifetime}
    {τs : List BC.Ty}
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

private theorem BC.Ty.not_mem_tuple_lifetimes_of_get
    {α : Lifetime} {τs : List BC.Ty}
    (h : ∀ i (hi : i < τs.length),
      α ∉ τs[i].lifetimes) :
    α ∉ (BC.Ty.tuple τs).lifetimes := by
  simp only [BC.Ty.lifetimes]
  apply BC.not_mem_foldl_lifetimes
  · simp
  · intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact h i hi


/-- Entailment of an ADT's declared lifetime constraints survives adding a fresh
    live lifetime that the arguments do not mention. -/
private theorem BC.Ty.not_mem_adt_lifetimes_get
    {α : Lifetime} {T : String} {αs : List (Option BC.LftVar)}    {τs : List BC.Ty}
    (h : α ∉ (BC.Ty.adt T αs τs).lifetimes) :
    (∀ β ∈ αs, β ≠ some (.free α)) ∧
      ∀ i (hi : i < τs.length), α ∉ τs[i].lifetimes := by
  simp only [BC.Ty.lifetimes, Finset.mem_union, not_or] at h
  refine ⟨fun β hβ hβα => ?_, fun i hi hmem => ?_⟩
  · subst hβα
    exact h.1 (by
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨some (.free α), hβ, by simp [BC.LftVar.toFree?]⟩)
  · exact h.2 (BC.mem_foldl_lifetimes_of_get (acc := ∅) i hi hmem)

/-- If a lifetime occurs in none of the arguments of a folded ADT, it occurs in
    none of the instantiated declared field types either: `Value.substDecl`
    introduces no lifetime of its own (`BC.Ty.mem_substDecl_lifetimes`). -/
private theorem BC.Ty.not_mem_fieldTypes_lifetimes
    {α : Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs τf : List BC.Ty}
    (hfields : T_d.fieldTypes n αs τs = τf)
    (h : α ∉ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes) :
    ∀ k (hk : k < τf.length), α ∉ τf[k].lifetimes := by
  obtain ⟨hα, hτ⟩ := BC.Ty.not_mem_adt_lifetimes_get h
  intro k hk hmem
  subst hfields
  simp only [BC.TypeDecl.fieldTypes] at hmem
  simp only [List.getElem_map] at hmem
  rw [BC.Ty.subst_substParams] at hmem
  rcases BC.Ty.mem_substDecl_lifetimes _ hmem with hlft | ⟨v, hv, hvmem⟩
  · exact hα _ hlft rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hτ i hi hvmem

private theorem BC.Ty.not_mem_flatMap_lifetimes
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

private theorem BC.Ty.not_mem_adt_lifetimes_of_get
    {α : Lifetime} {T : String} {αs : List (Option BC.LftVar)}
    {τs : List BC.Ty}
    (hα : ∀ β ∈ αs, β ≠ some (.free α))
    (h : ∀ i (hi : i < τs.length), α ∉ τs[i].lifetimes) :
    α ∉ (BC.Ty.adt T αs τs).lifetimes := by
  simp only [BC.Ty.lifetimes, Finset.mem_union, not_or]
  refine ⟨BC.Ty.not_mem_flatMap_lifetimes hα, ?_⟩
  apply BC.not_mem_foldl_lifetimes
  · simp
  · intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact h i hi

private theorem BC.Ty.not_mem_cons_lifetimes_of_get
    {α : Lifetime} {T : String} {n : Nat}
    {τs υs : List BC.Ty}
    (hυ : ∀ k (hk : k < υs.length), α ∉ υs[k].lifetimes) :
    α ∉ (BC.Ty.cons T n τs υs).lifetimes := by
  simpa only [BC.Ty.lifetimes] using BC.Ty.not_mem_tuple_lifetimes_of_get hυ


private theorem BC.Tys.ValidLifetimes.of_get {Γ : BC.LftCtx}
    {τs : List BC.Ty}
    (h : ∀ i (hi : i < τs.length),
      BC.Ty.ValidLifetimes Γ τs[i]) :
    BC.Tys.ValidLifetimes Γ τs := by
  refine BC.Tys.allValid_iff.mpr fun τ hτ => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h i hi

private theorem BC.Ty.ValidLifetimes.not_mem_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Ty}
    (hfresh : Γ.fresh α) (hall : BC.Ty.ValidLifetimes Γ τ) :
    α ∉ τ.lifetimes :=
  fun hm => hfresh.1 (BC.Ty.lifetimes_allLive hall α hm)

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
    {α : Lifetime} {τ₀ τ₁ : BC.Ty}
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
    {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Ty}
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
    {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Ty}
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

private theorem BC.Ty.ValidLifetimes.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Ty}
    (hall : BC.Ty.ValidLifetimes Γ τ) :
    BC.Ty.ValidLifetimes (Γ.addLive α) τ :=
  BC.Ty.ValidLifetimes.monoLive (fun _ hl => Finset.mem_insert_of_mem hl) hall

private theorem BC.Ty.AllFrozen.not_mem_lifetimes
    {Γ : BC.LftCtx} {α : Lifetime} {τ : BC.Ty}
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
  induction τ using BC.Ty.induct with
  | symbolic => simp [BC.Ty.lifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.AllFrozen] at hall
      simp only [BC.Ty.lifetimes, Finset.mem_union, not_or]
      exact ⟨ih₀ hall.1, ih₁ hall.2⟩
  | resLoan β p c γ f ihp ihc ihf =>
      simp only [BC.Ty.AllFrozen] at hall
      simp only [BC.Ty.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨⟨hopt hall.1, ihp hall.2.2.1⟩, ihc hall.2.2.2.1⟩,
        hopt hall.2.1⟩, ihf hall.2.2.2.2⟩
  | resBorrow β p γ f ihp ihf =>
      simp only [BC.Ty.AllFrozen] at hall
      simp only [BC.Ty.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨⟨hopt hall.1, ihp hall.2.2.1⟩, hopt hall.2.1⟩, ihf hall.2.2.2⟩
  | lit => simp [BC.Ty.lifetimes]
  | var => simp [BC.Ty.lifetimes]
  | tuple τs ihs =>
      simp only [BC.Ty.AllFrozen] at hall
      exact BC.Ty.not_mem_tuple_lifetimes_of_get (fun i hi =>
        ihs τs[i] (List.getElem_mem hi)
          (hall τs[i] (List.getElem_mem hi)))
  | adt T αs τs ihs =>
      simp only [BC.Ty.AllFrozen] at hall
      refine BC.Ty.not_mem_adt_lifetimes_of_get (fun β hβ => ?_)
        (fun i hi => ihs τs[i] (List.getElem_mem hi)
          (hall.2 τs[i] (List.getElem_mem hi)))
      intro heq
      have := hall.1 β hβ
      subst heq
      simp only [BorrowCheck.BC.LftFrozenOptOrBound, BC.LftFrozenOpt] at this
      exact hfresh.2.1 this
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.AllFrozen] at hall
      exact BC.Ty.not_mem_cons_lifetimes_of_get
        (fun k hk => ihυ υs[k] (List.getElem_mem hk)
          (hall υs[k] (List.getElem_mem hk)))
  | mutBorrow β τ_p τ_c ihp ihc =>
      simp only [BC.Ty.AllFrozen] at hall
      simp only [BC.Ty.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨hopt hall.1, ihp hall.2.1⟩, ihc hall.2.2⟩
  | shrBorrow β τ ih
  | mutLoan β τ ih
  | shrLoan β τ ih =>
      simp only [BC.Ty.AllFrozen] at hall
      simp only [BC.Ty.lifetimes, Finset.mem_union, not_or]
      exact ⟨hopt hall.1, ih hall.2⟩
  | box τ ih =>
      simp only [BC.Ty.AllFrozen] at hall
      simpa only [BC.Ty.lifetimes] using ih hall
  | bot => simp [BC.Ty.lifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.AllFrozen] at hall
      have htup := BC.Ty.not_mem_tuple_lifetimes_of_get (α := α) (τs := τs) (fun i hi =>
        ihs τs[i] (List.getElem_mem hi) (hall.2.1 τs[i] (List.getElem_mem hi)))
      simp only [BC.Ty.lifetimes] at htup
      simp only [BC.Ty.lifetimes, Finset.mem_union, not_or]
      exact ⟨⟨fun hm => hfresh.2.1 (hall.1 α hm), htup⟩, ih hall.2.2⟩
  | variants T τs V _ ihV =>
      simp only [BC.Ty.AllFrozen] at hall
      intro hmem
      obtain ⟨υs, hυs, υ, hυ, hα⟩ := BC.Ty.mem_lifetimes_variants.mp hmem
      exact ihV υs hυs υ hυ (hall υs hυs υ hυ) hα

private theorem BC.Ty.AllFrozen.addLive
    {Γ : BC.LftCtx} {α : Lifetime} {τ : BC.Ty}
    (hall : τ.AllFrozen Γ) : τ.AllFrozen (Γ.addLive α) := by
  induction τ using BC.Ty.induct with
  | symbolic => simp only [BC.Ty.AllFrozen]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ⟨ih₀ hall.1, ih₁ hall.2⟩
  | resLoan β p c γ f ihp ihc ihf =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ⟨hall.1, hall.2.1, ihp hall.2.2.1, ihc hall.2.2.2.1, ihf hall.2.2.2.2⟩
  | resBorrow β p γ f ihp ihf =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ⟨hall.1, hall.2.1, ihp hall.2.2.1, ihf hall.2.2.2⟩
  | lit => simp only [BC.Ty.AllFrozen]
  | var => simp only [BC.Ty.AllFrozen]
  | tuple τs ihs =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      intro τ hτ
      exact ihs τ hτ (hall τ hτ)
  | adt T αs τs ihs =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ⟨hall.1, fun τ hτ => ihs τ hτ (hall.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact fun υ hυ => ihυ υ hυ (hall υ hυ)
  | mutBorrow β τ_p τ_c ihp ihc =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ⟨hall.1, ihp hall.2.1, ihc hall.2.2⟩
  | shrBorrow β τ ih
  | mutLoan β τ ih
  | shrLoan β τ ih =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ⟨hall.1, ih hall.2⟩
  | box τ ih =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ih hall
  | bot => simp only [BC.Ty.AllFrozen]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact ⟨hall.1, fun τ' hτ' => ihs τ' hτ' (hall.2.1 τ' hτ'), ih hall.2.2⟩
  | variants T τs V _ ihV =>
      simp only [BC.Ty.AllFrozen] at hall ⊢
      exact fun υs hυs υ hυ => ihV υs hυs υ hυ (hall υs hυs υ hυ)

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

private theorem BC.LftValid.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (h : BC.LftValid Γ β) :
    BC.LftValid (Γ.addLive α) β := by
  rcases h with h | h
  · exact Or.inl h
  · cases β with
    | none => exact h.elim
    | some β => exact Or.inr (Finset.mem_insert_of_mem h)

private theorem BC.LftValid.ne_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) (h : BC.LftValid Γ β) :
    β ≠ some α := by
  rintro rfl
  exact hfresh.1 (BC.LftValid_some.mp h)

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

private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
                BC.LftValid Γ β → BC.LftValid (Γ.addLive α) β := by
              intro β hβ
              cases β with
              | none => exact Or.inl rfl
              | some β => exact BC.LftValid.addLive hβ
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
                  fun τ hτ => BC.Ty.ValidLifetimes.addLive (h.2.1 τ hτ), hfields⟩
        | variants T n? τs vs V =>
            refine ⟨Values.AllValidLifetimes.of_get (fun i hi => ?_),
              BC.Ty.ValidLifetimes.addLive h.2⟩
            refine ih vs[i] ?_
              (h.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.variants.sizeOf_spec] at hsize
            omega
        | mutLoan ℓ α₀ β τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              BC.Ty.ValidLifetimes.addLive h.2.2.1,
              fun τ hτ => BC.Ty.ValidLifetimes.addLive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ β τ_p_0 τ_p v =>
            refine ⟨BC.LftLive.addLive h.1, ?_,
              BC.Ty.ValidLifetimes.addLive h.2.2.1,
              BC.Ty.ValidLifetimes.addLive h.2.2.2.1,
              ih v (by simp_all; omega) h.2.2.2.2⟩
            cases β with
            | none => exact Or.inl rfl
            | some β => exact BC.LftValid.addLive h.2.1
        | deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c ov =>
            have hβ : BC.LftValid (Γ.addLive α) β := by
              cases β with
              | none => exact Or.inl rfl
              | some β => exact BC.LftValid.addLive (avl_deadMutBorrow_base h).1
            cases ov with
            | none =>
                exact ⟨hβ, BC.Ty.ValidLifetimes.addLive h.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2.2.2⟩
            | some v =>
                exact ⟨hβ, BC.Ty.ValidLifetimes.addLive h.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2.2.2⟩
        | cyclicMutLoan | cyclicMutBorrow =>
            exact Value.AllValidLifetimes.monoLive (fun _ hl => Finset.mem_insert_of_mem hl) h
        | virtualMutLoan α₀ β v τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Ty.ValidLifetimes.addLive h.2.2.2.1,
              fun τ hτ => BC.Ty.ValidLifetimes.addLive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => exact Or.inl rfl
            | some β => exact BC.LftValid.addLive h.1
        | shrLoan vis ℓ β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => exact Or.inl rfl
            | some β => exact BC.LftValid.addLive h.1
        | shrBorrow ℓ α₀ τ₀ β τ =>
            refine ⟨BC.LftLive.addLive h.1,
              BC.Ty.ValidLifetimes.addLive h.2.1, ?_,
              BC.Ty.ValidLifetimes.addLive h.2.2.2⟩
            cases β with
            | none => exact Or.inl rfl
            | some β => exact BC.LftValid.addLive h.2.2.1
        | deadShrBorrow β τ₀ τ ov =>
            have hβ : BC.LftValid (Γ.addLive α) β := by
              cases β with
              | none => exact Or.inl rfl
              | some β => exact BC.LftValid.addLive (avl_deadShrBorrow_base h).1
            cases ov with
            | none =>
                exact ⟨hβ, BC.Ty.ValidLifetimes.addLive h.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2⟩
            | some v =>
                exact ⟨hβ, BC.Ty.ValidLifetimes.addLive h.2.1,
                  BC.Ty.ValidLifetimes.addLive h.2.2.1, ih v (by simp_all; omega) h.2.2.2⟩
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
  | enterDeadMutBorrow hv _ ih =>
      exact .enterDeadMutBorrow hv (ih hk)
  | enterDeadShrBorrow hv _ ih =>
      exact .enterDeadShrBorrow hv (ih hk)
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup hP (ih hk)

  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup hP (ih hk)
  | fieldVariants hv hlookup hP _ ih =>
      exact .fieldVariants hv hlookup hP (ih hk)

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
  | enterDeadMutBorrow heq _ ih =>
      subst heq
      exact ih hv.2.2.2.2.2
  | enterDeadShrBorrow heq _ ih =>
      subst heq
      exact ih hv.2.2.2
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
  | fieldVariants heq hlookup _ _ ih =>
      subst heq
      exact ih (hv.read (.fieldVariants rfl hlookup rfl (.base rfl rfl)))


private theorem avl_mutLoan {Γ : BC.LftCtx} {b : Option Lifetime} {τ : BC.Ty}
    (hb : BC.LftValid Γ b) (hτ : BC.Ty.ValidLifetimes Γ τ) :
    BC.Ty.ValidLifetimes Γ (.mutLoan ↑b τ) :=
  BC.Ty.ValidLifetimes_mutLoan.mpr
    ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] using hb, hτ⟩

private theorem avl_mutBorrow {Γ : BC.LftCtx} {b : Option Lifetime} {p τ : BC.Ty}
    (hb : BC.LftValid Γ b) (hp : BC.Ty.ValidLifetimes Γ p)
    (hτ : BC.Ty.ValidLifetimes Γ τ) :
    BC.Ty.ValidLifetimes Γ (.mutBorrow ↑b p τ) :=
  BC.Ty.ValidLifetimes_mutBorrow.mpr
    ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] using hb, hp, hτ⟩

private theorem closed_mutLoan {b : Option Lifetime} {τ : BC.Ty} (h : τ.Closed) :
    (BC.Ty.mutLoan ↑b τ).Closed :=
  ⟨by simp, h⟩

private theorem closed_mutBorrow {b : Option Lifetime} {p τ : BC.Ty} (hp : p.Closed)
    (h : τ.Closed) : (BC.Ty.mutBorrow ↑b p τ).Closed :=
  ⟨by simp, hp, h⟩

private theorem wfL_latestFuture {Δ : TyVarCtx} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : τ_f.WellFormed D Δ.toBC) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (latestFuture τ_f τs).WellFormedL D Δ.toBC :=
  (BC.Ty.WellFormed.latestFuture hf hs).toL

private theorem subtypeSequence.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : τ_f.WellFormed D Δ.toBC) (hws : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hf : BC.Ty.ValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Ty.ValidLifetimes Γ τ)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (Γ.addLive α) Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.addLive hD hΑ hwf.toL
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hf)
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh
          (hs τ (by simp))) (hwf.closed _) ((hws τ (by simp)).closed _) h.1,
        ih (hws τ (by simp)) (fun τ' hτ' => hws τ' (by simp [hτ'])) (hs τ (by simp))
          (fun τ' hτ' => hs τ' (by simp [hτ'])) h.2⟩

private theorem BC.LftSet.filterLe_ne_fresh {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} (hfresh : Γ.fresh α) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, β ≠ some α :=
  fun _ hβ => BC.LftValid.ne_fresh hfresh (BC.LftSet.mem_filterLe.mp hβ).1.valid

private theorem Forgettable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
     inside the motive: the two indices are grown by different rules (for
     example `Value.WellFormed` grows its index at hidden shared loans too). -/
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      (∀ β ∈ Α, β ≠ some α) →
      Value.AllValidLifetimes Γ v →
      (∃ Α_w : BC.LftSet, Value.WellFormed D Δ Γ Α_w v allowDead) →
      Forgettable D Δ (Γ.addLive α) Α inside v)
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
    intros; trivial
  case fnPtr =>
    intro _ inside v f τs τ_fn τ_fn_0 hv _ _ _
    exact .fnPtr hv
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanLeft | activatedResBorrowLeft | activatedResLoanRight
  | activatedResBorrowRight =>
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
  case variants => intros; trivial
  case consVariants => intros; trivial
  case variantsCons => intros; trivial
  case variantsAdt => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case deadMutBorrowValue => intros; trivial
  case deadShrBorrowValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case resLoan =>
    intro Α inside source c res vis ℓ a₀ b₀ γ b p f ts hv ht hc hf ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hfutureWf := BC.Ty.WellFormed.latestFuture hw.2.2.2.2.2.2.2.2.2.2.1
      hw.2.2.2.2.2.2.2.2.2.2.2
    have hfutureLive := BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.2.2.1
      hal.2.2.2.2.2.2.2
    have hmlWf : BC.Ty.WellFormedL D Δ.toBC (.mutLoan b (latestFuture f ts)) :=
      BC.Ty.WellFormedL.mutLoan_iff.mpr hfutureWf.toL
    have hmlLive : BC.Ty.ValidLifetimes Γ (.mutLoan b (latestFuture f ts)) :=
      avl_mutLoan hal.2.2.2.1 hfutureLive
    have hne := BC.LftValid.ne_fresh hfresh hal.2.1
    have hf' := BC.Forgettable.addLive hD hΑ hmlWf
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hmlLive)
      (closed_mutLoan (hfutureWf.closed _))
      hf
    have hcLive := toBC_allLive (hw.2.2.2.1.weak hD) hal.2.2.2.2.1 rfl
    have ht' := BC.Subtype.addLive hD BC.LftSet.empty_ne
      hw.2.2.2.1.toBC (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hcLive)
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
      (hw.2.2.2.1.weak hD).toBC_closed (hw.2.2.2.2.2.2.2.2.2.1.closed _) ht
    rw [← BC.LftCtx.addLive_kill hfresh hne] at ht'
    exact .resLoan rfl ht'
      (ih (BC.LftSet.filterLe_ne_fresh hfresh) hal.2.2.2.2.1
        ⟨_, hw.2.2.2.1⟩).change_alpha_inside hf'
  case resBorrow =>
    intro Α inside res_b source ℓ a₀ a b₀ β p f₀ f ts hv hf hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hcurrentWf :=
      wfL_latestFuture hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2
    have hcurrentLive :=
      BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2.2.2
    have hmbWf : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Ty.WellFormedL.mutBorrow_iff.mpr
        ⟨hw.2.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.1.toL, hcurrentWf⟩
    have hmbLive : BC.Ty.ValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      avl_mutBorrow hal.2.2.2.1 hal.2.2.2.2.2.2.1 hcurrentLive
    exact .resBorrow rfl (BC.Forgettable.addLive hD hΑ hmbWf
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hmbLive)
      (closed_mutBorrow (hw.2.2.2.2.2.2.2.2.1.closed _)
        ((BC.Ty.WellFormed.latestFuture hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2).closed _))
      hf)
  case cyclicResLoan =>
    intro Α inside source c vis ℓ Α_c b₀ b f ts hv hf hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmlWf : BC.Ty.WellFormedL D Δ.toBC (.mutLoan (some b) (latestFuture f ts)) :=
      BC.Ty.WellFormedL.mutLoan_iff.mpr
        (wfL_latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2)
    have hmlLive : BC.Ty.ValidLifetimes Γ (.mutLoan (some b) (latestFuture f ts)) :=
      avl_mutLoan (b := some b) (BC.LftValid_some.mpr hal.2.1)
        (BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2)
    exact .cyclicResLoan rfl (BC.Forgettable.addLive hD hΑ hmlWf
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hmlLive)
      (closed_mutLoan (b := some b)
        ((BC.Ty.WellFormed.latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2).closed _))
      hf)
  case cyclicResBorrow =>
    intro Α inside source ℓ Α_c b₀ β f₀ f p ts hv hf hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmbWf : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Ty.WellFormedL.mutBorrow_iff.mpr
        ⟨hw.2.2.1, hw.2.2.2.2.2.1.toL,
          wfL_latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2⟩
    have hmbLive : BC.Ty.ValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      avl_mutBorrow hal.2.1 hal.2.2.2.2.1
        (BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.2.2.1 hal.2.2.2.2.2.2)
    exact .cyclicResBorrow rfl (BC.Forgettable.addLive hD hΑ hmbWf
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hmbLive)
      (closed_mutBorrow (hw.2.2.2.2.2.1.closed _)
        ((BC.Ty.WellFormed.latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2).closed _))
      hf)
  case activatedResLoan =>
    intro Α inside source child γ β p c f hv hf hi ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Ty.ValidLifetimes Γ (.resLoan γ p c β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    have htypeCl : (BC.Ty.resLoan γ p c β f).Closed := by
      simpa only [Value.toBC] using (hw.weak hD).toBC_closed
    exact .activatedResLoan rfl
      (BC.Forgettable.addLive hD hΑ hw.2.1.toL
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeCl hf)
      (ih hΑ hal.2.2.1 ⟨Α_w, hw.2.2.1⟩)
  case activatedResBorrow =>
    intro Α inside source child γ β p f hv hf hi ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Ty.ValidLifetimes Γ (.resBorrow γ p β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    have htypeCl : (BC.Ty.resBorrow γ p β f).Closed := by
      simpa only [Value.toBC] using (hw.weak hD).toBC_closed
    exact .activatedResBorrow rfl
      (BC.Forgettable.addLive hD hΑ hw.1.toL
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeCl hf)
      (ih hΑ hal.2.2.1 ⟨Α_w, hw.2.1⟩)
  case ifThenElse =>
    intro Α inside source child s b τ_i_0 τ hv hc ht ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    exact .ifThenElse rfl (ih hΑ hal.1 ⟨Α_w, hw.1⟩)
      (BC.Forgettable.addLive hD hΑ hw.2.1.toL
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2) (hw.2.1.closed _) ht)
  case lit =>
    intro _ inside v q lv hv _ _ _
    exact .lit hv
  case var =>
    intro _ inside v v_inner name hv hconstraint _ _ _
    exact .var hv hconstraint
  case tuple =>
    intro _ inside v vs hv hcomponents ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .tuple rfl (fun i hi =>
      ih i hi hΑ (Values.AllValidLifetimes.get hal i hi)
        ⟨Α_w, Values.WellFormed.get hwf i hi⟩)
  case adt =>
    intro _ inside v T T_d n cns αs τs vs
      hv hd hshape hlenτ hm hlenvs hclause hfields ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    refine .adt rfl hd hshape hlenτ hm hlenvs ?_ ?_
    · intro hc
      obtain ⟨lfts, he, hα, hhead⟩ := hclause hc
      have hwHead : BC.Ty.WellFormedL D Δ.toBC (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        obtain ⟨Td, hdw, _, hαw, hτw, _⟩ := hwf.1
        exact BC.Ty.WellFormedL.adt_iff.mpr
          ⟨⟨Td, hdw, by simpa using (hαw lfts he).symm, hτw.symm⟩, fun τ hτ => (hwf.2.2 τ hτ).toL⟩
      have hall : BC.Ty.ValidLifetimes Γ (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
        rw [he] at hal
        refine BC.Ty.ValidLifetimes_adt.mpr ⟨fun β hβ => ?_, hal.2.1⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hβ
        exact BC.LftValidV_ofOpt.mpr (hal.1 _ ha)
      have hcl : (BC.Ty.adt T (lfts.map BC.LftVar.ofOpt) τs).Closed :=
        ⟨fun β hβ => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hβ
          exact BC.LftVar.closed_ofOpt a,
          BC.Tys.LC_iff.mpr fun τ hτ => (hwf.2.2 τ hτ).closed _⟩
      exact ⟨lfts, he, hα, BC.Forgettable.addLive hD hΑ hwHead
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hall) hcl hhead⟩
    · intro k hk
      exact ih k hk hΑ
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        ⟨Α_w, Values.WellFormed.get hwf.2.1 k hk⟩
  case variants =>
    intro _ inside v T n τs vs V hv hfields hbc ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    refine .variants rfl (fun k hk => ih k hk hΑ
      (hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
      ⟨Α_w, Values.WellFormed.get hwf.2.2 k hk⟩) ?_
    obtain ⟨hnone, ⟨T_d, hd, -, hV, -⟩, -⟩ := hwf
    rcases hV.variants_phantom_or_empty hnone with hV₀ | hempty
    · exact BC.Forgettable.addLive hD hΑ hV₀.toL
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2) (hV₀.closed _) hbc
    · obtain ⟨-, ⟨T_d', hd', hτlen, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
      obtain rfl := hd.unique hd'
      rw [List.length_set] at hVlen
      exact .variants rfl hd hτlen hVlen.symm (fun m υs h => by rw [hempty m] at h; cases h)
        (fun m υs h => by rw [hempty m] at h; cases h)
  case mutBorrow =>
    intro _ inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub
      hinner ih _ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hτ_c : BC.Ty.ValidLifetimes Γ v_c.toBC :=
      toBC_allLive (hwf.2.2.2.1.weak hD) hal.2.2.2.2 rfl
    have hwτ_c : BC.Ty.WellFormedL D Δ.toBC v_c.toBC :=
      Value.WellFormed.toBC hwf.2.2.2.1
    have hsub' := BC.Subtype.addLive hD BC.LftSet.empty_ne hwτ_c
      (BC.Ty.ValidLifetimes.not_mem_lifetimes
        hfresh hτ_c)
      (BC.Ty.ValidLifetimes.not_mem_lifetimes
        hfresh hal.2.2.2.1) (hwf.2.2.2.1.weak hD).toBC_closed (hwf.2.2.2.2.closed _) hsub
    rw [← BC.LftCtx.addLive_kill hfresh
      (BC.LftValid.ne_fresh hfresh hal.2.1)] at hsub'
    exact .mutBorrow rfl hsub'
      (ih (BC.LftSet.filterLe_ne_fresh hfresh) hal.2.2.2.2
        ⟨_, hwf.2.2.2.1⟩).change_alpha_inside
  case deadMutBorrow =>
    intro _ inside v β τ_p_0 τ_p τ_c_0 τ_c v? hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    replace hwf := Value.WellFormed.deadMutBorrow_iff.mp hwf
    have hal' : BC.LftValid Γ β ∧ τ_p.ValidLifetimes Γ ∧ τ_c.ValidLifetimes Γ := by
      cases v? with
      | none => exact ⟨hal.1, hal.2.2.1, hal.2.2.2.2⟩
      | some w => exact ⟨hal.1, hal.2.2.1, hal.2.2.2.2.1⟩
    have hall : BC.Ty.ValidLifetimes Γ (.mutBorrow β τ_p τ_c) :=
      avl_mutBorrow hal'.1 hal'.2.1 hal'.2.2
    have hwb : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow β τ_p τ_c) :=
      BC.Ty.WellFormedL.mutBorrow_iff.mpr ⟨hwf.1, hwf.2.2.1.toL, hwf.2.2.2.1.toL⟩
    exact .deadMutBorrow rfl
      (BC.Forgettable.addLive hD hΑ hwb
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hall)
        (closed_mutBorrow (hwf.2.2.1.closed _) (hwf.2.2.2.1.closed _))
        hforget)
  case mutLoan =>
    intro _ inside v vis ℓ β₀ β τ_f τs hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Ty.ValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Ty.ValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Ty.ValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) (BC.LftValid_some.mpr hal.2.1) hlatest
    exact .mutLoan rfl
      (BC.Forgettable.addLive hD hΑ
        (BC.Ty.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hall)
        (closed_mutLoan (b := some _) ((BC.Ty.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2).closed _))
        hforget)
  case cyclicMutLoan =>
    /- Mirrors `Forgettable-MutableLoan`; a cyclic loan's lifetime is optional,
       so the BC image is `mut_loan β (latest τ_f τs)` with `β : Option`. -/
    intro _ inside v vis ℓ Α_c β τ_f τs hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Ty.ValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Ty.ValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Ty.ValidLifetimes Γ (.mutLoan β (latestFuture τ_f τs)) :=
      avl_mutLoan hal.1 hlatest
    exact .cyclicMutLoan rfl
      (BC.Forgettable.addLive hD hΑ
        (BC.Ty.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hall)
        (closed_mutLoan (b := _) ((BC.Ty.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2).closed _))
        hforget)
  case cyclicMutBorrow =>
    /- Both obligations are directly on the stored types, so no `ToBC` premise
       has to be transported. -/
    intro _ inside v v_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    exact .cyclicMutBorrow rfl
      (BC.Subtype.addLive hD BC.LftSet.empty_ne hwf.2.2.2.2.2.1.toL
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
        (hwf.2.2.2.2.2.1.closed _) (hwf.2.2.2.2.1.closed _) hsub)
      (BC.Forgettable.addLive hD (BC.LftSet.filterLe_ne_fresh hfresh) hwf.2.2.2.2.2.1.toL
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (hwf.2.2.2.2.2.1.closed _) hforgetC).change_alpha_inside
  case virtualMutLoan =>
    intro _ inside v v_inner β₀ β τ_f τs hv hforget
      hinner ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Ty.ValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Ty.ValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2
    have hall :
        BC.Ty.ValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      avl_mutLoan (b := some _) (BC.LftValid_some.mpr hal.2.1) hlatest
    exact .virtualMutLoan rfl
      (BC.Forgettable.addLive hD hΑ
        (BC.Ty.WellFormedL.mutLoan_iff.mpr
          (wfL_latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2))
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hall)
        (closed_mutLoan (b := some _) ((BC.Ty.WellFormed.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2).closed _))
        hforget)
      (ih hΑ hal.2.2.1 ⟨Α_w, hwf.1⟩)
  case fakeMutLoan =>
    intro _ inside v v_inner β hv hallow hinner ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .fakeMutLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftValid.ne_fresh hfresh hal.1)))
      (ih hΑ hal.2 ⟨Α_w, hwf⟩)
  case shrLoan =>
    /- `Forgettable-SharedLoan`'s side condition now also allows the loan's
       lifetime to sit below an element of `Α`; that `LftLe` transports by
       `BC.LftLe.addLive_of_ne`, exactly as the deadness disjunct does. -/
    intro Α₀ inside v v_inner vis ℓ β hv hallow hinner ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    have hne := BC.LftValid.ne_fresh hfresh hal.1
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
    refine .shrLoan rfl (fun hvis => ?_) (ih hΑ' hal.2 ⟨_, hwf.2⟩)
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (BC.LftDead.addLive_of_ne hfresh hne hdead))
    · exact Or.inr (Or.inr
        ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle⟩)
  case shrBorrow =>
    intro _ inside v ℓ β₀ τ₀ β τ hv _ _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro _ inside v β τ₀ τ v? hv _ _ _
    exact .deadShrBorrow hv
  case box =>
    intro _ inside v v_inner hv hinner ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .box rfl (ih hΑ hal ⟨Α_w, hwf⟩)
  case bot =>
    intro _ inside v v_inner τ hv _ _ _
    exact .bot hv
  case a => exact hΑ
  case a => exact hal
  case a => exact ⟨Α_w, hwf⟩

/-- Typing transports to an extended lifetime context: exact conversion is
    context-free, and the BC subtyping step transports by `BC.Subtype.addLive`
    once the fresh lifetime is known to occur in neither side. -/
private theorem HasType.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α Α_w : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (hτ : BC.Ty.ValidLifetimes Γ τ) (hτc : τ.Closed)
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (Γ.addLive α) Α v τ := by
  have hv := toBC_allLive (hwf.weak hD) hal rfl
  exact BC.Subtype.addLive hD hΑ (Value.WellFormed.toBC hwf)
    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hv)
    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hτ) (hwf.weak hD).toBC_closed hτc h

private theorem BC.LftSet.filterLe_addLive_retarget {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option Lifetime} {Α : BC.LftSet} (hfresh : Γ.fresh α) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead (Γ.addLive α) β ∨
      ∃ γ ∈ BC.LftSet.filterLe (Γ.addLive α) μ Α, BC.LftLe (Γ.addLive α) β γ := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  have hne := BC.LftValid.ne_fresh hfresh hv.valid
  have hv' : BC.LftLiveOpt (Γ.addLive α) β := by
    rcases β with _ | b
    · exact hv.elim
    · exact BC.LftLive.addLive hv
  exact Or.inr ⟨β, BC.LftSet.mem_filterLe.mpr ⟨hv', BC.LftLe.addLive_of_ne hfresh hne hle,
    γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hβγ⟩, BC.LftLe.refl⟩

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
private theorem Value.WellFormed.fnPtr_addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hal : Value.AllValidLifetimes Γ (.fnPtr f τs τ_fn τ_fn_0))
    (h : Value.WellFormed D Δ Γ Α (.fnPtr f τs τ_fn τ_fn_0) allowDead) :
    Value.WellFormed D Δ (Γ.addLive α) Α (.fnPtr f τs τ_fn τ_fn_0) allowDead := by
  have hτv : ∀ τ ∈ τs, τ.ValidLifetimes Γ := hal.1
  have hvfn : τ_fn.ValidLifetimes Γ := hal.2.1
  have hv₀ : τ_fn_0.ValidLifetimes Γ := hal.2.2
  have hαΓ : α ∉ Γ.live := hfresh.1
  have hlive : ∀ x, BC.LftLive Γ x → BC.LftLive (Γ.addLive α) x :=
    fun _ hx => Finset.mem_insert_of_mem hx
  have hαlft : ∀ {τ : BC.Ty}, τ.ValidLifetimes Γ → α ∉ τ.lifetimes :=
    fun hv hm => hαΓ (BC.Ty.lifetimes_allLive hv α hm)
  have hliveA : ∀ x, x ∈ (Γ.addLive α).live ↔ x = α ∨ x ∈ Γ.live := fun x => Finset.mem_insert
  obtain ⟨f_d, hf, hlτ, -, -, -, -, -, -, hwfn, hwfs, -, -, -, -, -, hpin, hw₀, -⟩ :=
    id h
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hwfs τ hτ).closed
  -- the constraints of the pinned type avoid `α`
  have hαC₀ : ∀ {n C₀ τs_fn τ'}, τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
      α ∉ BC.LftVarConstraint.lifetimes C₀ := by
    intro n C₀ τs_fn τ' heq hm
    refine hαlft hv₀ ?_
    rw [heq]
    simp only [BC.Ty.lifetimes, Finset.mem_union]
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
      BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {α} ∪ BC.Tys.fullLifetimes τs ∪ K) hfr
    have hτβ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.lifetimes := fun x hx v hv hxv =>
      hfr.not_mem hx (Finset.mem_union_right _
        (BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩)))
    have hτβ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.fullLifetimes := by
      intro x hx v hv hxv
      exact hfr'.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _
        (BC.Tys.mem_foldl_fullLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩))))
    have hκβ' : ∀ x ∈ βs', some x ∉ κs := by
      intro x hx hκ
      exact hfr'.not_mem hx (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨some x, List.mem_toFinset.mpr hκ, by simp⟩))
    -- re-choosing `β⃗` may rename lifetimes of the layout annotations of `τ⃗`
    have hwL : ∀ τ ∈ τs, τ.WellFormedLayout D Δ.toBC := fun τ hτ => (hwfs τ hτ).toLayout
    have hLE := BC.FunDecl.sig_layoutEquivalent_rename hD hf ρ hmap hfix hκβ' hτβ' hτβ hlτ hwL
    have hvsig := hκv.1
    have hwsig := BC.FunDecl.sig_wellFormedLayout hD hf (Δ := Δ.toBC) βs κs hlτ hwL
    have hwsig' := BC.FunDecl.sig_wellFormedLayout hD hf (Δ := Δ.toBC) βs'
      (κs.map (Option.map ρ)) hlτ hwL
    refine ⟨n, C₀, τs_fn, τ', heq, βs', κs.map (Option.map ρ), hfr'.mono fun x hx => ?_,
      by simpa using hlenκ, ?_, ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_union, Finset.mem_singleton, BC.LftCtx.mem_lifetimes_iff_live,
          hliveA] at hx ⊢
        tauto
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (BC.Tys.lifetimes_subset_fullLifetimes τs hx))
    · exact BC.SubtypeM.trans (hLE.subtypeRecCS hD .shared Δ.toBC (Γ.addLive α) ∅ (hwsig.closed _)
        (hwsig'.closed _) hwsig.toL hwsig'.toL).2
        (BC.SharedSubtype.addLive hD hwsig.toL (hαlft hvsig) (hαlft hv₀) (hwsig.closed _)
          hw₀.closed hsub)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← BC.Ty.allValid_eraseLayout_iff,
        ← f_d.sig_eraseLayout_rename ρ hmap hfix hκβ' hτβ' hτβ, BC.Ty.allValid_eraseLayout_iff]
      exact BC.Ty.ValidLifetimes.monoLive hlive hvsig
  have hsig' : FnPtrSig D Δ (Γ.addLive α) allowDead f_d τs τ_fn_0 := by
    cases allowDead with
    | false => exact hsig
    | true => exact hsig.toPermissive hD hf hτc
  have hτv' : ∀ τ ∈ τs, τ.ValidLifetimes (Γ.addLive α) :=
    fun τ hτ => BC.Ty.ValidLifetimes.monoLive hlive (hτv τ hτ)
  have hstar := Value.WellFormed.fnPtr_star hf h
  rw [FnPtrStar.ofValid hτv] at hstar
  refine Value.WellFormed.fnPtr_of_star hf h hsig'
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => ?_) ?_
    (BC.SharedSubtype.addLive hD hw₀.toL (hαlft hv₀) (hαlft hvfn) hw₀.closed hwfn.closed hpin)
  · -- the forget clauses, re-opened away from `α`
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    obtain ⟨βs, hfr, hF⟩ := hF
    obtain ⟨hCv, -, -⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C₀)
      (τs := τs_fn) (τ := τ')
    rw [← heq] at hCv
    obtain ⟨βs₁, hfr₁, hF₁⟩ := forgettable_extend_rechoose hD {α} (hwfs τ_j hτj)
      (fun x hx => Finset.mem_union_right _ (BC.Tys.mem_foldl_lifetimes_iff.mpr
        (Or.inr ⟨τ_j, hτj, hx⟩)))
      (fun x hx => Finset.mem_union_left _ (hCv x hx)) hfr hF
    have hαβ₁ : α ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    refine ⟨βs₁, hfr₁.mono fun x hx => ?_, BC.Forgettable.extend_addSink hD hliveA
      (fun c hc => hc) (fun c hc => Or.inl hc) hαΓ hαβ₁ (hαopen heq hαβ₁)
      (hαlft (hτv τ_j hτj)) (hwfs τ_j hτj).toL (hτc τ_j hτj) hF₁⟩
    simp only [Finset.mem_union, Finset.mem_singleton, BC.LftCtx.mem_lifetimes_iff_live,
      hliveA] at hx ⊢
    rcases hx with (rfl | hx) | hx | hx
    · exact Or.inr rfl
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inl (Or.inr (Or.inr hx))
  · -- the (*) conditions in the larger context
    rw [FnPtrStar.ofValid hτv']
    obtain ⟨-, hγcl⟩ := hstar
    refine ⟨hτv', ?_⟩
    intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
    have hγα : γ ≠ α := fun he => hγ (by rw [he]; exact Finset.mem_insert_self _ _)
    have hγ₀ : γ ∉ Γ := fun h' => hγ (hlive γ h')
    have hτj : τ_j ∈ τs := List.mem_of_getElem? hj
    obtain ⟨βs, τ'_j, hfr, hinst, hw, hmove, hcopy, hforget⟩ :=
      hγcl n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
    obtain ⟨hCv, -, -⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C₀)
      (τs := τs_fn) (τ := τ')
    rw [← heq] at hCv
    obtain ⟨βs₁, τ'_j, hfr₁, hinst₁, -, hw, -, -, hF₁⟩ := gammaClause_rechoose hD
      (Δ := Δ.toBC) (X := τ_fn_0.lifetimes ∪ τ'_j.lifetimes) ({α} ∪ insert γ τ_j.lifetimes)
      (P := f_d.varIsForget j = true)
      (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
      (by rwa [← Finset.union_assoc]) hinst hw hmove hcopy hforget
    have hαβ₁ : α ∉ βs₁ := fun hm => hfr₁.not_mem hm (by simp)
    -- `α` does not occur in the instance: it is dead in the extension of `Γ`
    have hατ : α ∉ τ'_j.lifetimes := by
      intro hm
      rcases BC.lifetimes_replaceDead (hinst₁ ▸ hm)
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
    have hF₂ : f_d.varIsForget j = true → BC.Forgettable D Δ.toBC (((Γ.addLive α).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).freshBelow γ) ∅ false τ'_j :=
      fun hc => BC.Forgettable.freshBelow_keep hD Finset.subset_union_left hcon hlv
        (fun x hx hxn => hdead x (fun he => hαF (he ▸ hx)) hxn) Finset.subset_union_right
        hw.toL hw.closed (hF₁ hc)
    -- the instance in the extension of `Γ + α` only differs in the layout annotations
    have hF₃ : f_d.varIsForget j = true → BC.Forgettable D Δ.toBC (((Γ.addLive α).extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).freshBelow γ) ∅ false
        (BC.Ty.replaceDead ((Γ.addLive α).extend βs₁
          (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ τ_j) := by
      intro hc
      have h := hF₂ hc
      rw [hinst₁] at h
      refine forgettable_mapOpt_agree (k₁ := (Γ.extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)).replaceDead γ) hD (hwfs τ_j hτj)
        (fun x hx => ?_) (Or.inl (by simp only [BC.LftCtx.replaceDead, if_pos (BC.LftDead.emptyDead rfl)])) h
      have hxα : x ≠ α := fun he => hαlft (hτv τ_j hτj) (he ▸ hx)
      have hiff : BC.LftDead (Γ.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some) C₀))
          (some x) ↔ BC.LftDead ((Γ.addLive α).extend βs₁
            (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) (some x) := by
        simp only [BC.LftDead.some_iff, BC.LftLive]
        exact ⟨fun h h' => hdead x hxα h h', fun h h' => h (hlv h')⟩
      simp only [BC.LftCtx.replaceDead, hiff]
    have hfr₂ : BC.Fresh n βs₁ ((Γ.addLive α).lifetimes ∪ {γ} ∪ τ_fn_0.lifetimes ∪
        (BC.Ty.replaceDead ((Γ.addLive α).extend βs₁
          (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) γ τ_j).lifetimes) := by
      refine hfr₁.mono fun x hx => ?_
      have hx' : (x = α ∨ x ∈ Γ.lifetimes) ∨ x = γ ∨ x ∈ τ_fn_0.lifetimes ∨ x = γ ∨
          x ∈ τ_j.lifetimes := by
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_union.mp hx with hx | hx
            · rcases (hliveA x).mp ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx) with h' | h'
              · exact Or.inl (Or.inl h')
              · exact Or.inl (Or.inr ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr h'))
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx))
          · exact Or.inr (Or.inr (Or.inl hx))
        · have h' := BC.Ty.lifetimes_mapOpt_substDead_subset _ γ τ_j hx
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
    exact ⟨βs₁, _, hfr₂, rfl, BC.Ty.wellFormed_mapOptLifetimes hD _ (hwfs τ_j hτj),
      fun hm => by
        have hmv := hmove hm
        rw [hinst] at hmv
        exact isMoveable_replaceDead_transfer hmv,
      fun hc => by
        have hcp := hcopy hc
        rw [hinst] at hcp
        exact copyable_replaceDead_transfer hcp, hF₃⟩

private theorem Value.WellFormed.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hfrozen : ∀ {name : String} {τ : BC.Ty},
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
              BC.SharedSubtype.addLive hD h.2.2.2.2.toL
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2)
                (h.2.2.2.2.closed _) (h.2.1.closed _) h.2.2.2.1,
              h.2.2.2.2⟩
        | resLoan res ℓ a₀ γ p c vis b₀ b f ts =>
            obtain ⟨hγ, hb, hab, hc, hcp, hpf, hseq, hhidden, hvis, hp, hf, hs⟩ := h
            obtain ⟨hla, hlγ, hlb₀, hlb, hlc, hlp, hlf, hls⟩ := hal
            refine ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh hlγ) hγ,
              BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hlb₀)) hb,
              BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hla)) hab,
              (ih c _ _ (by simp at hsize; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hlc hc).change_alpha (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcp, hpf, subtypeSequence.addLive hD hfresh hΑ hf hs hlf hls hseq, ?_,
              (fun hv => (((hvis hv).leDead hb).not_live hlb₀).elim), hp, hf, hs⟩
            intro hvis
            obtain ⟨hd, ht, hfc⟩ := hhidden hvis
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh hlγ) hd,
              HasType.addLive hD hfresh BC.LftSet.empty_ne hc hlc
                hlp (hp.closed _) ht,
              Forgettable.addLive hD hfresh BC.LftSet.empty_ne hlc hc hfc⟩
        | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
            have hwk := Value.WellFormed.weak h hD
            obtain ⟨ha, hβ, hab, hres, hseq, hcompat, hpin, hp, hf, hs⟩ := h
            obtain ⟨hla₀, hla, hlb₀, hlβ, hlp, hlf₀, hlf, hls⟩ := hal
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hla₀)) ha,
              BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh hlβ) hβ,
              BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hla₀)) hab,
              fun hr => BC.LftDead.addLive_of_ne hfresh
                (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hla)) (hres hr),
              (subtypeSequence.addLive hD hfresh (BC.LftSet.filterLe_ne_fresh hfresh)
                hp hs hlp hls hseq).retarget_alpha (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcompat,
              BC.Subtype.addLive hD BC.LftSet.empty_ne hf.toL
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hlf)
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hlf₀)
                (hf.closed _) (hwk.2.2.2.2.1.closed _) hpin,
              hp, hf, hs⟩
        | cyclicResLoan vis ℓ Α_c b₀ b f ts c =>
            obtain ⟨hb, hhidden, hseq, hc, hforget, hf, hs⟩ := h
            obtain ⟨hlb₀, hlb, hlA, hlc, hlf, hls⟩ := hal
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hlb₀)) hb,
              fun hv => BC.LftDead.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hlb))
              (hhidden hv),
              subtypeSequence.addLive hD hfresh hΑ hf hs hlf hls hseq,
              ih c Α_c _ (by simp at hsize; omega)
                (fun γ hγ => BC.LftValid.ne_fresh hfresh (hlA γ hγ)) hlc hc,
              Forgettable.addLive hD hfresh BC.LftSet.empty_ne hlc hc hforget, hf, hs⟩
        | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
            have hwk := Value.WellFormed.weak h hD
            obtain ⟨hβ, hcov, hcompat, hpin, hseq, hf, hp, hs⟩ := h
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh hal.2.1) hβ,
              (CyclicCover.addLive hfresh
                (fun γ hγ => BC.LftValid.ne_fresh hfresh (hal.2.2.1 γ hγ)) hcov).retarget
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcompat,
              BC.Subtype.addLive hD BC.LftSet.empty_ne hf.toL
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.1)
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (hf.closed _) (hwk.2.2.2.1.closed _) hpin,
              (subtypeSequence.addLive hD hfresh (BC.LftSet.filterLe_ne_fresh hfresh)
                hp hs hal.2.2.2.2.2.1 hal.2.2.2.2.2.2 hseq).retarget_alpha
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hf, hp, hs⟩
        | activatedResLoan γ p c β f inner =>
            have hmlLive : BC.Ty.ValidLifetimes Γ (.mutLoan β f) :=
              avl_mutLoan hal.2.1 hal.2.2.2.2.2
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftValid.ne_fresh hfresh hal.1) h.1,
              h.2.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.2.1,
              HasType.addLive hD hfresh hΑ h.2.2.1 hal.2.2.1
                hmlLive (let hcl := BC.Ty.WellFormed.closed _ h.2.1
                  ⟨hcl.2.2.2.1, hcl.2.2.2.2⟩) h.2.2.2⟩
        | activatedResBorrow γ p β f inner =>
            have hmbLive : BC.Ty.ValidLifetimes Γ (.mutBorrow β f p) :=
              avl_mutBorrow hal.2.1 hal.2.2.2.2 hal.2.2.2.1
            exact ⟨h.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.1,
              HasType.addLive hD hfresh hΑ h.2.1 hal.2.2.1
                hmbLive (let hcl := BC.Ty.WellFormed.closed _ h.1
                  ⟨hcl.2.2.1, hcl.2.2.2, hcl.2.1⟩) h.2.2⟩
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
                  (hwfτ.2.1 hconstraint), hwfτ.2.2⟩
            exact BC.Subtype.addLive hD hΑ
              (Value.WellFormed.toBC hwfInner)
              (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh
                (toBC_allLive (hwfInner.weak hD) hal rfl))
              (BC.Ty.AllFrozen.not_mem_lifetimes hfresh
                (hfrozen hlookup))
              (hwfInner.weak hD).toBC_closed (hwfτ.1.closed _)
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
                      α ∉ (BC.Ty.adt T (lfts.map BC.LftVar.ofOpt) τs).lifetimes :=
                    BC.Ty.not_mem_adt_lifetimes_of_get
                      (fun β hβ heq => by
                        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hβ
                        have ha' : a = some α := by
                          simpa only [BC.LftVar.ofOpt_eq_some_free] using heq
                        exact BC.LftValid.ne_fresh hfresh (hal.1 a ha) ha')
                      (fun i hi => BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh
                        (hal.2.1 τs[i] (List.getElem_mem hi)))
                  have hfieldsEq : T_d.fieldTypes n? lfts τs = τf := by
                    simpa only [Option.getD_some] using hτf
                  exact BC.Subtype.addLive hD hΑ
                    (Value.WellFormed.toBC (Values.WellFormed.get hvs k hk))
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh
                      (toBC_allLive ((Values.WellFormed.get hvs k hk).weak hD)
                        (hfieldsLive k hk) rfl))
                    (BC.Ty.not_mem_fieldTypes_lifetimes hfieldsEq hadtLive k hk')
                    ((Values.WellFormed.get hvs k hk).weak hD).toBC_closed
                    (by
                      subst hfieldsEq
                      exact BorrowCheck.BC.TypeDecl.fieldTypes_closed hD hd
                        (fun τ hτ => (hwfA τ hτ).closed _) _ (List.getElem_mem hk'))
                    hsubk
            · refine ih vs[i] Α _ ?_ hΑ
                (hfieldsLive i hi)
                (Values.WellFormed.get hvs i hi)
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
        | variants T n? τs vs V =>
            simp only [Value.WellFormed] at h ⊢
            obtain ⟨hnone, hT, hvs⟩ := h
            refine ⟨hnone, hT, Values.WellFormed.of_get (fun i hi => ?_)⟩
            refine ih vs[i] Α _ ?_ hΑ
              (hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
              (Values.WellFormed.get hvs i hi)
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.variants.sizeOf_spec] at hsize
            omega
        | mutLoan vis ℓ α₀ β τ_f τs =>
            /- The new well-formedness conjunct is the implication
               `vis = false → dead(β)`; re-abstract it and transport its
               conclusion, exactly as for a dead borrow's lifetime. -/
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hal.1)) h.1,
              fun hvis => BC.LftDead.addLive_of_ne hfresh
                (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hal.2.1)) (h.2.1 hvis),
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.1 h.2.2.2.2 hal.2.2.1
                hal.2.2.2 h.2.2.1,
              h.2.2.2.1, h.2.2.2.2⟩
        | mutBorrow ℓ α₀ β τ_p_0 τ_p v =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftValid.ne_fresh hfresh hal.2.1) h.1,
              h.2.1,
              BC.Subtype.addLive hD BC.LftSet.empty_ne h.2.2.2.2.toL
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                (h.2.2.2.2.closed _) ((Value.WellFormed.weak h hD).2.2.2.2.closed _) h.2.2.1,
              (ih v _ _ (by simp_all; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hal.2.2.2.2 h.2.2.2.1).change_alpha
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              h.2.2.2.2⟩
        | deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c ov =>
            have hb := avl_deadMutBorrow_base hal
            cases ov with
            | none =>
                exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                  (BC.LftValid.ne_fresh hfresh hb.1) h.2.1,
                  h.2.2.1, h.2.2.2.1,
                  BC.Subtype.addLive hD BC.LftSet.empty_ne h.2.2.1.toL
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.2.1)
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.1)
                    (h.2.2.1.closed _) ((Value.WellFormed.weak h hD).2.2.2.2.1.closed _) h.2.2.2.2.1,
                  BC.SharedSubtype.addLive hD h.2.2.2.2.2.2.1.toL
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.2.2.1)
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.2.2.2)
                    (h.2.2.2.2.2.2.1.closed _) (h.2.2.2.1.closed _) h.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.1, trivial⟩
            | some w =>
                exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                  (BC.LftValid.ne_fresh hfresh hb.1) h.2.1,
                  h.2.2.1, h.2.2.2.1,
                  BC.Subtype.addLive hD BC.LftSet.empty_ne h.2.2.1.toL
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.2.1)
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.1)
                    (h.2.2.1.closed _) ((Value.WellFormed.weak h hD).2.2.2.2.1.closed _) h.2.2.2.2.1,
                  BC.SharedSubtype.addLive hD h.2.2.2.2.2.2.1.toL
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.2.2.1)
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb.2.2.2.2)
                    (h.2.2.2.2.2.2.1.closed _) (h.2.2.2.1.closed _) h.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.1,
                  Forgettable.addLive hD hfresh hΑ hal.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.1,
                  h.2.2.2.2.2.2.2.2.1,
                  ih w Α _ (by simp_all; omega) hΑ hal.2.2.2.2.2 h.2.2.2.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c β τ_f τs =>
            exact ⟨fun hvis => BC.LftDead.addLive_of_ne hfresh
                (BC.LftValid.ne_fresh hfresh hal.1) (h.1 hvis),
              CyclicCover.addLive hfresh
                (fun γ hγ => BC.LftValid.ne_fresh hfresh (hal.2.1 γ hγ)) h.2.1,
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.1 h.2.2.2.2 hal.2.2.1
                hal.2.2.2 h.2.2.1,
              h.2.2.2.1, h.2.2.2.2⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                (BC.LftValid.ne_fresh hfresh hal.1) h.2.1,
              HasType.addLive hD hfresh BC.LftSet.empty_ne h.2.2.2.1 hal.2.2.2.2.2.2
                hal.2.2.2.2.2.1 (h.2.2.2.2.2.1.closed _)
                h.2.2.1,
              ih v Α_c _ (by simp_all; omega)
                (fun γ hγ => BC.LftValid.ne_fresh hfresh (hal.2.1 γ hγ)) hal.2.2.2.2.2.2
                h.2.2.2.1,
              h.2.2.2.2.1, h.2.2.2.2.2.1,
              BC.Subtype.addLive hD BC.LftSet.empty_ne h.2.2.2.2.1.toL
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                (h.2.2.2.2.1.closed _) ((Value.WellFormed.weak h hD).2.2.2.2.2.2.1.closed _)
                    h.2.2.2.2.2.2.1,
              BC.SharedSubtype.addLive hD h.2.2.2.2.2.2.2.2.toL
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.1)
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
                (h.2.2.2.2.2.2.2.2.closed _) (h.2.2.2.2.2.1.closed _) h.2.2.2.2.2.2.2.1,
              h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ β v τ_f τs =>
            have hty := h.2.2.1
            have hτ_v := toBC_allLive (h.1.weak hD) hal.2.2.1 rfl
            have hsub' := BC.Subtype.addLive hD hΑ
              (Value.WellFormed.toBC h.1)
              (BC.Ty.ValidLifetimes.not_mem_lifetimes
                hfresh hτ_v)
              (BC.Ty.ValidLifetimes.not_mem_lifetimes
                hfresh hal.2.2.2.1) (h.1.weak hD).toBC_closed (h.2.2.2.2.2.1.closed _)
                hty
            rw [← BC.LftCtx.addLive_kill (β := some α₀) hfresh
              (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hal.1))] at hsub'
            exact ⟨ih v Α _ (by simp_all; omega) hΑ hal.2.2.1 h.1,
              BC.LftLe.addLive_of_ne hfresh
                (BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr hal.1)) h.2.1,
              hsub',
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.2.2.1 h.2.2.2.2.2.2 hal.2.2.2.1
                hal.2.2.2.2 h.2.2.2.1,
              Forgettable.addLive hD hfresh BC.LftSet.empty_ne hal.2.2.1 h.1
                h.2.2.2.2.1,
              h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | fakeMutLoan β v =>
            exact ih v Α _ (by simp_all; omega) hΑ hal.2 h
        | shrLoan vis ℓ β v =>
            /- A shared loan is where the index grows, and it grows by the
               loan's own lifetime, which is live in `Γ` and so distinct from
               the fresh `α`. -/
            have hne := BC.LftValid.ne_fresh hfresh hal.1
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
              (BC.LftValid.ne_fresh hfresh hal.2.2.1) h.1,
              BC.SharedSubtype.addLive hD h.2.2.1.toL
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh
                  hal.2.2.2) (h.2.2.1.closed _) (h.2.2.2.closed _) h.2.1,
              h.2.2.1, h.2.2.2⟩
        | deadShrBorrow β τ₀ τ ov =>
            cases ov with
            | none =>
                exact ⟨BC.LftDead.addLive_of_ne hfresh
                  (BC.LftValid.ne_fresh hfresh hal.1) h.1, h.2.1,
                  BC.SharedSubtype.addLive hD h.2.2.2.1.toL
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2)
                    (h.2.2.2.1.closed _) (h.2.1.closed _) h.2.2.1,
                  h.2.2.2⟩
            | some w =>
                exact ⟨BC.LftDead.addLive_of_ne hfresh
                  (BC.LftValid.ne_fresh hfresh hal.1) h.1, h.2.1,
                  BC.SharedSubtype.addLive hD h.2.2.2.1.toL
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                    (h.2.2.2.1.closed _) (h.2.1.closed _) h.2.2.1,
                  h.2.2.2.1,
                  Forgettable.addLive hD hfresh hΑ hal.2.2.2 h.2.2.2.2.2.2 h.2.2.2.2.1,
                  h.2.2.2.2.2.1,
                  ih w Α _ (by simp_all; omega) hΑ hal.2.2.2 h.2.2.2.2.2.2⟩
        | box v =>
            exact ih v Α _ (by simp_all; omega) hΑ hal h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ⟨Forgettable.addLive hD hfresh hΑ hal h.2.2.1 h.1,
                  h.2.1, ih v Α _ (by simp_all; omega) hΑ hal h.2.2.1,
                  h.2.2.2⟩
        | fnPtr f τs τ_fn τ_fn_0 => exact Value.WellFormed.fnPtr_addLive hD hfresh hal h
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hΑ hal h

/-- **Dropping a mutable loan on the source of a shared subtyping.**

`SharedSubtype-MutableLoan-Right` makes the payload a shared subtype of the loan.
The accepted core transRule composes that derivation with the supplied view. -/
private theorem BC.SharedSubtype.mutLoan_source_inv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Option Lifetime} {τ τ' : BC.Ty}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan ↑α τ) τ') :
    BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  exact BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h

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
    exact (.emptyDead rfl)
  · by_cases hkeep : BC.LftLive Ξ β
    · rw [show Ξ.endLft (some β) = some β from
        if_neg (fun hd => BC.LftDead.some_iff.mp hd hkeep)]
      exact BC.LftDead.addLive_of_ne hfresh.sourceFresh
        (fun heq => hfresh.targetFresh.1 (Option.some.inj heq ▸ hkeep)) h
    · rw [show Ξ.endLft (some β) = none from
        if_pos (BC.LftDead.some_iff.mpr hkeep)]
      exact (.emptyDead rfl)

private theorem BC.LftLe.addLive_killOpt {Γ Ξ : BC.LftCtx} {α : Lifetime}
    {β γ : Option Lifetime} (hfresh : FreshSupport Γ Ξ α) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) (Ξ.endLft β) (Ξ.endLft γ) := by
  induction h with
  | refl heq => exact .reflOld (congrArg (Ξ.endLft) heq)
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
    {α : Lifetime} {a b a' b' : BC.Ty}
    (hD : D.WellFormed) (hfresh : FreshSupport Γ Ξ α)
    (h : BC.SharedSubtype D Δ.toBC Γ a b)
    (hwa : a.WellFormed D Δ.toBC) (hwb : b.WellFormed D Δ.toBC)
    (hwa' : a'.WellFormed D Δ.toBC) (hwb' : b'.WellFormed D Δ.toBC)
    (hra : BC.KillRel Ξ a a') (hrb : BC.KillRel Ξ b b') :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α) a' b' :=
  FrozenForget.sharedSubtypeRec_morphism hD h _ (BC.addLive_morphism hfresh)
    hwa.toL hwb.toL hwa'.toL hwb'.toL hra hrb hwa.closed hwb.closed hwa'.closed hwb'.closed

private theorem FreshSupport.twoContexts {Γ Γ' : BC.LftCtx} {α : Lifetime}
    (hΓ : Γ.fresh α) (hΓ' : Γ'.fresh α) :
    FreshSupport Γ (BC.LftCtx.without (Γ.live ∪ Γ'.live) α) α ∧
      ∀ {x}, BC.LftLive Γ' x → BC.LftLive (BC.LftCtx.without (Γ.live ∪ Γ'.live) α) x :=
  ⟨⟨hΓ, BC.LftCtx.fresh_without _ α, fun _ hx =>
      BC.LftCtx.live_without.mpr ⟨Finset.mem_union_left _ hx, fun heq => hΓ.1 (heq ▸ hx)⟩⟩,
    fun {_} hx => BC.LftCtx.live_without.mpr
      ⟨Finset.mem_union_right _ hx, fun heq => hΓ'.1 (heq ▸ hx)⟩⟩

/-- The `killOutside` image of a well-formed type is well formed. -/
private theorem BC.Ty.wellFormed_killOutside' {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {τ : BC.Ty} (hwf : τ.WellFormed D Δ) :
    (τ.killOutside Ξ).WellFormed D Δ := by
  rw [BC.Ty.killOutside_eq_mapOptLifetimesNoLayout]
  exact BC.Ty.wellFormed_mapOptLifetimesNoLayout hD _ hwf

/-- A valid type and its `killOutside` image (the type itself) are shared
    subtypes of each other. -/
private theorem BC.SharedSubtype.killOutside_both {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {τ : BC.Ty} (hv : BC.Ty.ValidLifetimes Ξ τ) :
    BC.SharedSubtype D Δ.toBC Γ₀ τ (τ.killOutside Ξ) ∧
      BC.SharedSubtype D Δ.toBC Γ₀ (τ.killOutside Ξ) τ := by
  rw [BC.Ty.killOutside_eq_of_valid hv]
  exact ⟨.refl, .refl⟩

private theorem SharedSubtypeVT.addLiveAux {Δ : TyVarCtx}
    {Γ Γ' Γwf : BC.LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {α : Lifetime} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hfreshΓ : Γ.fresh α) (hfreshΓ' : Γ'.fresh α)
    (hw : v.WellFormed D Δ Γwf Αwf allowDead)
    (hv : Value.AllValidLifetimes Γ' v)
    (hτ : BC.Ty.ValidLifetimes Γ' τ) (hτc : τ.Closed)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ := by
  induction hmeasure : (sizeOf v, sizeOf τ)
      using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
      generalizing Γ Γ' Γwf Αwf allowDead v τ
  rename_i rank ih
  have recurse : ∀ {Γ₀ Γ₁ Γw : BC.LftCtx} {Αw : BC.LftSet} {ad : Bool}
      {w : Value} {σ : BC.Ty},
      Γ₀.fresh α → Γ₁.fresh α → w.WellFormed D Δ Γw Αw ad →
      w.AllValidLifetimes Γ₁ → BC.Ty.ValidLifetimes Γ₁ σ → σ.Closed →
      SharedSubtypeVT D Δ Γ₀ w σ →
      Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
        (sizeOf w, sizeOf σ) (sizeOf v, sizeOf τ) →
      SharedSubtypeVT D Δ (Γ₀.addLive α) w σ := by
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
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hd) hp hf ?_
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
      let Ξ := BC.LftCtx.without (Γ.live ∪ Γ'.live) α
      obtain ⟨hctx, hlive⟩ := FreshSupport.twoContexts hfreshΓ hfreshΓ'
      have hview : BC.Ty.WellFormed D Δ.toBC τ_view ∧ BC.Compat D τ_f τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hwf, .refl⟩
        · exact hws τ_view hm
      have hviewLive : BC.Ty.ValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hlf
        · exact hls τ_view hm
      have hviewLiveΞ : BC.Ty.ValidLifetimes Ξ τ_view :=
        hviewLive.mono (fun _ hl => hlive hl)
      have hτLiveΞ : BC.Ty.ValidLifetimes Ξ τ := hτ.mono (fun _ hl => hlive hl)
      have hcCompat : BC.Compat D v_c.toBC τ'_c := hc.toCompat hD hwc
      have hwp' : BC.Ty.WellFormed D Δ.toBC τ'_p := hp.wf_fwd hD hwp
      have hwc' : BC.Ty.WellFormed D Δ.toBC τ'_c := hc.wellFormedWF hD hwc
      have hsynL : BC.Ty.WellFormedL D Δ.toBC (.resLoan a' τ'_p τ'_c b' τ_view) :=
        BC.Ty.WellFormedL.resLoan_iff.mpr ⟨hp.symm.trans (hcp.symm.trans hcCompat),
          hp.symm.trans (hpf.trans hview.2), hwp'.toL, hwc'.toL, hview.1.toL⟩
      have hτwf : BC.Ty.WellFormed D Δ.toBC τ :=
        hs.wf_fwd hD (hsynL.toWF ((hs.closed_iff hD).mpr hτc))
      have hsyn := hs.wf_bwd hD hτwf
      have hs₁ := BC.SharedSubtype.addLive_killRel hD hctx hs hsyn hτwf
        (BC.Ty.wellFormed_killOutside' (Ξ := Ξ) hD hsyn)
        (BC.Ty.wellFormed_killOutside' (Ξ := Ξ) hD hτwf)
        (BC.KillRel.killOutside Ξ _) (BC.KillRel.killOutside Ξ τ)
      replace hs₁ : BC.SharedSubtype D Δ.toBC (Γ.addLive α)
          (.resLoan (Ξ.endLft a') (τ'_p.killOutside Ξ) (τ'_c.killOutside Ξ) (Ξ.endLft b')
            (τ_view.killOutside Ξ)) (τ.killOutside Ξ) := by
        simpa only [BC.Ty.killOutside, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftCtx.killOptV_ofOpt] using hs₁
      have hview₂ := BC.SharedSubtype.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) hviewLiveΞ
      have hτ₂ := BC.SharedSubtype.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) hτLiveΞ
      have hs' := BC.SubtypeM.trans (BC.SubtypeM.trans
        (BC.SubtypeM.sharedResLoan rfl rfl rfl (.refl) (.refl) (.refl)
          (.refl) hview₂.1) hs₁) hτ₂.2
      have hlcΞ : v_c.AllValidLifetimes Ξ :=
        Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hlc
      have hkc' := BC.Ty.wellFormed_killOutside' (Ξ := Ξ) hD hwc'
      have hcEnd := FrozenForget.killRel_endLifetimesRec hD hwc'.toL hkc'.toL
        (BC.KillRel.killOutside Ξ τ'_c) hwc'.closed hkc'.closed
      have hcNormalized := SharedSubtypeVT.endLifetimesCtxRec hD
        (SharedEndCtx.of_liveSubset hctx.live) hc hwc.bcWellFormed (hwc.weak hD) hwc'
        (Value.EndLifetimes.refl_of_valid hD (hwc.weak hD) hlcΞ) hcEnd hlcΞ
      have hc' := recurse hfreshΓ hctx.targetFresh hwc hlcΞ hcEnd.allValid_right hkc'.closed
        hcNormalized (by apply Prod.Lex.left; simp; omega)
      have ha₀ : Ξ.endLft (some a₀) = some a₀ := BC.LftCtx.endLft_eq_self (BC.LftValid_some.mpr (hlive hla))
      have hb₀ : Ξ.endLft (some b₀) = some b₀ := BC.LftCtx.endLft_eq_self (BC.LftValid_some.mpr (hlive hlb₀))
      refine .resLoan (α' := Ξ.endLft a') (β' := Ξ.endLft b') rfl ?_ ?_ ?_ hc' hm hs'
      · have he := BC.LftLe.addLive_killOpt hctx ha
        rwa [ha₀] at he
      · have he := BC.LftLe.addLive_killOpt hctx hb
        rwa [hb₀] at he
      · exact hp.trans ((BC.KillRel.killOutside Ξ τ'_p).toCompat hwp'.toL
          (BC.Ty.wellFormed_killOutside' hD hwp').toL hwp'.closed
          (BC.Ty.wellFormed_killOutside' hD hwp').closed)
  | @resBorrow _ _ _ τ_p τ_f_0 τ_f τ'_f τ_view τs res ℓ a₀ a b₀ a' b b'
      he ha hb hm hf hs =>
      subst he
      let Ξ := BC.LftCtx.without (Γ.live ∪ Γ'.live) α
      obtain ⟨hctx, hlive⟩ := FreshSupport.twoContexts hfreshΓ hfreshΓ'
      have hview : BC.Ty.WellFormed D Δ.toBC τ_view ∧ BC.Compat D τ_p τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hwv.2.1, .refl⟩
        · exact hwv.2.2.2.2.2 τ_view hm
      have hviewLive : BC.Ty.ValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hv.2.2.2.2.1
        · exact hv.2.2.2.2.2.2.2 τ_view hm
      have hviewLiveΞ : BC.Ty.ValidLifetimes Ξ τ_view :=
        hviewLive.mono (fun _ hl => hlive hl)
      have hτLiveΞ : BC.Ty.ValidLifetimes Ξ τ := hτ.mono (fun _ hl => hlive hl)
      have hwf₀ : BC.Ty.WellFormed D Δ.toBC τ_f_0 := hwv.2.2.2.2.1
      have hwf' : BC.Ty.WellFormed D Δ.toBC τ'_f := hf.wf_bwd hD hwf₀
      have hff' : BC.Compat D τ_f τ'_f :=
        BC.Compat.ofShapeRec hwv.2.2.1.toL hwf'.toL hwv.2.2.1.closed hwf'.closed
          (hwv.2.2.2.1.toShape.trans hf.toShape.symm)
      have hsynL : BC.Ty.WellFormedL D Δ.toBC (.resBorrow a' τ_view b' τ'_f) :=
        BC.Ty.WellFormedL.resBorrow_iff.mpr
          ⟨hview.2.symm.trans (hwv.1.trans hff'), hview.1.toL, hwf'.toL⟩
      have hτwf : BC.Ty.WellFormed D Δ.toBC τ :=
        hs.wf_fwd hD (hsynL.toWF ((hs.closed_iff hD).mpr hτc))
      have hsyn := hs.wf_bwd hD hτwf
      have hs₁ := BC.SharedSubtype.addLive_killRel hD hctx hs hsyn hτwf
        (BC.Ty.wellFormed_killOutside' (Ξ := Ξ) hD hsyn)
        (BC.Ty.wellFormed_killOutside' (Ξ := Ξ) hD hτwf)
        (BC.KillRel.killOutside Ξ _) (BC.KillRel.killOutside Ξ τ)
      replace hs₁ : BC.SharedSubtype D Δ.toBC (Γ.addLive α)
          (.resBorrow (Ξ.endLft a') (τ_view.killOutside Ξ) (Ξ.endLft b')
            (τ'_f.killOutside Ξ)) (τ.killOutside Ξ) := by
        simpa only [BC.Ty.killOutside, BC.LftVar.monadLift_eq_ofOpt,
          BC.LftCtx.killOptV_ofOpt] using hs₁
      have hview₂ := BC.SharedSubtype.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) hviewLiveΞ
      have hτ₂ := BC.SharedSubtype.killOutside_both (D := D) (Δ := Δ) (Γ₀ := Γ.addLive α) hτLiveΞ
      have hs' := BC.SubtypeM.trans (BC.SubtypeM.trans
        (BC.SubtypeM.resBorrow rfl rfl (.refl) (.refl) hview₂.1.of_empty_alpha (.refl))
        hs₁) hτ₂.2
      have ha₀ : Ξ.endLft (some a₀) = some a₀ := BC.LftCtx.endLft_eq_self (BC.LftValid_some.mpr (hlive hv.1))
      have hb₀ : Ξ.endLft (some b₀) = some b₀ := BC.LftCtx.endLft_eq_self (BC.LftValid_some.mpr (hlive hv.2.2.1))
      refine .resBorrow (α' := Ξ.endLft a') (β' := Ξ.endLft b') rfl ?_ ?_ hm ?_ hs'
      · have he := BC.LftLe.addLive_killOpt hctx ha
        rwa [ha₀] at he
      · have he := BC.LftLe.addLive_killOpt hctx hb
        rwa [hb₀] at he
      · have hkf' := BC.Ty.wellFormed_killOutside' (Ξ := Ξ) hD hwf'
        have hkf₀ := BC.Ty.wellFormed_killOutside' (Ξ := Ξ) hD hwf₀
        have hf₁ := BC.SharedSubtype.addLive_killRel hD hctx hf hwf' hwf₀ hkf' hkf₀
          (BC.KillRel.killOutside Ξ τ'_f) (BC.KillRel.killOutside Ξ τ_f_0)
        exact BC.SubtypeM.trans hf₁ (BC.SharedSubtype.killOutside_both
          (hv.2.2.2.2.2.1.mono (fun _ hl => hlive hl))).2
  | @cyclicResLoan _ _ v_c _ τ_f τ_view τs vis ℓ Α_c β₀ β₁ β he hle hmem hshared =>
      subst he
      have hview : BC.Ty.ValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.2.2.1
        · exact hv.2.2.2.2.2 τ_view hmem
      have hwView : BC.Ty.WellFormed D Δ.toBC τ_view := (List.forall_mem_cons.mpr
        ⟨hwv.2.1, fun _ hmem => (hwv.2.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some β₀ : Option Lifetime) ≠ some α :=
        BC.LftValid.ne_fresh (β := some β₀) hfreshΓ' (BC.LftValid_some.mpr hv.1)
      by_cases hγ : β = some α
      · subst hγ
        obtain ⟨δ, -, hdead, hle'⟩ := BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe hle
        have hinner' := BC.SharedSubtype.addLive hD hwView.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hwView.closed hτc
              (BC.SharedSubtype.mutLoan_source_inv hshared)
        exact .cyclicResLoan rfl hle' hmem (.mutLoanDeadLeftOld rfl rfl (by decide) hdead hinner')
      · have hsource : α ∉ (BC.Ty.mutLoan β τ_view).lifetimes := by
          rcases β with _ | b
          · simpa [BC.Ty.lifetimes] using
              BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview
          · have hb : b ≠ α := fun h => hγ (h ▸ rfl)
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Ne.symm hb,
              BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .cyclicResLoan rfl (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hD (BC.Ty.WellFormedL.mutLoan_iff.mpr hwView.toL) hsource
            (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
            ⟨by cases β <;> trivial, hwView.closed⟩ hτc
            hshared)
  | cyclicResBorrow he ht hb hm hf hc =>
      subst he; subst ht
      have hτ_u := hτ
      avl_simp at hτ_u
      have hview := (List.forall_mem_cons.mpr
        ⟨hwv.2.2.2.2.1, fun _ hm => (hwv.2.2.2.2.2 _ hm).1⟩) _ hm
      have hviewLive := (List.forall_mem_cons (p := fun τ => BC.Ty.ValidLifetimes Γ' τ)).mpr
        ⟨hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩ _ hm
      have hwf₀ := (hw.2.2.2.1.wellFormedL_iff hD).mp hwv.2.1.toL
      have hf' := BC.SharedSubtype.addLive hD ((hf.wellFormedL_iff hD).mpr hwf₀)
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.1)
        hτc.2.1 (hwv.2.2.2.1.closed _) hf
      exact .cyclicResBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hb)
        hm hf' (BC.SharedSubtype.addLive hD hview.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hviewLive)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2)
          (hview.closed _) hτc.2.2 hc)
  | activatedResLoan he ht hd hp hc hinner =>
      subst he; subst ht
      have hτ_u := hτ
      avl_simp at hτ_u
      have hwR := hw.2.1
      have hwCL := (BC.Ty.WellFormedL.resLoan_iff.mp hwR.toL).2.2.2.1
      exact .activatedResLoan rfl rfl
        (BC.LftDead.addLive_of_ne hfreshΓ (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hd) hp
        (BC.SharedSubtype.addLive hD hwCL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2.2.1)
          hwR.closed.2.2.1 hτc.2.2.1 hc)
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
        (BC.SharedSubtype.addLive hD (by simp)
          (by simp [BC.Ty.lifetimes]) (by simp [BC.Ty.lifetimes])
          (by simp [BC.Ty.Closed, BC.Ty.ClosedIn])
          (by simp [BC.Ty.Closed, BC.Ty.ClosedIn]) hs)
  | fnPtr heq hτ' hs =>
      subst heq
      obtain ⟨-, -, f_d, -, -, -, -, hw₀⟩ := hwv
      exact .fnPtr rfl hτ' (BC.SharedSubtype.addLive hD hw.fnPtr_pin.2.1
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2)
        (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) (hw₀.closed _) hτc hs)
  | symbolicElim heq hty hs =>
      refine .symbolicElim heq hty
        (recurse (Γw := Γwf) (Αw := Αwf) (ad := allowDead) hfreshΓ hfreshΓ'
          (by simp [Value.WellFormed]) (by simp [Value.AllValidLifetimes]) (.lit rfl)
          (by simp [BC.Ty.Closed, BC.Ty.ClosedIn]) hs ?_)
      subst heq
      apply Prod.Lex.left
      simp only [Value.lit.sizeOf_spec]
      subst hty; simp; omega
  | symbolicSubtype heq hty hs =>
      refine .symbolicSubtype heq hty
        (recurse (Γw := Γwf) (Αw := Αwf) (ad := allowDead) hfreshΓ hfreshΓ'
          (by simp [Value.WellFormed]) (by simp [Value.AllValidLifetimes]) (.lit rfl)
          (by simp [BC.Ty.Closed, BC.Ty.ClosedIn]) hs ?_)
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
        (BC.SharedSubtype.addLive hD hw.2.2.2.2.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2)
          (hw.2.2.2.2.closed _) hτc.2 hi)
  | ifThenElseFalse heq hty hi hs =>
      subst heq; subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .ifThenElseFalse rfl rfl
        (BC.SharedSubtype.addLive hD hw.2.2.2.2.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.1)
          (hw.2.2.2.2.closed _) hτc.1 hi)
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
        (BC.Tys.ValidLifetimes.get hτ_u i (by omega))
        (BC.Tys.LC_iff.mp hτc _ (List.getElem_mem (by omega))) (hcomponents i hi)
        (by apply Prod.Lex.left; simp; omega)
  | mutBorrow heq hty hle hc hinner =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      have hwp₀ := (hw.2.2.1.wellFormedL_iff hD).mp hw.2.2.2.2.toL
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hle)
        (BC.SharedSubtype.addLive hD ((hc.wellFormedL_iff hD).mpr hwp₀)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.1)
          hτc.2.1 (hwv.2.2.2.2.closed _) hc)
        (recurse hfreshΓ hfreshΓ' hw.2.2.2.1 hv.2.2.2.2 hτ_u.2.2 hτc.2.2 hinner
          (by apply Prod.Lex.left; simp; omega))
  | adt heq hty hd hα hlenτ hcompat hm hfield hlen hfields =>
      subst heq
      subst hty
      subst hfield
      obtain ⟨hlen, hfields⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlen hfields
      have hτ_u := BC.Ty.ValidLifetimes_adt.mp hτ
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         so it needs no transport to the extended context. Each declared
         field type is live because the target's own arguments are. -/
      refine .adtOld rfl rfl hd hα hlenτ hcompat hm rfl hlen (fun k hk hk' => ?_)
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.1 k hk)
        (hv.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.TypeDecl.fieldTypes_allLive
          (fun a ha => BC.LftValidV_ofOpt.mp (hτ_u.1 _ (List.mem_map_of_mem ha))) hτ_u.2 _
          (List.getElem_mem hk'))
        (BC.TypeDecl.fieldTypes_closed hD hd (BC.Tys.LC_iff.mp hτc.2) _
          (List.getElem_mem hk')) (hfields k hk hk')
        (by apply Prod.Lex.left; simp; omega)
  | variants heq hty hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm =>
      subst heq
      subst hty
      subst hσ
      have hlkmem := BC.Variants.lookup_mem hlk
      refine .variants rfl rfl hd hlenτ hcompat hV' hlk hlen (fun k hk => ?_) rfl hlenm hcm
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.2 k hk)
        (hv.read (.fieldVariants rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.Ty.ValidLifetimes_variants.mp hτ _ hlkmem _ (List.getElem_mem (by omega)))
        (by
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hτc
          exact BC.Variants.LC_iff.mp hτc.2 _ hlkmem _ (List.getElem_mem (by omega)))
        (hfields k hk)
        (by apply Prod.Lex.left; simp; omega)
  | consVariants heq hty hd hlenτ hcompat hV' hlk hlen hfields hσ hlenm hcm =>
      subst heq
      subst hty
      subst hσ
      have hlkmem := BC.Variants.lookup_mem hlk
      refine .consVariants rfl rfl hd hlenτ hcompat hV' hlk hlen (fun k hk => ?_) rfl hlenm hcm
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.1 k hk)
        (hv.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.Ty.ValidLifetimes_variants.mp hτ _ hlkmem _ (List.getElem_mem (by omega)))
        (by
          simp only [BC.Ty.Closed, BC.Ty.ClosedIn] at hτc
          exact BC.Variants.LC_iff.mp hτc.2 _ hlkmem _ (List.getElem_mem (by omega)))
        (hfields k hk)
        (by apply Prod.Lex.left; simp; omega)
  | variantsAdt heq hty hd hα hlenτ hcompat hm hfield hlen hfields =>
      subst heq
      subst hty
      subst hfield
      obtain ⟨hlen, hfields⟩ := SharedSubtypeVT.adt_fieldsOld rfl hlen hfields
      have hτ_u := BC.Ty.ValidLifetimes_adt.mp hτ
      refine SharedSubtypeVT.variantsAdtOld rfl rfl hd hα hlenτ hcompat hm rfl hlen
        (fun k hk hk' => ?_)
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.2 k hk)
        (hv.read (.fieldVariants rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.TypeDecl.fieldTypes_allLive
          (fun a ha => BC.LftValidV_ofOpt.mp (hτ_u.1 _ (List.mem_map_of_mem ha))) hτ_u.2 _
          (List.getElem_mem hk'))
        (BC.TypeDecl.fieldTypes_closed hD hd (BC.Tys.LC_iff.mp hτc.2) _
          (List.getElem_mem hk')) (hfields k hk hk')
        (by apply Prod.Lex.left; simp; omega)
  | variantsCons heq hty hlenτ hcompat hlen hfields =>
      subst heq
      subst hty
      have hτ_u := BC.Ty.ValidLifetimes_cons.mp hτ
      refine .variantsCons rfl rfl hlenτ hcompat hlen ?_
      intro k hk
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.2 k hk)
        (hv.read (.fieldVariants rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.Tys.ValidLifetimes.get hτ_u k (by omega))
        (BC.Tys.LC_iff.mp hτc.2 _ (List.getElem_mem (by omega))) (hfields k hk)
        (by apply Prod.Lex.left; simp; omega)
  | cons heq hty hlenτ hcompat hlen hfields =>
      subst heq
      subst hty
      have hτ_u := BC.Ty.ValidLifetimes_cons.mp hτ
      /- likewise for `SharedSubtype-Cons`: its header premise is the same
         context-free `BC.Compat`. -/
      refine .cons rfl rfl hlenτ hcompat hlen ?_
      intro k hk
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.1 k hk)
        (hv.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.Tys.ValidLifetimes.get hτ_u k (by omega))
        (BC.Tys.LC_iff.mp hτc.2 _ (List.getElem_mem (by omega))) (hfields k hk)
        (by apply Prod.Lex.left; simp; omega)
  | deadMutBorrow heq hty hle hp hc =>
      subst heq
      subst hty
      have hv := avl_deadMutBorrow_base hv
      have hwv := hwv.deadMutBorrow_base
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .deadMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hle)
        (BC.SharedSubtype.addLive hD ((hp.wellFormedL_iff hD).mpr hwv.2.2.2.2.1.toL)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          hτc.2.1 (hwv.2.2.2.2.1.closed _) hp)
        (BC.SharedSubtype.addLive hD hwv.2.2.2.2.2.2.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2)
          (hwv.2.2.2.2.2.2.closed _) hτc.2.2 hc)
  | cyclicMutBorrow heq hty hle hp hc =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .cyclicMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hle)
        (BC.SharedSubtype.addLive hD
          ((hp.wellFormedL_iff hD).mpr hwv.2.2.2.2.2.2.1.toL)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.1)
          hτc.2.1 (hwv.2.2.2.2.2.2.1.closed _) hp)
        (BC.SharedSubtype.addLive hD hwv.2.2.2.2.2.2.2.2.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2.2)
          (hwv.2.2.2.2.2.2.2.2.closed _) hτc.2.2 hc)
  | cyclicMutLoan heq hmem hshared =>
      /- `SharedSubtype-CyclicMutableLoan` carries no lower bound on the view's
         lifetime, so — unlike `SharedSubtype-MutableLoan` — the view can simply
         be re-anchored at `∅`, which is dead in every context. -/
      subst heq
      have hwView := (List.forall_mem_cons.mpr
        ⟨hwv.1, fun _ hmem => (hwv.2 _ hmem).1⟩) _ hmem
      rename_i τ_view _
      have hview : BC.Ty.ValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hv.2.2.1
        · exact hv.2.2.2 _ hmem'
      exact .cyclicMutLoan rfl hmem
        (.mutLoanDeadLeftOld rfl rfl (by decide) (BC.LftDead.emptyDead rfl)
          (BC.SharedSubtype.addLive hD hwView.toL
            (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
            (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) (hwView.closed _) hτc
                (BC.SharedSubtype.mutLoan_source_inv hshared)))
  | shrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hle)
        (BC.SharedSubtype.addLive hD hwv.2.1.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2)
          (hwv.2.1.closed _) hτc.2 hshared)
  | deadShrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      have hv := avl_deadShrBorrow_base hv
      have hwv := hwv.deadShrBorrow_base
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .deadShrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hle)
        (BC.SharedSubtype.addLive hD hwv.2.2.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_u.2)
          (hwv.2.2.closed _) hτc.2 hshared)
  | @mutLoan _ _ _ vis ℓ α₀ α₁ β τ_f τ_view τs heq hle hmem hshared =>
      subst heq
      have hview : BC.Ty.ValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.1
        · exact hv.2.2.2 τ_view hmem
      have hwView : BC.Ty.WellFormed D Δ.toBC τ_view := (List.forall_mem_cons.mpr
        ⟨hwv.1, fun _ hmem => (hwv.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftValid.ne_fresh (β := some α₀) hfreshΓ' (BC.LftValid_some.mpr hv.1)
      by_cases hγ : β = some α
      · subst hγ
        obtain ⟨δ, -, hdead, hle'⟩ := BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe hle
        have hinner' := BC.SharedSubtype.addLive hD hwView.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hwView.closed hτc
              (BC.SharedSubtype.mutLoan_source_inv hshared)
        exact .mutLoan rfl hle' hmem (.mutLoanDeadLeftOld rfl rfl (by decide) hdead hinner')
      · have hsource : α ∉ (BC.Ty.mutLoan β τ_view).lifetimes := by
          rcases β with _ | b
          · simpa [BC.Ty.lifetimes] using
              BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview
          · have hb : b ≠ α := fun h => hγ (h ▸ rfl)
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Ne.symm hb,
              BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .mutLoan rfl (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hD (BC.Ty.WellFormedL.mutLoan_iff.mpr hwView.toL) hsource
            (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
            ⟨by cases β <;> trivial, hwView.closed⟩ hτc
            hshared)
  | @virtualMutLoan _ _ _ α₀ α₁ β v_inner τ_f τ_view τs heq hle hmem hshared =>
      subst heq
      have hview : BC.Ty.ValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.2.1
        · exact hv.2.2.2.2 τ_view hmem
      have hwView : BC.Ty.WellFormed D Δ.toBC τ_view := (List.forall_mem_cons.mpr
        ⟨hwv.2.2.1, fun _ hmem => (hwv.2.2.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftValid.ne_fresh (β := some α₀) hfreshΓ' (BC.LftValid_some.mpr hv.1)
      by_cases hγ : β = some α
      · subst hγ
        obtain ⟨δ, -, hdead, hle'⟩ := BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe hle
        have hinner' := BC.SharedSubtype.addLive hD hwView.toL
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
          (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hwView.closed hτc
              (BC.SharedSubtype.mutLoan_source_inv hshared)
        exact .virtualMutLoan rfl hle' hmem (.mutLoanDeadLeftOld rfl rfl (by decide) hdead hinner')
      · have hsource : α ∉ (BC.Ty.mutLoan β τ_view).lifetimes := by
          rcases β with _ | b
          · simpa [BC.Ty.lifetimes] using
              BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview
          · have hb : b ≠ α := fun h => hγ (h ▸ rfl)
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Ne.symm hb,
              BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .virtualMutLoan rfl (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hD (BC.Ty.WellFormedL.mutLoan_iff.mpr hwView.toL) hsource
            (BC.Ty.ValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
            ⟨by cases β <;> trivial, hwView.closed⟩ hτc
            hshared)
  | fakeMutLoan heq hty hle hinner =>
      subst heq
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .fakeMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hv.1) hle)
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
  | deadMutBorrowEnter heq hinner =>
      subst heq
      exact .deadMutBorrowEnter rfl (recurse hfreshΓ hfreshΓ' hw.2.2.2.2.2.2.2.2.2 hv.2.2.2.2.2 hτ
        hτc hinner (by apply Prod.Lex.left; simp; omega))
  | deadShrBorrowEnter heq hinner =>
      subst heq
      exact .deadShrBorrowEnter rfl (recurse hfreshΓ hfreshΓ' hw.2.2.2.2.2.2 hv.2.2.2 hτ
        hτc hinner (by apply Prod.Lex.left; simp; omega))
  | bot hty hc => exact .bot hty hc
  | mutBorrowDeadRight hty hdead hc =>
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hdead) hc
  | shrBorrowDeadRight hty hdead hc =>
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1) hdead) hc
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
      rw [← BC.LftCtx.addLive_kill hfreshΓ
        (BC.LftValid.ne_fresh hfreshΓ' hτ_u.1)] at hinner
      exact .mutLoanRight rfl hinner
  | shrLoanRight hty hinner =>
      subst hty
      have hτ_u := hτ
      avl_simp at hτ_u
      exact .shrLoanRight rfl
        (recurse hfreshΓ hfreshΓ' hw hv hτ_u.2 hτc.2 hinner
          (by apply Prod.Lex.right; simp; omega))
private theorem SharedSubtypeVT.addLive {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {α : Lifetime} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hwv : v.WellFormed D Δ Γwf Αwf allowDead) (hfresh : Γ.fresh α)
    (hv : Value.AllValidLifetimes Γ v)
    (hτ : BC.Ty.ValidLifetimes Γ τ) (hτc : τ.Closed)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ :=
  SharedSubtypeVT.addLiveAux hD hfresh hfresh hwv hv hτ hτc h

private theorem relatedMutb.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Ty}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hwp : τ_p.WellFormed D Δ.toBC) (hwf : τ_f.WellFormed D Δ.toBC)
    (hf : BC.Ty.ValidLifetimes Γ τ_f)
    (hp : BC.Ty.ValidLifetimes Γ τ_p)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (Γ.addLive α) α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, BC.Subtype.addLive hD BC.LftSet.empty_ne hwp.toL
    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hp)
    (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hf) (hwp.closed _) (hwf.closed _) h.2⟩

private theorem Env.AnonDroppable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ (Γ.addLive α) Ω := by
  intro b v hmem hb
  exact Forgettable.addLive hwf.declsWf hfresh BC.LftSet.empty_ne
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
    exact BC.LftDead.dead rfl hβ

private theorem Env.WellFormedAndLive.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (Γ.addLive α) Ω := by
  have transport : ∀ {a b : BC.Ty}, a.WellFormed D Δ.toBC → b.WellFormed D Δ.toBC →
      BC.Ty.ValidLifetimes Γ a → BC.Ty.ValidLifetimes Γ b →
      BC.Subtype D Δ.toBC Γ ∅ a b → BC.Subtype D Δ.toBC (Γ.addLive α) ∅ a b := by
    intro a b hw hw' ha hb hs
    exact BC.Subtype.addLive h.declsWf BC.LftSet.empty_ne hw.toL
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh ha)
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hb) (hw.closed _) (hw'.closed _) hs
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes
        (fun hlookup => BC.Ty.AllFrozen.addLive (h.tyVarsWf.frozen hlookup)) (by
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
      relatedMutb.addLive h.declsWf hfresh hwfb.2.2.2.2 hwfl.2.2.2.1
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
      relatedMutb.addLive h.declsWf hfresh hwfb.2.2.2.2 hwfl.2.2.2.1
        hall.2.2.1 halb.2.2.2.1 hrel⟩
  · intro π_l vis ℓ Α_c α_l τ_f τs hloan
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    obtain ⟨_, hwfl⟩ := h.toWellFormed.wellFormed_read hloan
    refine ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, ?_⟩
    exact BC.Subtype.addLive h.declsWf BC.LftSet.empty_ne
      (Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf) halb.2.2.2.2.2.2 rfl))
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hall.2.2.1)
      (hwfb.2.2.2.1.weak h.declsWf).toBC_closed (hwfl.2.2.2.1.closed _)
      htype
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
    obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, htype⟩ := h.cmbToCml hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    obtain ⟨_, hwfl⟩ := h.toWellFormed.wellFormed_read hloan
    refine ⟨π_l, vis, α_l, τ_f, τs, hloan, ?_⟩
    exact BC.Subtype.addLive h.declsWf BC.LftSet.empty_ne
      (Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf) halb.2.2.2.2.2.2 rfl))
      (BC.Ty.ValidLifetimes.not_mem_lifetimes hfresh hall.2.2.1)
      (hwfb.2.2.2.1.weak h.declsWf).toBC_closed (hwfl.2.2.2.1.closed _)
      htype
  · intro π_l res vis ℓ a₀ b₀ b γ p f ts c hl
    obtain ⟨π_b, res_b, a, β, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hl
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_b, res_b, a, β, p_b, f_b_0, f_b, ts_b, hb,
      transport hwl.2.2.2.2.2.2.2.2.2.1 hwb.2.2.2.2.2.2.2.1 hll.2.2.2.2.2.1 hlb.2.2.2.2.1 hp,
      transport hwb.2.2.2.2.2.2.2.2.1 hwl.2.2.2.2.2.2.2.2.2.2.1 hlb.2.2.2.2.2.2.1
        hll.2.2.2.2.2.2.1 hf⟩
  · intro π_b res_b ℓ a₀ a b₀ β p f₀ f ts hb
    obtain ⟨π_l, res, vis, γ, b, p_l, f_l, ts_l, c, hl, hp, hf⟩ := h.rbToRl hb
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_l, res, vis, γ, b, p_l, f_l, ts_l, c, hl,
      transport hwl.2.2.2.2.2.2.2.2.2.1 hwb.2.2.2.2.2.2.2.1 hll.2.2.2.2.2.1 hlb.2.2.2.2.1 hp,
      transport hwb.2.2.2.2.2.2.2.2.1 hwl.2.2.2.2.2.2.2.2.2.2.1 hlb.2.2.2.2.2.2.1
        hll.2.2.2.2.2.2.1 hf⟩
  · intro π_l vis ℓ Α_c b₀ b f ts c hl
    obtain ⟨π_b, β, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hl
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_b, β, f_b_0, f_b, p, ts_b, hb,
      HasType.addLive h.declsWf hfresh BC.LftSet.empty_ne hwl.2.2.2.1 hll.2.2.2.1
        hlb.2.2.2.2.2.1 (hwb.2.2.2.2.2.2.1.closed _) ht,
      transport hwb.2.2.2.2.2.1 hwl.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨π_l, vis, b, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrl hb
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_l, vis, b, f_l, ts_l, c, hl,
      HasType.addLive h.declsWf hfresh BC.LftSet.empty_ne hwl.2.2.2.1 hll.2.2.2.1
        hlb.2.2.2.2.2.1 (hwb.2.2.2.2.2.2.1.closed _) ht,
      transport hwb.2.2.2.2.2.1 hwl.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ α₀ τ₀ β τ hborrow
    obtain ⟨π_l, vis, γ, v_l, hloan, hle, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_read hborrow
    have hall := h.allLive_read hloan
    have hreadValue := hloan.append (.shrLoan rfl rfl (.base rfl rfl))
    obtain ⟨Α_v, hwValue⟩ := h.toWellFormed.wellFormed_read hreadValue
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
      BC.LftValid.ne_fresh hfresh (BC.LftValid_some.mpr halb.1)
    exact ⟨π_l, vis, γ, v_l, hloan,
      BC.LftLe.addLive_of_ne hfresh hα₀ hle,
      SharedSubtypeVT.addLive h.declsWf hwValue hfresh hall.2 halb.2.1
        (hwfb.2.2.1.closed _) hsub⟩
  · intro p hp
    exact Value.AllValidLifetimes.addLive (h.allLive p hp)

theorem Env.SimInvariant.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
    h.closedCycles, h.borrowDepAcyclic⟩

theorem TyVarCtx.WellFormed.addLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Lifetime} (h : TyVarCtx.WellFormed D Δ Γ)
    (hfresh : Γ.fresh α) : TyVarCtx.WellFormed D Δ (Γ.addLive α) := by
  apply h.withLifetimes
  · intro name τ ht
    exact BC.Ty.AllFrozen.addLive (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono (BC.Ctx.Le.frozenOnly_addLive hfresh)⟩

end BorrowCheck.LLBCA

end
