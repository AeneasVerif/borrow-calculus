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

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

private theorem BC.LftLe.addLive_aux {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option BC.LftVar} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    (β ≠ some (.free α) → BC.LftLe (Γ.addLive α) β γ) ∧
    (γ = some (.free α) → β ≠ some (.free α) →
      ∃ δ, δ ≠ some (.free α) ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) β δ) := by
  induction h with
  | refl heq =>
      exact ⟨fun _ => .refl heq, fun hb ha => (ha (heq.trans hb)).elim⟩
  | assum hmem =>
      refine ⟨fun _ => .assum hmem, ?_⟩
      intro hb _
      injection hb with hb
      injection hb with hb
      exact ((hfresh.2.2 _ hmem).2 hb).elim
  | @trans a b c h₀ h₁ ih₀ ih₁ =>
      exact ⟨fun ha => by
          by_cases hb : b = some (.free α)
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₀.2 hb ha
            exact .trans hle (.deadLe hdead)
          · exact .trans (ih₀.1 ha) (ih₁.1 hb),
        fun hc ha => by
          by_cases hb : b = some (.free α)
          · exact ih₀.2 hb ha
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₁.2 hc hb
            exact ⟨δ, hδ, hdead, .trans (ih₀.1 ha) hle⟩⟩
  | @deadLe a b hd =>
      have hdead : a ≠ some (.free α) → BC.LftDead (Γ.addLive α) a := by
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
    {α : Lifetime} {β γ : Option BC.LftVar} (hfresh : Γ.fresh α)
    (hβ : β ≠ some (.free α)) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) β γ :=
  (BC.LftLe.addLive_aux hfresh h).1 hβ

private theorem BC.LftLe.addLive_to_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option BC.LftVar} (hfresh : Γ.fresh α)
    (hβ : β ≠ some (.free α)) (h : BC.LftLe Γ β (some (.free α))) :
    ∃ δ, δ ≠ some (.free α) ∧ BC.LftDead (Γ.addLive α) δ ∧
      BC.LftLe (Γ.addLive α) β δ :=
  (BC.LftLe.addLive_aux hfresh h).2 rfl hβ

private theorem BC.LftDead.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option BC.LftVar}
    (hfresh : Γ.fresh α) (hβ : β ≠ some (.free α))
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
    {α : Lifetime} {β : Option BC.LftVar}
    (hfresh : Γ.fresh α) :
    (Γ.kill β).fresh α := by
  rcases β with _ | (β | b)
  · exact hfresh
  · refine ⟨?_, ?_, ?_⟩
    · exact fun h => hfresh.1 (Finset.mem_filter.mp h).1
    · exact fun h => hfresh.2.1 (Finset.mem_filter.mp h).1
    · intro c hc
      exact hfresh.2.2 c (Finset.mem_filter.mp hc).1
  · exact hfresh

private theorem BC.LftCtx.addLive_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option BC.LftVar}
    (hfresh : Γ.fresh α) (hne : β ≠ some (.free α)) :
    (Γ.addLive α).kill β = (Γ.kill β).addLive α := by
  rcases β with _ | (β | b)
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
  · rfl

private theorem optionalLifetimeSet_not_mem
    {α : Lifetime} {β : Option Lifetime}
    (h : α ∉ β.toList.toFinset) :
    β ≠ some α := by
  cases β with
  | none => simp
  | some β =>
      intro heq
      injection heq with heq
      subst β
      exact h (by simp)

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

/-- A declared lifetime binder reads back either to nothing or to one of the
    supplied arguments. -/
private theorem BC.Values.AllValidLifetimes.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => trivial
  | cons a l ih =>
      exact ⟨h a (by simp), ih (fun w hw => h w (by simp [hw]))⟩

private theorem BC.TypeDecl.lftArg_eq_none_or_mem {T_d : BC.TypeDecl}
    {αs : List (Option BC.LftVar)} {x : Lifetime} :
    T_d.lftArg αs x = none ∨ T_d.lftArg αs x ∈ αs := by
  simp only [BC.TypeDecl.lftArg]
  cases T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none => exact Or.inl rfl
  | some i =>
      cases h : αs[i]? with
      | none => exact Or.inl (by simp [h])
      | some a => exact Or.inr (by simpa [h] using List.mem_of_getElem? h)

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
    {αs : List (Option BC.LftVar)} {τs τf : List BC.Value}
    (hfields : T_d.fieldTypes n αs τs = τf)
    (h : α ∉ (BC.Value.adt T αs τs).lifetimes) :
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

private theorem BC.Value.not_mem_cons_lifetimes_get
    {α : Lifetime} {T : String} {n : Nat}
    {τs υs : List BC.Value}
    (h : α ∉ (BC.Value.cons T n τs υs).lifetimes) :
    ∀ k (hk : k < υs.length), α ∉ υs[k].lifetimes := by
  intro k hk hmem
  apply h
  simpa only [BC.Value.lifetimes] using
    BC.mem_foldl_lifetimes_of_get (acc := ∅) k hk hmem

private theorem BC.LftComp.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {p : BC.Variance} {β γ : Option BC.LftVar}
    (hfresh : Γ.fresh α) (hβ : β ≠ some (.free α)) (hγ : γ ≠ some (.free α))
    (h : BC.LftComp Γ p β γ) :
    BC.LftComp (Γ.addLive α) p β γ := by
  cases p with
  | covariant => exact BC.LftLe.addLive_of_ne hfresh hγ h
  | contravariant => exact BC.LftLe.addLive_of_ne hfresh hβ h
  | invariant =>
      exact ⟨BC.LftLe.addLive_of_ne hfresh hβ h.1,
        BC.LftLe.addLive_of_ne hfresh hγ h.2⟩

/-! ### Erasing a freshly revived lifetime from an existential witness

`AdtLftForgettable` quantifies existentially over lifetime arguments, and its
witness may legitimately mention `α` while `α` is still dead — `LftComp Γ
covariant β α` holds for any `β` by `Lft-Dead`. Reviving `α` breaks that. The
repair is to *normalise* the witness first, replacing `α` by the empty lifetime
`∅`, which is dead in every context: whatever the witness said through `α`, it
says at least as much through `∅`. -/

/-- Replace `α` by the empty lifetime. -/
private def BC.eraseLft (α : Lifetime) (β : Option BC.LftVar) : Option BC.LftVar :=
  if β = some (.free α) then none else β

private theorem BC.eraseLft_none {α : Lifetime} : BC.eraseLft α none = none := by
  simp [BC.eraseLft]

private theorem BC.eraseLft_eq_self {α : Lifetime} {β : Option BC.LftVar}
    (hβ : β ≠ some (.free α)) : BC.eraseLft α β = β := by
  simp [BC.eraseLft, hβ]

private theorem BC.eraseLft_self {α : Lifetime} :
    BC.eraseLft α (some (.free α)) = none := by
  simp [BC.eraseLft]

private theorem BC.LftLe.addLive_erase {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option BC.LftVar} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) (BC.eraseLft α β) (BC.eraseLft α γ) := by
  by_cases hβ : β = some (.free α)
  · subst hβ
    rw [BC.eraseLft_self]
    exact BC.LftLe.deadLe BC.LftDead.empty
  by_cases hγ : γ = some (.free α)
  · subst hγ
    rw [BC.eraseLft_eq_self hβ, BC.eraseLft_self]
    obtain ⟨δ, _, hdead, hle⟩ := BC.LftLe.addLive_to_fresh hfresh hβ h
    exact BC.LftLe.deadLe (BC.LftDead.leDead hdead hle)
  · rw [BC.eraseLft_eq_self hβ, BC.eraseLft_eq_self hγ]
    exact BC.LftLe.addLive_of_ne hfresh hβ h

private theorem BC.LftComp.addLive_erase {Γ : BC.LftCtx}
    {α : Lifetime} {p : BC.Variance} {β γ : Option BC.LftVar}
    (hfresh : Γ.fresh α) (h : BC.LftComp Γ p β γ) :
    BC.LftComp (Γ.addLive α) p (BC.eraseLft α β) (BC.eraseLft α γ) := by
  cases p with
  | covariant => exact BC.LftLe.addLive_erase hfresh h
  | contravariant => exact BC.LftLe.addLive_erase hfresh h
  | invariant =>
      exact ⟨BC.LftLe.addLive_erase hfresh h.1, BC.LftLe.addLive_erase hfresh h.2⟩

private theorem BC.AdtLftForgettable.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {T : String} {αs : List (Option BC.LftVar)}
    (hfresh : Γ.fresh α) (hα : ∀ β ∈ αs, β ≠ some (.free α))
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D (Γ.addLive α) T αs := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hcons⟩ := h
  have hmap : ∀ x, T_d.lftArg (αs'.map (BC.eraseLft α)) x =
      BC.eraseLft α (T_d.lftArg αs' x) :=
    fun _ => (BC.TypeDecl.lftArg_map (f := BC.eraseLft α) BC.eraseLft_none).symm
  refine ⟨T_d, hd, αs'.map (BC.eraseLft α), by simpa only [List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · rw [← BC.eraseLft_eq_self (hα _ (List.getElem_mem hi))]
    simpa only [List.getElem_map] using BC.LftComp.addLive_erase hfresh (hcomp i hi)
  · simpa only [hmap] using BC.LftLe.addLive_erase hfresh (hcons c hc)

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
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem BC.Value.AllValidLifetimes.not_mem_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (hall : BC.Value.AllValidLifetimes Γ τ) :
    α ∉ τ.lifetimes :=
  fun hm => hfresh.1 (BC.Value.lifetimes_allLive hall α hm)

/-! ### Reviving a lifetime while erasing it from the types

Reviving `α` cannot be proved with the types held fixed: `Subtype-Trans`
introduces an intermediate type out of thin air, and nothing forces that
intermediate to avoid the lifetime `α` that is about to be revived. A
derivation of `Γ ⊢ τ₀ ≤ τ₁` with `α`-free endpoints may perfectly well go
through `α` — and every step that did so used `Γ ⊢ dead(α)`, which reviving `α`
destroys.

The repair is the one `KillRel` was built for: prove the statement for types
from which `α` has been *erased*, and let the `Subtype-Trans` case erase its own
intermediate. The public wrappers recover the original statement because
erasure is the identity on `α`-free types.

The finite normalization context keeps every source-live lifetime and every
endpoint/index lifetime, except `α`. Intermediate types are normalized too:
any additional lifetime erased from an intermediate was already source-dead.
Thus the support need not bound the names introduced by transitivity or ADT
field instantiation. -/

/-- A finite normalization context, excluding the lifetime being revived. -/
private def BC.LftCtx.without (S : Finset Lifetime) (α : Lifetime) : BC.LftCtx :=
  { live := S.erase α
    frozen := ∅
    constraints := ∅
    frozenLive := by simp
    liveValid := by simp }

@[simp] private theorem BC.LftCtx.live_without {S : Finset Lifetime} {α β : Lifetime} :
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

private theorem FreshSupport.kill {Γ Ξ : BC.LftCtx} {α : Lifetime}
    (h : FreshSupport Γ Ξ α) (β : Option Lifetime) :
    FreshSupport (Γ.kill β) Ξ α := by
  refine ⟨BC.LftCtx.fresh_kill h.sourceFresh, h.targetFresh, ?_⟩
  intro x hx
  cases β with
  | none => exact h.live hx
  | some β => exact h.live (BorrowCheck.BC.LftLive.kill_some_iff.mp hx).1

private theorem FreshSupport.upClosed {Γ Ξ : BC.LftCtx} {α : Lifetime}
    (h : FreshSupport Γ Ξ α) : BC.LftCtx.UpClosed Γ Ξ :=
  fun _ _ _ hc => h.live (Γ.liveValid _ hc).2

private theorem BC.LftCtx.killOpt_ne_fresh {Ξ : BC.LftCtx} {α : Lifetime}
    (hfresh : Ξ.fresh α) (β : Option BC.LftVar) : Ξ.killOpt β ≠ some (.free α) := by
  rcases β with _ | (β | b)
  · simp
  · by_cases h : BC.LftLive Ξ β
    · rw [BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime_eq_self (α := some (.free _)) h]
      intro heq
      simp only [Option.some.injEq, BorrowCheck.BC.LftVar.free.injEq] at heq
      exact hfresh.1 (heq ▸ h)
    · rw [BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime,
        if_pos (BorrowCheck.BC.LftDead.mem h)]
      simp
  · simp

private theorem BC.LftDead.addLive_killOpt {Γ Ξ : BC.LftCtx} {α : Lifetime}
    {β : Option BC.LftVar} (hfresh : FreshSupport Γ Ξ α) (h : BC.LftDead Γ β) :
    BC.LftDead (Γ.addLive α) (Ξ.killOpt β) := by
  rcases β with _ | (β | b)
  · rw [BorrowCheck.BC.LftCtx.killOpt_none]
    exact .empty
  · by_cases hkeep : BC.LftLive Ξ β
    · rw [BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime_eq_self (α := some (.free _))
    hkeep]
      refine BC.LftDead.addLive_of_ne hfresh.sourceFresh (fun heq => ?_) h
      simp only [Option.some.injEq, BorrowCheck.BC.LftVar.free.injEq] at heq
      exact hfresh.targetFresh.1 (heq ▸ hkeep)
    · rw [BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime,
        if_pos (BorrowCheck.BC.LftDead.mem hkeep)]
      exact .empty
  · cases h

private theorem BC.LftLe.addLive_killOpt {Γ Ξ : BC.LftCtx} {α : Lifetime}
    {β γ : Option BC.LftVar} (hfresh : FreshSupport Γ Ξ α) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) (Ξ.killOpt β) (Ξ.killOpt γ) := by
  induction h with
  | refl heq => exact .refl (congrArg Ξ.killOpt heq)
  | assum hc =>
      have hs : BC.LftLive Ξ _ := hfresh.live (Γ.liveValid _ hc).1
      have hl : BC.LftLive Ξ _ := hfresh.live (Γ.liveValid _ hc).2
      rw [BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime_eq_self (α := some (.free _))
      hs,
        BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime_eq_self (α := some (.free _)) hl]
      exact .assum hc
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (BC.LftDead.addLive_killOpt hfresh hd)

/-- Reviving a fresh lifetime after erasing it, as a lifetime morphism. -/
private theorem BC.addLive_morphism {Γ Ξ : BC.LftCtx} {α : Lifetime}
    (hfresh : FreshSupport Γ Ξ α) :
    FrozenForget.LftMorphism (FrozenForget.killOptFree Ξ) Γ (Γ.addLive α) where
  empty := ite_self none
  le := fun h => by
    rw [FrozenForget.mapFree_killOptFree, FrozenForget.mapFree_killOptFree]
    exact BC.LftLe.addLive_killOpt hfresh h
  dead := fun h => by
    rw [FrozenForget.mapFree_killOptFree]
    exact BC.LftDead.addLive_killOpt hfresh h

private theorem BC.LftComp.addLive_killOpt {Γ Ξ : BC.LftCtx} {α : Lifetime}
    {p : BC.Variance} {β γ : Option BC.LftVar}
    (hfresh : FreshSupport Γ Ξ α) (h : BC.LftComp Γ p β γ) :
    BC.LftComp (Γ.addLive α) p (Ξ.killOpt β) (Ξ.killOpt γ) := by
  cases p with
  | covariant => exact BC.LftLe.addLive_killOpt hfresh h
  | contravariant => exact BC.LftLe.addLive_killOpt hfresh h
  | invariant =>
      exact ⟨BC.LftLe.addLive_killOpt hfresh h.1, BC.LftLe.addLive_killOpt hfresh h.2⟩

/-- A normalization-erased lifetime was already dead in the source context. -/
private theorem BC.LftCtx.addLive_kill_killOpt {Γ Ξ : BC.LftCtx} {α : Lifetime}
    (hfresh : FreshSupport Γ Ξ α) (β : Option BC.LftVar) :
    (Γ.addLive α).kill (Ξ.killOpt β) =
      (Γ.kill β).addLive α := by
  rcases β with _ | (β | b)
  · rw [BorrowCheck.BC.LftCtx.killOpt_none]
    rfl
  · by_cases hkeep : BC.LftLive Ξ β
    · rw [BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime_eq_self (α := some (.free _))
    hkeep]
      refine BC.LftCtx.addLive_kill hfresh.sourceFresh (fun heq => ?_)
      simp only [Option.some.injEq, BorrowCheck.BC.LftVar.free.injEq] at heq
      exact hfresh.targetFresh.1 (heq ▸ hkeep)
    · have hd : BC.LftDead Γ (some (.free β)) := .mem (fun h => hkeep (hfresh.live h))
      rw [BorrowCheck.BC.LftCtx.killOpt, BorrowCheck.BC.endLifetime,
        if_pos (BorrowCheck.BC.LftDead.mem hkeep),
        BorrowCheck.BC.LftCtx.kill_eq_of_dead hd]
      rfl
  · rw [BorrowCheck.BC.LftCtx.killOpt_bound]
    rfl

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
    (hD : D.WellFormed) (hw₀ : τ₀.WellFormedRec D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (hlc₀ : τ₀.LCv []) (hlc₁ : τ₁.LCv [])
    (h : BC.SharedSubtype D Δ.toBC Γ τ₀ τ₁) :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α) τ₀ τ₁ := by
  have hS : α ∉ τ₀.lifetimes ∪ τ₁.lifetimes := by
    simp only [Finset.mem_union, not_or]
    exact ⟨h₀, h₁⟩
  exact BorrowCheck.BC.SharedSubtype.keep (Γ := Γ) (Γ' := Γ.addLive α)
    (F := Γ.live ∪ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD Finset.subset_union_left (fun c hc => hc)
    (BC.LftCtx.addLive_dead hS) (fun x hx => by grind) (fun x hx => by grind)
    hw₀ hlc₀ hlc₁ h

private theorem BC.AdtLftForgettable.addLive_killOpt {Γ Ξ : BC.LftCtx}
    {α : Lifetime} {T : String} {αs : List (Option BC.LftVar)}
    (hfresh : FreshSupport Γ Ξ α) (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D (Γ.addLive α) T
      (αs.map Ξ.killOpt) :=
  BC.AdtLftForgettable.addLive hfresh.sourceFresh
    (fun _ hβ => by
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hβ
      exact BC.LftCtx.killOpt_ne_fresh hfresh.targetFresh γ)
    (BC.AdtLftForgettable.killOutside hfresh.upClosed h)

/-- A type closed outside its layout annotations and its sanitized form are
    shared subtypes of each other. -/
private theorem BC.SharedSubtype.sanBridge {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    (Γ : BC.LftCtx) {a : BC.Value} (hw : a.WellFormedRec D Δb) (hc : a.LCv []) :
    BC.SharedSubtype D Δb Γ a (a.sanitize []) ∧ BC.SharedSubtype D Δb Γ (a.sanitize []) a := by
  have hws := (BC.Value.WellFormedRec.sanitize_iff hD a []).mpr hw
  have h := (BC.Value.layoutEquivalent_sanitize hD a [] hc hw).subtypeRecV hD Δb Γ ∅ hc hw hws
  exact ⟨h.1.toSharedRec hD hw, h.2.toSharedRec hD hws⟩

/-- Re-anchoring the source of a shared subtyping on its sanitized form, the
    target being closed outside its layout annotations. -/
private theorem BC.SharedSubtype.sanSource {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {a b : BC.Value} (h : BC.SharedSubtype D Δb Γ a b)
    (ha : a.WellFormedRec D Δb) (hcb : b.LCv []) :
    BC.SharedSubtype D Δb Γ (a.sanitize []) b := by
  have hb := (h.wellFormedRec_iff hD).mp ha
  exact BC.SharedSubtype.transRule ((BC.subtypeBlock_sanitize hD).1 h ha hb)
    (BC.SharedSubtype.sanBridge hD Γ hb hcb).2

/-- Re-anchoring the view lifetime of a mutable loan on its sanitized form. -/
private theorem BC.SharedSubtype.sanMutLoan {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {β : Option BC.LftVar} {x τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.mutLoan β x) τ) (hx : x.WellFormedRec D Δb)
    (hcx : x.LCv []) (hcτ : τ.LCv []) :
    BC.SharedSubtype D Δb Γ (.mutLoan (BC.LftVar.sanitize [] β) x) τ := by
  have hw : (BC.Value.mutLoan β x).WellFormedRec D Δb := BC.Value.WellFormedRec.mutLoan_iff.mpr hx
  have hτ := (h.wellFormedRec_iff hD).mp hw
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw hτ
  simp only [BC.Value.sanitize] at hs
  exact BC.SharedSubtype.transRule (BC.SharedSubtype.transRule
    (.mutLoan rfl rfl (BC.LftLe.refl rfl) (BC.SharedSubtype.sanBridge hD Γ hx hcx).1) hs)
    (BC.SharedSubtype.sanBridge hD Γ hτ hcτ).2

/-- Re-anchoring the lifetimes and the future of a reserved borrow on their
    sanitized forms. -/
private theorem BC.SharedSubtype.sanResBorrow {Δb : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {α β : Option BC.LftVar} {x f τ : BC.Value}
    (h : BC.SharedSubtype D Δb Γ (.resBorrow α x β f) τ) (hτ : τ.WellFormedRec D Δb)
    (hcx : x.LCv []) (hcτ : τ.LCv []) :
    BC.SharedSubtype D Δb Γ
      (.resBorrow (BC.LftVar.sanitize [] α) x (BC.LftVar.sanitize [] β) (f.sanitize [])) τ := by
  have hw := (h.wellFormedRec_iff hD).mpr hτ
  obtain ⟨-, hx, -⟩ := BC.Value.WellFormedRec.resBorrow_iff.mp hw
  have hs := (BC.subtypeBlock_sanitize hD).1 h hw hτ
  simp only [BC.Value.sanitize] at hs
  exact BC.SharedSubtype.transRule (BC.SharedSubtype.transRule
    (.resBorrow rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
      (BC.SharedSubtype.sanBridge hD Γ hx hcx).1 (.refl rfl)) hs)
    (BC.SharedSubtype.sanBridge hD Γ hτ hcτ).2

/-- The shared-subtyping premise of `Subtype-SharedBorrow`, moved onto the
    erased types and the revived context: erase first at `Γ` — where the
    derivation still lives — then revive, which is legitimate because the
    erased types no longer mention `α`. -/
private theorem BC.SharedSubtype.addLive_killRel {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {α : Lifetime} {a b a' b' : BC.Value}
    (hD : D.WellFormed) (hfresh : FreshSupport Γ Ξ α)
    (h : BC.SharedSubtype D Δ.toBC Γ a b)
    (hwa : a.WellFormedRec D Δ.toBC) (hwb : b.WellFormedRec D Δ.toBC)
    (hwa' : a'.WellFormedRec D Δ.toBC) (hwb' : b'.WellFormedRec D Δ.toBC)
    (hra : BC.KillRel Ξ a a')
    (hrb : BC.KillRel Ξ b b') (hla : a.LCv [] := by lcv_close)
    (hlb : b.LCv [] := by lcv_close) :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α) a' b' :=
  FrozenForget.sharedSubtypeRec_morphism hD h _
    (BC.addLive_morphism hfresh)
    hwa hwb hwa' hwb' hra hrb hla hlb

/-! ### Reuse the reviewed mutual lifetime-morphism transport -/

/-! ### The public statements

Finite endpoint/index support makes normalization the identity there, so the
wrappers keep the statements their callers expect. -/

private theorem BC.LftCtx.without_support {Γ : BC.LftCtx} {α : Lifetime}
    (hfresh : Γ.fresh α) (S : Finset Lifetime) (hS : Γ.live ⊆ S) :
    FreshSupport Γ (BC.LftCtx.without S α) α :=
  ⟨hfresh, BC.LftCtx.fresh_without S α, fun _ hx =>
    BC.LftCtx.live_without.mpr ⟨hS hx, fun heq => hfresh.1 (heq ▸ hx)⟩⟩

private theorem FreshSupport.twoContexts {Γ Γ' : BC.LftCtx} {α : Lifetime}
    (hΓ : Γ.fresh α) (hΓ' : Γ'.fresh α) :
    FreshSupport Γ (BC.LftCtx.without (Γ.live ∪ Γ'.live) α) α ∧
      Γ'.live ⊆ (BC.LftCtx.without (Γ.live ∪ Γ'.live) α).live :=
  ⟨BC.LftCtx.without_support hΓ _ Finset.subset_union_left,
    (BC.LftCtx.without_support hΓ' _ Finset.subset_union_right).live⟩

/-- The empty index trivially mentions no `α`. -/
private theorem BC.LftSet.empty_ne {α : Lifetime} :
    ∀ β ∈ (∅ : BC.LftSet), β ≠ some (.free α) := by
  intro β hβ
  exact absurd hβ (Finset.notMem_empty β)

private theorem BC.Subtype.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed)
    (hΑ : ∀ β ∈ Α, β ≠ some (.free α))
    (hw₀ : τ₀.WellFormedRec D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (hlc₀ : τ₀.LCv []) (hlc₁ : τ₁.LCv [])
    (h : BC.Subtype D Δ.toBC Γ Α τ₀ τ₁) :
    BC.Subtype D Δ.toBC (Γ.addLive α) Α τ₀ τ₁ := by
  let S := τ₀.lifetimes ∪ τ₁.lifetimes ∪ Α.biUnion BC.LftVar.freeLifetimes
  have hS : α ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_biUnion, not_or]
    refine ⟨⟨h₀, h₁⟩, fun ⟨β, hβ, hm⟩ => hΑ β hβ ?_⟩
    rcases β with _ | (b | b)
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
    · simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Option.toList_some,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hm
      rw [hm]
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
  have hΑS : ∀ β, some (.free β) ∈ Α → β ∈ Γ.live ∪ S := by
    intro β hβ
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨some (.free β), hβ, by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]⟩))
  exact BorrowCheck.BC.Subtype.keep (Γ := Γ) (Γ' := Γ.addLive α) (F := Γ.live ∪ S)
    hD Finset.subset_union_left (fun c hc => hc)
    (BC.LftCtx.addLive_dead hS) hΑS (fun x hx => by grind) (fun x hx => by grind)
    hw₀ hlc₀ hlc₁ h

private theorem BC.Forgettable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΑ : ∀ β ∈ Α, β ≠ some (.free α))
    (hw : τ.WellFormedRec D Δ.toBC) (hτ : α ∉ τ.lifetimes) (hlc : τ.LCv [])
    (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    BC.Forgettable D Δ.toBC (Γ.addLive α) Α inside τ := by
  let S := τ.lifetimes ∪ Α.biUnion BC.LftVar.freeLifetimes
  have hS : α ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_biUnion, not_or]
    refine ⟨hτ, fun ⟨β, hβ, hm⟩ => hΑ β hβ ?_⟩
    rcases β with _ | (b | b)
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
    · simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?, Option.toList_some,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hm
      rw [hm]
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
  have hΑS : ∀ β, some (.free β) ∈ Α → β ∈ Γ.live ∪ S := by
    intro β hβ
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨some (.free β), hβ, by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]⟩))
  exact BorrowCheck.BC.Forgettable.keep (Γ := Γ) (Γ' := Γ.addLive α) (F := Γ.live ∪ S)
    hD Finset.subset_union_left (fun c hc => hc)
    (BC.LftCtx.addLive_dead hS) hΑS (fun x hx => by grind) hw hlc h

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
    {α : Lifetime} {β : Option BC.LftVar}
    (hfresh : Γ.fresh α) (h : BC.LftLiveOpt Γ β) :
    β ≠ some (.free α) := by
  rintro rfl
  exact hfresh.1 h

private theorem BC.LftValidOrBound.ne_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option BC.LftVar} {A : List Nat}
    (hfresh : Γ.fresh α) (h : BC.LftValidOrBound Γ β A) :
    β ≠ some (.free α) := by
  rcases β with _ | (b | b)
  · simp
  · exact BC.LftLiveOpt.ne_fresh hfresh h
  · simp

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

private theorem subtypeSequence.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some (.free α))
    (hwf : τ_f.WellFormedRec D Δ.toBC)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (Γ.addLive α) Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.addLive hD hΑ hwf
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hf)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
          (hs τ (by simp))) hf.toLCv (BorrowCheck.BC.Value.AllValidLifetimes.toLCv (hs τ (by simp)))
          h.1,
        ih ((h.1.wellFormedRec_iff hD).mp hwf) (hs τ (by simp))
          (fun τ' hτ' => hs τ' (by simp [hτ'])) h.2⟩

private theorem Forgettable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α Α_w : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some (.free α))
    (hal : Value.AllValidLifetimes Γ v)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (Γ.addLive α) Α inside v := by
  /- Well-formedness is only consulted for the BC types a value stores, so its
     own index is independent of the forgettability index and is quantified
     inside the motive: `Forgettable-SharedLoan` keeps `Α` while
     `Value.WellFormed` grows it. -/
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      (∀ β ∈ Α, β ≠ some (.free α)) →
      Value.AllValidLifetimes Γ v →
      (∃ Α_w : BC.LftSet, Value.WellFormed D Δ Γ Α_w v allowDead) →
      Forgettable D Δ (Γ.addLive α) Α inside v)
  case literalValue | symbolicElim | symbolicSubtype | ifThenElse | fnPtr =>
    intros; trivial
  case fnPtr =>
    intro _ inside v f τs τ_fn τ_fn_0 hv _ _ _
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
    intro Α inside source c res vis ℓ a₀ b₀ γ b p f ts hv ht hc hf ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hfutureWf := BC.Value.WellFormedRec.latestFuture hw.2.2.2.2.2.2.2.2.2.2.1
      hw.2.2.2.2.2.2.2.2.2.2.2
    have hfutureLive := BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.2.1
      hal.2.2.2.2.2.2.2
    have hmlWf : BC.Value.WellFormedRec D Δ.toBC (.mutLoan b (latestFuture f ts)) :=
      BC.Value.WellFormedRec.mutLoan_iff.mpr hfutureWf
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan b (latestFuture f ts)) :=
      ⟨(validOrBound_coe _).mpr hal.2.2.2.1, hfutureLive⟩
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.2.1
    have hf' := BC.Forgettable.addLive hD hΑ hmlWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmlLive) hmlLive.toLCv hf
    have hcLive := toBC_allLive (hw.2.2.2.1.weak hD) hal.2.2.2.2.1 rfl
    have ht' := BC.Subtype.addLive hD BC.LftSet.empty_ne
      hw.2.2.2.1.toBC (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hcLive)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
      hcLive.toLCv hal.2.2.2.2.2.1.toLCv ht
    rw [← BC.LftCtx.addLive_kill hfresh hne] at ht'
    exact .resLoan rfl ht' (ih BC.LftSet.empty_ne hal.2.2.2.2.1 ⟨_, hw.2.2.2.1⟩) hf'
  case resBorrow =>
    intro Α inside res_b source ℓ a₀ a b₀ β p f₀ f ts hv hf hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hcurrentWf :=
      BC.Value.WellFormedRec.latestFuture hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2
    have hcurrentLive :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2.2.2
    have hmbWf : BC.Value.WellFormedRec D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Value.WellFormedRec.mutBorrow_iff.mpr
        ⟨hw.2.2.2.2.2.1.symm, hw.2.2.2.2.2.2.2.2.1, hcurrentWf⟩
    have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      ⟨(validOrBound_coe _).mpr hal.2.2.2.1, hal.2.2.2.2.2.2.1, hcurrentLive⟩
    exact .resBorrow rfl (BC.Forgettable.addLive hD hΑ hmbWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmbLive) hmbLive.toLCv hf)
  case cyclicResLoan =>
    intro Α inside source c vis ℓ Α_c b₀ b f ts hv hf hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmlWf : BC.Value.WellFormedRec D Δ.toBC (.mutLoan (some b) (latestFuture f ts)) :=
      BC.Value.WellFormedRec.mutLoan_iff.mpr
        (BC.Value.WellFormedRec.latestFuture hw.2.2.2.2.2.1 hw.2.2.2.2.2.2)
    have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan (some b) (latestFuture f ts)) :=
      ⟨hal.2.1, BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.1 hal.2.2.2.2.2⟩
    exact .cyclicResLoan rfl (BC.Forgettable.addLive hD hΑ hmlWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmlLive) hmlLive.toLCv hf)
  case cyclicResBorrow =>
    intro Α inside source ℓ Α_c b₀ β f₀ f p ts hv hf hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have hmbWf : BC.Value.WellFormedRec D Δ.toBC (.mutBorrow β f (latestFuture p ts)) :=
      BC.Value.WellFormedRec.mutBorrow_iff.mpr
        ⟨hw.2.2.1, hw.2.2.2.2.2.1,
          BC.Value.WellFormedRec.latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2⟩
    have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f (latestFuture p ts)) :=
      ⟨(validOrBound_coe _).mpr hal.2.1, hal.2.2.2.2.1,
        BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.2.2.1 hal.2.2.2.2.2.2⟩
    exact .cyclicResBorrow rfl (BC.Forgettable.addLive hD hΑ hmbWf
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hmbLive) hmbLive.toLCv hf)
  case activatedResLoan =>
    intro Α inside source child γ β p c f hv hf hi ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Value.AllValidLifetimes Γ (.resLoan γ p c β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    exact .activatedResLoan rfl
      (BC.Forgettable.addLive hD hΑ hw.2.1
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeLive.toLCv hf)
      (ih hΑ hal.2.2.1 ⟨Α_w, hw.2.2.1⟩)
  case activatedResBorrow =>
    intro Α inside source child γ β p f hv hf hi ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    have htypeLive : BC.Value.AllValidLifetimes Γ (.resBorrow γ p β f) := by
      simpa only [Value.toBC] using toBC_allLive (hw.weak hD) hal rfl
    exact .activatedResBorrow rfl
      (BC.Forgettable.addLive hD hΑ hw.1
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh htypeLive) htypeLive.toLCv hf)
      (ih hΑ hal.2.2.1 ⟨Α_w, hw.2.1⟩)
  case ifThenElse =>
    intro Α inside source child s b τ_i_0 τ hv hc ht ih hΑ hal hw
    subst hv
    obtain ⟨Α_w, hw⟩ := hw
    exact .ifThenElse rfl (ih hΑ hal.1 ⟨Α_w, hw.1⟩)
      (BC.Forgettable.addLive hD hΑ hw.2.1
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2) hal.2.2.toLCv ht)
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
      have hwHead : BC.Value.WellFormedRec D Δ.toBC (.adt T lfts τs) := by
        obtain ⟨Td, hdw, _, hαw, hτw, _⟩ := hwf.1
        exact BC.Value.WellFormedRec.adt_iff.mpr
          ⟨⟨Td, hdw, by simpa using (hαw lfts he).symm, hτw.symm⟩, hwf.2.2⟩
      have hall : BC.Value.AllValidLifetimes Γ (.adt T lfts τs) := by
        rw [he] at hal
        refine ⟨fun β hβ => ?_, BC.Values.AllValidLifetimes.of_forall hal.2.1⟩
        simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_pure] at hβ
        obtain ⟨a, ha, rfl⟩ := hβ
        rcases a with _ | a
        · trivial
        · exact hal.1 _ ha
      exact ⟨lfts, he, hα, BC.Forgettable.addLive hD hΑ hwHead
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hall.toLCv hhead⟩
    · intro k hk
      exact ih k hk hΑ
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        ⟨Α_w, Values.WellFormed.get hwf.2.1 k hk⟩
  case mutBorrow =>
    intro _ inside v v_c ℓ β₀ β τ_p_0 τ_p hv hsub
      hinner ih _ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hτ_c : BC.Value.AllValidLifetimes Γ v_c.toBC :=
      toBC_allLive (hwf.2.2.2.1.weak hD) hal.2.2.2.2 rfl
    have hwτ_c : BC.Value.WellFormedRec D Δ.toBC v_c.toBC :=
      Value.WellFormed.toBC hwf.2.2.2.1
    have hsub' := BC.Subtype.addLive hD BC.LftSet.empty_ne hwτ_c
      (BC.Value.AllValidLifetimes.not_mem_lifetimes
        hfresh hτ_c)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes
        hfresh hal.2.2.2.1) hτ_c.toLCv hal.2.2.2.1.toLCv hsub
    rw [← BC.LftCtx.addLive_kill hfresh
      (BC.LftLiveOpt.ne_fresh hfresh hal.2.1)] at hsub'
    exact .mutBorrow rfl hsub'
      (ih BC.LftSet.empty_ne hal.2.2.2.2 ⟨_, hwf.2.2.2.1⟩)
  case deadMutBorrow =>
    intro _ inside v β τ_p_0 τ_p τ_c_0 τ_c hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hall : BC.Value.AllValidLifetimes Γ (.mutBorrow β τ_p τ_c) :=
      ⟨(validOrBound_coe _).mpr hal.1, hal.2.2.1, hal.2.2.2.2⟩
    have hwb : BC.Value.WellFormedRec D Δ.toBC (.mutBorrow β τ_p τ_c) :=
      BC.Value.WellFormedRec.mutBorrow_iff.mpr ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1⟩
    exact .deadMutBorrow rfl
      (BC.Forgettable.addLive hD hΑ hwb
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hall.toLCv hforget)
  case mutLoan =>
    intro _ inside v vis ℓ β₀ β τ_f τs hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      ⟨hal.2.1, hlatest⟩
    exact .mutLoan rfl
      (BC.Forgettable.addLive hD hΑ
        (BC.Value.WellFormedRec.mutLoan_iff.mpr
          (BC.Value.WellFormedRec.latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hall.toLCv hforget)
  case cyclicMutLoan =>
    /- Mirrors `Forgettable-MutableLoan`; a cyclic loan's lifetime is optional,
       so the BC image is `mut_loan β (latest τ_f τs)` with `β : Option`. -/
    intro _ inside v vis ℓ Α_c β τ_f τs hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ (.mutLoan β (latestFuture τ_f τs)) :=
      ⟨(validOrBound_coe _).mpr hal.1, hlatest⟩
    exact .cyclicMutLoan rfl
      (BC.Forgettable.addLive hD hΑ
        (BC.Value.WellFormedRec.mutLoan_iff.mpr
          (BC.Value.WellFormedRec.latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hall.toLCv hforget)
  case cyclicMutBorrow =>
    /- Both obligations are directly on the stored types, so no `ToBC` premise
       has to be transported. -/
    intro _ inside v v_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hv hsub hforgetC hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    exact .cyclicMutBorrow rfl
      (BC.Subtype.addLive hD BC.LftSet.empty_ne hwf.2.2.2.2.2.1
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
        hal.2.2.2.2.2.1.toLCv hal.2.2.2.1.toLCv
        hsub)
      (BC.Forgettable.addLive hD hΑ hwf.2.2.2.2.2.1
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
        hal.2.2.2.2.2.1.toLCv hforgetC)
  case virtualMutLoan =>
    intro _ inside v v_inner β₀ β τ_f τs hv hforget
      hinner ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.2.2.1 hal.2.2.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      ⟨hal.2.1, hlatest⟩
    exact .virtualMutLoan rfl
      (BC.Forgettable.addLive hD hΑ
        (BC.Value.WellFormedRec.mutLoan_iff.mpr
          (BC.Value.WellFormedRec.latestFuture hwf.2.2.2.2.2.1
            hwf.2.2.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hall.toLCv hforget)
      (ih hΑ hal.2.2.1 ⟨Α_w, hwf.1⟩)
  case fakeMutLoan =>
    intro _ inside v v_inner β hv hallow hinner ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .fakeMutLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih hΑ hal.2 ⟨Α_w, hwf⟩)
  case shrLoan =>
    /- `Forgettable-SharedLoan`'s side condition now also allows the loan's
       lifetime to sit below an element of `Α`; that `LftLe` transports by
       `BC.LftLe.addLive_of_ne`, exactly as the deadness disjunct does. -/
    intro _ inside v v_inner vis ℓ β hv hallow hinner ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    have hne := BC.LftLiveOpt.ne_fresh hfresh hal.1
    refine .shrLoan rfl (fun hvis => ?_) (ih hΑ hal.2 ⟨_, hwf.2⟩)
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (BC.LftDead.addLive_of_ne hfresh hne hdead))
    · exact Or.inr (Or.inr
        ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle⟩)
  case shrBorrow =>
    intro _ inside v ℓ β₀ τ₀ β τ hv _ _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro _ inside v β τ₀ τ hv _ _ _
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
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some (.free α))
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ)
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (Γ.addLive α) Α v τ := by
  have hv := toBC_allLive (hwf.weak hD) hal rfl
  exact BC.Subtype.addLive hD hΑ (Value.WellFormed.toBC hwf)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hv)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτ) hv.toLCv hτ.toLCv h

/-- A fresh lifetime occurs in a BC mutable borrow type only if it occurs in its
    lifetime slot or in one of the two stored types. -/
private theorem BC.Value.not_mem_mutBorrow_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option BC.LftVar} {τ_p τ_c : BC.Value}
    (hfresh : Γ.fresh α) (hβ : BC.LftLiveOpt Γ β)
    (hp : BC.Value.AllValidLifetimes Γ τ_p) (hc : BC.Value.AllValidLifetimes Γ τ_c) :
    α ∉ (BC.Value.mutBorrow β τ_p τ_c).lifetimes := by
  have hne : β ≠ some (.free α) := BC.LftLiveOpt.ne_fresh hfresh hβ
  have hp' := BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hp
  have hc' := BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hc
  have hβ' : α ∉ BC.LftVar.freeLifetimes β := by
    rw [BC.LftVar.mem_freeLifetimes]
    exact fun heq => hne heq
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
  exact ⟨⟨hβ', hp'⟩, hc'⟩

private theorem BC.LftSet.filterLe_addLive_retarget {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option BC.LftVar} {Α : BC.LftSet} (hfresh : Γ.fresh α) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead (Γ.addLive α) β ∨
      ∃ γ ∈ BC.LftSet.filterLe (Γ.addLive α) μ Α, BC.LftLe (Γ.addLive α) β γ := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  have hne := BC.LftLiveOpt.ne_fresh hfresh hv.valid
  have hv' : BC.LftLiveNonempty (Γ.addLive α) β := by
    rcases β with _ | (b | b)
    · exact hv.elim
    · exact BC.LftLive.addLive hv
    · exact hv.elim
  exact Or.inr ⟨β, BC.LftSet.mem_filterLe.mpr ⟨hv', BC.LftLe.addLive_of_ne hfresh hne hle,
    γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hβγ⟩, BC.LftLe.refl rfl⟩

private theorem BC.LftSet.filterLe_ne_fresh {Γ : BC.LftCtx} {α : Lifetime}
    {μ : Option BC.LftVar} {Α : BC.LftSet} (hfresh : Γ.fresh α) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, β ≠ some (.free α) :=
  fun _ hβ => BC.LftLiveOpt.ne_fresh hfresh (BC.LftSet.mem_filterLe.mp hβ).1.valid

/-- Adding a fresh live lifetime preserves the coverage conjunct of the cyclic
    clauses, as for the hidden shared loan's justification. -/
private theorem CyclicCover.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {Α Α_c : BC.LftSet} {allowDead : Bool} (hfresh : Γ.fresh α)
    (hne : ∀ γ ∈ Α_c, γ ≠ some (.free α)) (h : CyclicCover Γ Α Α_c allowDead) :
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
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hal : Value.AllValidLifetimes Γ (.fnPtr f τs τ_fn τ_fn_0))
    (h : Value.WellFormed D Δ Γ Α (.fnPtr f τs τ_fn τ_fn_0) allowDead) :
    Value.WellFormed D Δ (Γ.addLive α) Α (.fnPtr f τs τ_fn τ_fn_0) allowDead := by
  obtain ⟨hτv', hτfn₁, hτfn⟩ := hal
  obtain ⟨hpin, hwfτ, -⟩ := h.fnPtr_pin
  obtain ⟨f_d, hf, -, -, hwτ₁, hwfs, -⟩ := id h
  have hemp : ∀ β ∈ (∅ : BC.LftSet), β ≠ some (.free α) := fun β hβ => absurd hβ (by simp)
  have hlive : ∀ x, BC.LftLive Γ x → BC.LftLive (Γ.addLive α) x :=
    fun _ hx => Finset.mem_insert_of_mem hx
  have hsig : FnPtrSig D Δ (Γ.addLive α) false f_d τs τ_fn_0 := by
    obtain ⟨n, C, τs_fn, τ', hτ, κs, hκ, hκv, hs, hc, hsat⟩ :=
      (h.fnPtr_sig0 hf).exists_valid_args hD hf hwfs hτv' hwfτ hτfn
    have hwsig := (hs.wellFormedRec_iff hD).mpr hwfτ
    have hsat' : (Γ.addLive α).Satisfies (f_d.sig n κs τs).constraints := by
      rw [BC.FunDecl.satisfies_sig_iff] at hsat ⊢
      intro c hc hb
      refine BC.LftLe.addLive_of_ne hfresh ?_ (hsat c hc hb)
      rcases BC.TypeDecl.lftArg_eq_none_or_mem (T_d := f_d.binders) (αs := κs)
          (x := c.shorter) with h0 | hmem
      · rw [h0]
        simp
      · exact BC.LftValidOrBound.ne_fresh hfresh (hκv _ hmem)
    refine ⟨n, C, τs_fn, τ', hτ, κs, hκ, BC.SharedSubtype.addLive hD hwsig
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
        (BC.FunDecl.sig_allValidLifetimes (hD.2 _ _ hf) hκv hτv'))
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτfn)
      (BorrowCheck.BC.Value.AllValidLifetimes.toLCv (BC.FunDecl.sig_allValidLifetimes (hD.2 _ _ hf)
      hκv hτv')) hτfn.toLCv hs, ?_,
      by simpa only [Bool.false_eq_true, if_false] using hsat'⟩
    simp only [Bool.false_eq_true, if_false]
    refine BC.Value.CallableAt.mono (fun κ _ hκ' => ?_) _ hc
    rcases κ with _ | (a | b)
    · exact hκ'
    · exact hlive a hκ'
    · exact hκ'
  have hsig' : FnPtrSig D Δ (Γ.addLive α) allowDead f_d τs τ_fn_0 := by
    cases allowDead with
    | false => exact hsig
    | true => exact hsig.toPermissive
  have hstar := Value.WellFormed.fnPtr_star hf h
  rw [FnPtrStar.ofValid hτv'] at hstar
  refine Value.WellFormed.fnPtr_of_star hf h hsig'
    (fun j τ hj hfg => BC.Forgettable.addLive hD hemp
      (hwfs τ (List.mem_of_getElem? hj)).toRec
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh (hτv' τ (List.mem_of_getElem? hj)))
      (BorrowCheck.BC.Value.AllValidLifetimes.toLCv (hτv' τ (List.mem_of_getElem? hj)))
      hfg) ?_ (BC.SharedSubtype.addLive hD hwfτ
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτfn)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hτfn₁) hτfn.toLCv hτfn₁.toLCv hpin)
  have hτv'' : ∀ τ ∈ τs, τ.AllValidLifetimes (Γ.addLive α) :=
    fun τ hτ => BC.Value.AllValidLifetimes.monoLive hlive (hτv' τ hτ)
  have hfresh' := FnPtrFresh.endDead (Γ := Γ) (Γ' := Γ.addLive α) hD
    (fun _ hc => .assum hc) hτv' hstar.2.2
  rw [fnPtrArgs_endDead_self hτv''] at hfresh'
  rw [FnPtrStar.ofValid hτv'']
  exact FnPtrStar.mono hlive hstar hfresh'

private theorem Value.WellFormed.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hfrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    (hΑ : ∀ β ∈ Α, β ≠ some (.free α))
    (hal : Value.AllValidLifetimes Γ v)
    (h : Value.WellFormed D Δ Γ Α v allowDead) :
    Value.WellFormed D Δ (Γ.addLive α) Α v allowDead := by
  have key : ∀ n (v : Value) (Α : BC.LftSet) (allowDead : Bool), sizeOf v < n →
      (∀ β ∈ Α, β ≠ some (.free α)) →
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
              BC.SharedSubtype.addLive hD h.2.2.2.2
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2)
                hal.2.1.toLCv hal.2.2.toLCv h.2.2.2.1,
              h.2.2.2.2⟩
        | resLoan res ℓ a₀ γ p c vis b₀ b f ts =>
            obtain ⟨hγ, hb, hab, hc, hcp, hpf, hseq, hhidden, hvis, hp, hf, hs⟩ := h
            obtain ⟨hla, hlγ, hlb₀, hlb, hlc, hlp, hlf, hls⟩ := hal
            refine ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlγ) hγ,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb₀) hb,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hla) hab,
              (ih c _ _ (by simp at hsize; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hlc hc).change_alpha (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcp, hpf, subtypeSequence.addLive hD hfresh hΑ hf hlf hls hseq, ?_,
              (fun hv => (((hvis hv).leDead hb).not_live hlb₀).elim), hp, hf, hs⟩
            intro hvis
            obtain ⟨hd, ht, hfc⟩ := hhidden hvis
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlγ) hd,
              HasType.addLive hD hfresh BC.LftSet.empty_ne hc hlc
                hlp ht,
              Forgettable.addLive hD hfresh BC.LftSet.empty_ne hlc hc hfc⟩
        | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
            obtain ⟨ha, hβ, hab, hres, hseq, hcompat, hpin, hp, hf, hs⟩ := h
            obtain ⟨hla₀, hla, hlb₀, hlβ, hlp, hlf₀, hlf, hls⟩ := hal
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hla₀) ha,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlβ) hβ,
              BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hla₀) hab,
              fun hr => BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hla) (hres hr),
              (subtypeSequence.addLive hD hfresh (BC.LftSet.filterLe_ne_fresh hfresh)
                hp hlp hls hseq).retarget_alpha (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcompat,
              BC.Subtype.addLive hD BC.LftSet.empty_ne hf
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hlf)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hlf₀)
                hlf.toLCv hlf₀.toLCv hpin,
              hp, hf, hs⟩
        | cyclicResLoan vis ℓ Α_c b₀ b f ts c =>
            obtain ⟨hb, hhidden, hseq, hc, hforget, hf, hs⟩ := h
            obtain ⟨hlb₀, hlb, hlA, hlc, hlf, hls⟩ := hal
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb₀) hb,
              fun hv => BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hlb)
              (hhidden hv),
              subtypeSequence.addLive hD hfresh hΑ hf hlf hls hseq,
              ih c Α_c _ (by simp at hsize; omega)
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hlA γ hγ)) hlc hc,
              Forgettable.addLive hD hfresh BC.LftSet.empty_ne hlc hc hforget, hf, hs⟩
        | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
            obtain ⟨hβ, hcov, hcompat, hpin, hseq, hf, hp, hs⟩ := h
            exact ⟨BC.LftLe.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) hβ,
              (CyclicCover.addLive hfresh
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.2.1 γ hγ)) hcov).retarget
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hcompat,
              BC.Subtype.addLive hD BC.LftSet.empty_ne hf
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                hal.2.2.2.2.1.toLCv hal.2.2.2.1.toLCv hpin,
              (subtypeSequence.addLive hD hfresh (BC.LftSet.filterLe_ne_fresh hfresh)
                hp hal.2.2.2.2.2.1 hal.2.2.2.2.2.2 hseq).retarget_alpha
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              hf, hp, hs⟩
        | activatedResLoan γ p c β f inner =>
            have hmlLive : BC.Value.AllValidLifetimes Γ (.mutLoan β f) :=
              ⟨(validOrBound_coe _).mpr hal.2.1, hal.2.2.2.2.2⟩
            exact ⟨BC.LftDead.addLive_of_ne hfresh (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
              h.2.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.2.1,
              HasType.addLive hD hfresh hΑ h.2.2.1 hal.2.2.1
                hmlLive h.2.2.2⟩
        | activatedResBorrow γ p β f inner =>
            have hmbLive : BC.Value.AllValidLifetimes Γ (.mutBorrow β f p) :=
              ⟨(validOrBound_coe _).mpr hal.2.1, hal.2.2.2.2, hal.2.2.2.1⟩
            exact ⟨h.1, ih inner Α _ (by simp at hsize; omega) hΑ hal.2.2.1 h.2.1,
              HasType.addLive hD hfresh hΑ h.2.1 hal.2.2.1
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
            exact BC.Subtype.addLive hD hΑ
              (Value.WellFormed.toBC hwfInner)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                (toBC_allLive (hwfInner.weak hD) hal rfl))
              (BC.Value.AllFrozen.not_mem_lifetimes hfresh
                (hfrozen hlookup))
                (BorrowCheck.BC.Value.AllValidLifetimes.toLCv (toBC_allLive (hwfInner.weak hD)
                hal rfl))
              hwfτ.1.1.toLCv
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
                  have hadtLive : α ∉ (BC.Value.adt T lfts τs).lifetimes :=
                    BC.Value.not_mem_adt_lifetimes_of_get
                      (fun β hβ => by
                        simp only [List.bind_eq_flatMap, List.mem_flatMap,
                          List.mem_pure] at hβ
                        obtain ⟨a, ha, rfl⟩ := hβ
                        exact BC.LftLiveOpt.ne_fresh hfresh
                          (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hal.1 a ha))
                      (fun i hi => BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                        (hal.2.1 τs[i] (List.getElem_mem hi)))
                  have hfieldsEq : T_d.fieldTypes n? lfts τs = τf := by
                    simpa only [Option.getD_some] using hτf
                  exact BC.Subtype.addLive hD hΑ
                    (Value.WellFormed.toBC (Values.WellFormed.get hvs k hk))
                    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                      (toBC_allLive ((Values.WellFormed.get hvs k hk).weak hD)
                        (hfieldsLive k hk) rfl))
                    (BC.Value.not_mem_fieldTypes_lifetimes hfieldsEq hadtLive k hk')
                    (BorrowCheck.BC.Value.AllValidLifetimes.toLCv
                      (toBC_allLive ((Values.WellFormed.get hvs k hk).weak hD)
                        (hfieldsLive k hk) rfl))
                    (by
                      subst hfieldsEq
                      refine BorrowCheck.BC.TypeDecl.fieldTypes_LCv hD hd (fun β hβ => ?_)
                        (BC.Values.LCv_iff.mpr fun τ hτ => (hal.2.1 τ hτ).toLCv) k hk'
                      simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_pure] at hβ
                      obtain ⟨a, _, rfl⟩ := hβ
                      cases a with
                      | none => trivial
                      | some a => trivial) hsubk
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
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.1 hal.2.2.1
                hal.2.2.2 h.2.2.1,
              h.2.2.2.1, h.2.2.2.2⟩
        | mutBorrow ℓ α₀ β τ_p_0 τ_p v =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) h.1,
              h.2.1,
              BC.Subtype.addLive hD BC.LftSet.empty_ne h.2.2.2.2
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                hal.2.2.2.1.toLCv hal.2.2.1.toLCv h.2.2.1,
              (ih v _ _ (by simp_all; omega) (BC.LftSet.filterLe_ne_fresh hfresh)
                hal.2.2.2.2 h.2.2.2.1).change_alpha
                  (BC.LftSet.filterLe_addLive_retarget hfresh),
              h.2.2.2.2⟩
        | deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c =>
            exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              h.2.2.1, h.2.2.2.1,
              BC.Subtype.addLive hD BC.LftSet.empty_ne h.2.2.1
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                hal.2.2.1.toLCv hal.2.1.toLCv h.2.2.2.2.1,
              BC.SharedSubtype.addLive hD h.2.2.2.2.2.2
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2)
                hal.2.2.2.1.toLCv hal.2.2.2.2.toLCv h.2.2.2.2.2.1,
              h.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c β τ_f τs =>
            exact ⟨fun hvis => BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) (h.1 hvis),
              CyclicCover.addLive hfresh
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.1 γ hγ)) h.2.1,
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.1 hal.2.2.1
                hal.2.2.2 h.2.2.1,
              h.2.2.2.1, h.2.2.2.2⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              HasType.addLive hD hfresh BC.LftSet.empty_ne h.2.2.2.1 hal.2.2.2.2.2.2
                hal.2.2.2.2.2.1
                h.2.2.1,
              ih v Α_c _ (by simp_all; omega)
                (fun γ hγ => BC.LftLiveOpt.ne_fresh hfresh (hal.2.1 γ hγ)) hal.2.2.2.2.2.2
                h.2.2.2.1,
              h.2.2.2.2.1, h.2.2.2.2.2.1,
              BC.Subtype.addLive hD BC.LftSet.empty_ne h.2.2.2.2.1
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                hal.2.2.2.1.toLCv hal.2.2.1.toLCv h.2.2.2.2.2.2.1,
              BC.SharedSubtype.addLive hD h.2.2.2.2.2.2.2.2
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.2.2.2.1)
                hal.2.2.2.2.1.toLCv hal.2.2.2.2.2.1.toLCv
                h.2.2.2.2.2.2.2.1,
              h.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ β v τ_f τs =>
            have hty := h.2.2.1
            have hτ_v := toBC_allLive (h.1.weak hD) hal.2.2.1 rfl
            have hsub' := BC.Subtype.addLive hD hΑ
              (Value.WellFormed.toBC h.1)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes
                hfresh hτ_v)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes
                hfresh hal.2.2.2.1) hτ_v.toLCv hal.2.2.2.1.toLCv hty
            rw [← BC.LftCtx.addLive_kill (β := some (.free α₀)) hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1)] at hsub'
            exact ⟨ih v Α _ (by simp_all; omega) hΑ hal.2.2.1 h.1,
              BC.LftLe.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              hsub',
              subtypeSequence.addLive hD hfresh hΑ h.2.2.2.2.2.1 hal.2.2.2.1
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
            have hne := BC.LftLiveOpt.ne_fresh hfresh hal.1
            have hsz : sizeOf v < n := by simp_all; omega
            cases vis with
            | true =>
                refine ⟨fun hvis => absurd hvis (by simp), ?_⟩
                refine ih v (insert (BC.LftVar.ofOpt β) Α) _ hsz ?_ hal.2 h.2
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
              BC.SharedSubtype.addLive hD h.2.2.1
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                  hal.2.2.2) hal.2.1.toLCv hal.2.2.2.toLCv h.2.1,
              h.2.2.1, h.2.2.2⟩
        | deadShrBorrow β τ₀ τ =>
            exact ⟨BC.LftDead.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1, h.2.1,
              BC.SharedSubtype.addLive hD h.2.2.2
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2)
                hal.2.1.toLCv hal.2.2.toLCv h.2.2.1,
              h.2.2.2⟩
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
    {Γ : BC.LftCtx} {α : Option BC.LftVar} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α τ) τ') :
    BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  exact .transRule (.mutLoanRight rfl rfl (.refl rfl)) h

/-- Only a dead lifetime can be below a lifetime that is not closed: `Lft-Assum`
    relates free lifetimes only. -/
private theorem BC.LftLe.eq_or_dead_of_not_lc {Γ : BC.LftCtx} {x y : Option BC.LftVar}
    (h : BC.LftLe Γ x y) (hy : ¬ BC.LftVar.LC [] y) : x = y ∨ BC.LftDead Γ x := by
  induction h with
  | refl heq => exact .inl heq
  | assum => exact absurd trivial hy
  | trans _ _ ih₁ ih₂ =>
      rcases ih₂ hy with rfl | hd
      · exact ih₁ hy
      · exact .inr (hd.leDead (by assumption))
  | deadLe hd => exact .inr hd

private theorem BC.LftLe.dead_of_not_lc {Γ : BC.LftCtx} {a : Lifetime} {y : Option BC.LftVar}
    (h : BC.LftLe Γ (some (.free a)) y) (hy : ¬ BC.LftVar.LC [] y) :
    BC.LftDead Γ (some (.free a)) := by
  rcases BC.LftLe.eq_or_dead_of_not_lc h hy with rfl | hd
  · exact absurd trivial hy
  · exact hd

/-- A valid type and its `killOutside` image (which only changes layout
    annotations) are shared subtypes of each other. -/
private theorem BC.SharedSubtype.killOutside_both {Δ : TyVarCtx} {Ξ Γ₀ : BC.LftCtx}
    {τ : BC.Value} (hD : D.WellFormed) (hwf : τ.WellFormedRec D Δ.toBC)
    (hv : BC.Value.AllValidLifetimes Ξ τ) :
    BC.SharedSubtype D Δ.toBC Γ₀ τ (τ.killOutside Ξ) ∧
      BC.SharedSubtype D Δ.toBC Γ₀ (τ.killOutside Ξ) τ := by
  have hkwf := BC.Value.wellFormedRec_killOutside (Γ' := Ξ) hD hwf
  have ht := BorrowCheck.BC.Value.TrivEquivalent.of_killRel (D := D) (Δ := Δ.toBC) τ
    (BC.KillRel.killOutside Ξ τ) hv hwf hkwf
  have hs := ht.subtypeRec hD Δ.toBC Γ₀ ∅ hv.toLCv hwf hkwf
  exact ⟨hs.1.toSharedRec hD hwf, hs.2.toSharedRec hD hkwf⟩

private theorem SharedSubtypeVT.addLiveAux {Δ : TyVarCtx}
    {Γ Γ' Γwf : BC.LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {α : Lifetime} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hfreshΓ : Γ.fresh α) (hfreshΓ' : Γ'.fresh α)
    (hw : v.WellFormed D Δ Γwf Αwf allowDead)
    (hv : Value.AllValidLifetimes Γ' v)
    (hτ : BC.Value.AllValidLifetimes Γ' τ)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ := by
  induction hmeasure : (sizeOf v, sizeOf τ)
      using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
      generalizing Γ Γ' Γwf Αwf allowDead v τ
  rename_i rank ih
  have recurse : ∀ {Γ₀ Γ₁ Γw : BC.LftCtx} {Αw : BC.LftSet} {ad : Bool}
      {w : Value} {σ : BC.Value},
      Γ₀.fresh α → Γ₁.fresh α → w.WellFormed D Δ Γw Αw ad →
      w.AllValidLifetimes Γ₁ → BC.Value.AllValidLifetimes Γ₁ σ →
      SharedSubtypeVT D Δ Γ₀ w σ →
      Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b)
        (sizeOf w, sizeOf σ) (sizeOf v, sizeOf τ) →
      SharedSubtypeVT D Δ (Γ₀.addLive α) w σ := by
    intro Γ₀ Γ₁ Γw Αw ad w σ hf₀ hf₁ hw hl ht hs hlt
    exact ih _ (hmeasure ▸ hlt) hf₀ hf₁ hw hl ht hs rfl
  have hwv := hw.weak hD
  cases h with
  | @resLoanDeadRight Γ₀ v₀ τ₀ p c f a b ht hd hp hf hi =>
      subst ht
      refine .resLoanDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hd) hp hf ?_
      exact recurse hfreshΓ hfreshΓ' hw hv ⟨hτ.2.1, hτ.2.2.2.2⟩ hi (by
        apply Prod.Lex.right
        cases a with
        | none => simp; omega
        | some a => simp; omega)
  | @resBorrowRight Γ₀ v₀ τ₀ p f a b ht hi =>
      subst ht
      refine .resBorrowRight rfl ?_
      exact recurse hfreshΓ hfreshΓ' hw hv ⟨hτ.2.1, hτ.2.2.2, hτ.2.2.1⟩ hi (by
        apply Prod.Lex.right
        cases a with
        | none => simp; omega
        | some a => simp; omega)
  | resLoan he ha hb hp hc hm hs =>
      subst he
      rename_i c p p' c' f view ts res vis ℓ a₀ b₀ γ γ' b β'
      obtain ⟨hwc, hcp, hpf, hwp, hwf, hws⟩ := hwv
      obtain ⟨hla, hlγ, hlb₀, hlb, hlc, hlp, hlf, hls⟩ := hv
      /- Re-anchor the rule's existential witnesses `γ'`, `p'`, `c'`, `β'` on their
         sanitized forms (`SharedSubtypeVT.sanitizeTarget`,
         `SharedSubtype.resLoan_sanitizeWitnesses`): the recursion below needs the
         current view `c'` to be locally closed. -/
      have hviewWf₀ : view.WellFormedRec D Δ.toBC ∧ BC.Compat D f view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hwf, .refl rfl⟩
        · exact hws view hm
      have hviewLv₀ : BC.Value.AllValidLifetimes Γ' view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hlf
        · exact hls view hm
      have hwp'₀ := (BC.Compat.wellFormedRec_iff hD hp).mp hwp
      have hwc'₀ := (BC.Compat.wellFormedRec_iff hD (hc.toCompat hD hw.2.2.2.1)).mp hwc.toBC
      have hτwf₀ := (BC.SharedSubtype.wellFormedRec_iff hD hs).mp
        (BC.Value.WellFormedRec.resLoan_iff.mpr ⟨hp.symm.trans (hcp.symm.trans
            (hc.toCompat hD hw.2.2.2.1)), hp.symm.trans (hpf.trans hviewWf₀.2), hwp'₀, hwc'₀,
          hviewWf₀.1⟩)
      obtain ⟨γ', p', c', β', ha, hb, hp, hc, hs, hc'lc, hγlc, hp'lc, hβlc⟩ :
          ∃ (γ'' : Option BC.LftVar) (p'' c'' : BC.Value) (β'' : Option BC.LftVar),
            BC.LftGe Γ (some (BC.LftVar.free a₀)) γ'' ∧
            BC.LftLe Γ (some (BC.LftVar.free b₀)) β'' ∧ BC.Compat D p p'' ∧
            SharedSubtypeVT D Δ Γ c c'' ∧
            BC.SharedSubtype D Δ.toBC Γ (.resLoan γ'' p'' c'' β'' view) τ ∧ c''.LC [] ∧
            BC.LftVar.LC [] γ'' ∧ p''.LC [] ∧ BC.LftVar.LC [] β'' :=
        ⟨_, _, _, _, by simpa only [BC.LftVar.sanitize_free] using ha.sanitize_nil,
          by simpa only [BC.LftVar.sanitize_free] using hb.sanitize_nil,
          hp.trans (BC.Value.compat_sanitize hD hwp'₀ []),
          hc.sanitizeTarget hD hw.2.2.2.1 hwc'₀ hlc,
          SharedSubtype.resLoan_sanitizeWitnesses hD hs hτwf₀ hviewLv₀.toLCv hτ.toLCv,
          BC.Value.LC_sanitize c' [], BC.LftVar.LC_sanitize [] _, BC.Value.LC_sanitize p' [],
          BC.LftVar.LC_sanitize [] _⟩
      let Ξ := BC.LftCtx.without (Γ.live ∪ Γ'.live) α
      obtain ⟨hctx, hlive⟩ := FreshSupport.twoContexts hfreshΓ hfreshΓ'
      have hview : view.WellFormedRec D Δ.toBC ∧ BC.Compat D f view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hwf, .refl rfl⟩
        · exact hws view hm
      have hviewLive : BC.Value.AllValidLifetimes Γ' view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hlf
        · exact hls view hm
      have hviewLiveΞ : BC.Value.AllValidLifetimes Ξ view :=
        BC.Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hviewLive
      have hτLiveΞ : BC.Value.AllValidLifetimes Ξ τ :=
        BC.Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hτ
      have hcCompat := hc.toCompat hD hw.2.2.2.1
      have hwp' := (BC.Compat.wellFormedRec_iff hD hp).mp hwp
      have hwc' := (BC.Compat.wellFormedRec_iff hD hcCompat).mp hwc.toBC
      have hsyn : BC.Value.WellFormedRec D Δ.toBC (.resLoan γ' p' c' β' view) :=
        BC.Value.WellFormedRec.resLoan_iff.mpr ⟨hp.symm.trans (hcp.symm.trans hcCompat),
          hp.symm.trans (hpf.trans hview.2), hwp', hwc', hview.1⟩
      have hτwf := (BC.SharedSubtype.wellFormedRec_iff hD hs).mp hsyn
      have hs₁ := BC.SharedSubtype.addLive_killRel hD hctx hs hsyn hτwf
        (BC.Value.wellFormedRec_killOutside (Γ' := Ξ) hD hsyn)
        (BC.Value.wellFormedRec_killOutside (Γ' := Ξ) hD hτwf)
        (BC.KillRel.killOutside Ξ _) (BC.KillRel.killOutside Ξ τ)
      simp only [BC.Value.killOutside] at hs₁
      have hview₂ := BC.SharedSubtype.killOutside_both (Γ₀ := Γ.addLive α) hD hview.1
        hviewLiveΞ
      have hτ₂ := BC.SharedSubtype.killOutside_both (Γ₀ := Γ.addLive α) hD hτwf hτLiveΞ
      have hs' := BC.SharedSubtype.transRule (BC.SharedSubtype.transRule
        (BC.SharedSubtype.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
          hview₂.1) hs₁) hτ₂.2
      have hlcΞ : c.AllValidLifetimes Ξ :=
        Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hlc
      have hkc := BC.KillRel.killOutside Ξ c'
      have hcEnd := FrozenForget.killRel_endLifetimesRec hwc'
        (BC.Value.wellFormedRec_killOutside hD hwc') hkc
      have hcNormalized := SharedSubtypeVT.endLifetimesCtxRec hD
        (SharedEndCtx.of_liveSubset hctx.live) hc hwc.bcWellFormed hwc'
        (Value.EndLifetimes.refl_of_valid hwc hlcΞ) hcEnd hlcΞ hc'lc.toLCv
      have hc'v : (c'.killOutside Ξ).AllValidLifetimes Ξ :=
        BC.KillRel.allLive (BC.KillRel.killOutside Ξ c') hc'lc
      have hc' := recurse hfreshΓ hctx.targetFresh hw.2.2.2.1 hlcΞ hc'v hcNormalized
        (by apply Prod.Lex.left; simp; omega)
      have ha₀ : Ξ.killOpt (some (.free a₀)) = some (.free a₀) :=
        BorrowCheck.BC.endLifetime_eq_self (show BC.LftLive Ξ a₀ from hlive hla)
      have hb₀ : Ξ.killOpt (some (.free b₀)) = some (.free b₀) :=
        BorrowCheck.BC.endLifetime_eq_self (show BC.LftLive Ξ b₀ from hlive hlb₀)
      refine .resLoan rfl ?_ ?_ ?_ hc' hm hs'
      · have he : BC.LftLe (Γ.addLive α) (Ξ.killOpt γ') (Ξ.killOpt (some (.free a₀))) :=
          BC.LftLe.addLive_killOpt hctx ha
        rwa [ha₀] at he
      · have he : BC.LftLe (Γ.addLive α) (Ξ.killOpt (some (.free b₀))) (Ξ.killOpt β') :=
          BC.LftLe.addLive_killOpt hctx hb
        rwa [hb₀] at he
      · exact hp.trans ((BC.KillRel.killOutside Ξ p').toCompat hwp'
          (BC.Value.wellFormedRec_killOutside hD hwp'))
  | resBorrow he ha hb hm hf hs =>
      subst he
      rename_i p f₀ f f' view ts res_b ℓ a₀ a b₀ γ' β β'
      let Ξ := BC.LftCtx.without (Γ.live ∪ Γ'.live) α
      obtain ⟨hctx, hlive⟩ := FreshSupport.twoContexts hfreshΓ hfreshΓ'
      have hview : view.WellFormedRec D Δ.toBC ∧ BC.Compat D p view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hwv.2.1, .refl rfl⟩
        · exact hwv.2.2.2.2.2 view hm
      have hviewLive : BC.Value.AllValidLifetimes Γ' view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hv.2.2.2.2.1
        · exact hv.2.2.2.2.2.2.2 view hm
      have hviewLiveΞ : BC.Value.AllValidLifetimes Ξ view :=
        BC.Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hviewLive
      have hτLiveΞ : BC.Value.AllValidLifetimes Ξ τ :=
        BC.Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hτ
      have hpin := hw.2.2.2.2.2.2.1
      have hwf₀ := (hpin.wellFormedRec_iff hD).mp hwv.2.2.1
      /- Re-anchor the rule's existential witnesses `γ'`, `β'`, `f'` on their
         sanitized forms: the transport below compares closed types. -/
      have hτwf₀ : τ.WellFormedRec D Δ.toBC := by
        have hwf' := (hf.wellFormedRec_iff hD).mpr hwf₀
        have hff' : BC.Compat D f f' :=
          BC.Compat.ofShapeRec hwv.2.2.1 hwf' (hpin.toShape.trans hf.toShape.symm)
        exact (BC.SharedSubtype.wellFormedRec_iff hD hs).mp
          (BC.Value.WellFormedRec.resBorrow_iff.mpr
            ⟨hview.2.symm.trans (hwv.1.trans hff'), hview.1, hwf'⟩)
      obtain ⟨γ', β', f', ha, hb, hf, hs, hγlc, hβlc, hf'lc⟩ :
          ∃ (γ'' β'' : Option BC.LftVar) (f'' : BC.Value),
            BC.LftLe Γ (some (BC.LftVar.free a₀)) γ'' ∧
            BC.LftGe Γ (some (BC.LftVar.free b₀)) β'' ∧
            BC.SharedSubtype D Δ.toBC Γ f'' f₀ ∧
            BC.SharedSubtype D Δ.toBC Γ (.resBorrow γ'' view β'' f'') τ ∧
            BC.LftVar.LC [] γ'' ∧ BC.LftVar.LC [] β'' ∧ f''.LC [] :=
        ⟨_, _, _, by simpa only [BC.LftVar.sanitize_free] using ha.sanitize_nil,
          by simpa only [BC.LftVar.sanitize_free] using hb.sanitize_nil,
          BC.SharedSubtype.sanSource hD hf ((hf.wellFormedRec_iff hD).mpr hwf₀)
            hv.2.2.2.2.2.1.toLCv,
          BC.SharedSubtype.sanResBorrow hD hs hτwf₀ hviewLive.toLCv hτ.toLCv,
          BC.LftVar.LC_sanitize [] _, BC.LftVar.LC_sanitize [] _, BC.Value.LC_sanitize f' []⟩
      have hwf' := (hf.wellFormedRec_iff hD).mpr hwf₀
      have hff' : BC.Compat D f f' :=
        BC.Compat.ofShapeRec hwv.2.2.1 hwf' (hpin.toShape.trans hf.toShape.symm)
      have hsyn : BC.Value.WellFormedRec D Δ.toBC (.resBorrow γ' view β' f') :=
        BC.Value.WellFormedRec.resBorrow_iff.mpr
          ⟨hview.2.symm.trans (hwv.1.trans hff'), hview.1, hwf'⟩
      have hτwf := (BC.SharedSubtype.wellFormedRec_iff hD hs).mp hsyn
      have hs₁ := BC.SharedSubtype.addLive_killRel hD hctx hs hsyn hτwf
        (BC.Value.wellFormedRec_killOutside (Γ' := Ξ) hD hsyn)
        (BC.Value.wellFormedRec_killOutside (Γ' := Ξ) hD hτwf)
        (BC.KillRel.killOutside Ξ _) (BC.KillRel.killOutside Ξ τ)
      simp only [BC.Value.killOutside] at hs₁
      have hview₂ := BC.SharedSubtype.killOutside_both (Γ₀ := Γ.addLive α) hD hview.1
        hviewLiveΞ
      have hτ₂ := BC.SharedSubtype.killOutside_both (Γ₀ := Γ.addLive α) hD hτwf hτLiveΞ
      have hs' := BC.SharedSubtype.transRule (BC.SharedSubtype.transRule
        (BC.SharedSubtype.resBorrow rfl rfl (.refl rfl) (.refl rfl) hview₂.1 (.refl rfl))
        hs₁) hτ₂.2
      have ha₀ : Ξ.killOpt (some (.free a₀)) = some (.free a₀) :=
        BorrowCheck.BC.endLifetime_eq_self (show BC.LftLive Ξ a₀ from hlive hv.1)
      have hb₀ : Ξ.killOpt (some (.free b₀)) = some (.free b₀) :=
        BorrowCheck.BC.endLifetime_eq_self (show BC.LftLive Ξ b₀ from hlive hv.2.2.1)
      refine .resBorrow rfl ?_ ?_ hm ?_ hs'
      · have he : BC.LftLe (Γ.addLive α) (Ξ.killOpt (some (.free a₀))) (Ξ.killOpt γ') :=
          BC.LftLe.addLive_killOpt hctx ha
        rwa [ha₀] at he
      · have he : BC.LftLe (Γ.addLive α) (Ξ.killOpt β') (Ξ.killOpt (some (.free b₀))) :=
          BC.LftLe.addLive_killOpt hctx hb
        rwa [hb₀] at he
      · have hf₁ := BC.SharedSubtype.addLive_killRel hD hctx hf hwf' hwf₀
          (BC.Value.wellFormedRec_killOutside hD hwf')
          (BC.Value.wellFormedRec_killOutside hD hwf₀) (BC.KillRel.killOutside Ξ f')
          (BC.KillRel.killOutside Ξ f₀)
        exact BC.SharedSubtype.transRule hf₁ (BC.SharedSubtype.killOutside_both hD hwf₀
          (BC.Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hv.2.2.2.2.2.1)).2
  | cyclicResLoan he hb hm hs =>
      subst he
      rename_i c f view ts vis ℓ Α_c b₀ b β'
      let Ξ := BC.LftCtx.without (Γ.live ∪ Γ'.live) α
      obtain ⟨hctx, hlive⟩ := FreshSupport.twoContexts hfreshΓ hfreshΓ'
      have hview : view.WellFormedRec D Δ.toBC := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hwv.2.1
        · exact (hwv.2.2 view hm).1
      have hviewLive : BC.Value.AllValidLifetimes Γ' view := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hv.2.2.2.2.1
        · exact hv.2.2.2.2.2 view hm
      have hviewLiveΞ : BC.Value.AllValidLifetimes Ξ view :=
        BC.Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hviewLive
      obtain ⟨β', hb, hs, hβlc⟩ :
          ∃ β'' : Option BC.LftVar, BC.LftLe Γ (some (BC.LftVar.free b₀)) β'' ∧
            BC.SharedSubtype D Δ.toBC Γ (.mutLoan β'' view) τ ∧ BC.LftVar.LC [] β'' :=
        ⟨_, by simpa only [BC.LftVar.sanitize_free] using hb.sanitize_nil,
          BC.SharedSubtype.sanMutLoan hD hs hview hviewLive.toLCv hτ.toLCv,
          BC.LftVar.LC_sanitize [] _⟩
      have hsyn : BC.Value.WellFormedRec D Δ.toBC (.mutLoan β' view) :=
        BC.Value.WellFormedRec.mutLoan_iff.mpr hview
      have hτwf := (BC.SharedSubtype.wellFormedRec_iff hD hs).mp hsyn
      have hs₁ := BC.SharedSubtype.addLive_killRel hD hctx hs hsyn hτwf
        (BC.Value.wellFormedRec_killOutside (Γ' := Ξ) hD hsyn)
        (BC.Value.wellFormedRec_killOutside (Γ' := Ξ) hD hτwf)
        (BC.KillRel.killOutside Ξ _) (BC.KillRel.killOutside Ξ τ)
      simp only [BC.Value.killOutside] at hs₁
      have hτ₂ := BC.SharedSubtype.killOutside_both (Γ₀ := Γ.addLive α) hD hτwf
        (BC.Value.AllValidLifetimes.monoLive (fun _ hl => hlive hl) hτ)
      have hs' := BC.SharedSubtype.transRule (BC.SharedSubtype.transRule
        (BC.SharedSubtype.mutLoan rfl rfl (.refl rfl)
          (BC.SharedSubtype.killOutside_both (Γ₀ := Γ.addLive α) hD hview hviewLiveΞ).1)
        hs₁) hτ₂.2
      have hb₀ : Ξ.killOpt (some (.free b₀)) = some (.free b₀) :=
        BorrowCheck.BC.endLifetime_eq_self (show BC.LftLive Ξ b₀ from hlive hv.1)
      have hb' : BC.LftLe (Γ.addLive α) (Ξ.killOpt (some (.free b₀))) (Ξ.killOpt β') :=
        BC.LftLe.addLive_killOpt hctx hb
      rw [hb₀] at hb'
      exact .cyclicResLoan rfl hb' hm hs'
  | cyclicResBorrow he ht hb hm hf hc =>
      subst he; subst ht
      have hview := (List.forall_mem_cons.mpr
        ⟨hwv.2.2.2.2.1, fun _ hm => (hwv.2.2.2.2.2 _ hm).1⟩) _ hm
      have hviewLive := (List.forall_mem_cons (p := fun τ => BC.Value.AllValidLifetimes Γ' τ)).mpr
        ⟨hv.2.2.2.2.2.1, hv.2.2.2.2.2.2⟩ _ hm
      have hwf₀ := (hw.2.2.2.1.wellFormedRec_iff hD).mp hwv.2.1
      have hf' := BC.SharedSubtype.addLive hD ((hf.wellFormedRec_iff hD).mpr hwf₀)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.1)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.1)
        hτ.2.1.toLCv hv.2.2.2.1.toLCv hf
      exact .cyclicResBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hb)
        hm hf' (BC.SharedSubtype.addLive hD hview
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hviewLive)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.2)
          hviewLive.toLCv hτ.2.2.toLCv hc)
  | activatedResLoan he ht hd hp hc hinner =>
      subst he; subst ht
      have hwtype := hwv.1
      simp only [BC.Value.WellFormedRec.resLoan_iff] at hwtype
      exact .activatedResLoan rfl rfl
        (BC.LftDead.addLive_of_ne hfreshΓ (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hd) hp
        (BC.SharedSubtype.addLive hD hwtype.2.2.2.1
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.2.2.1)
          hv.2.2.2.2.1.toLCv hτ.2.2.2.1.toLCv hc)
        (recurse hfreshΓ hfreshΓ' hw.2.2.1 hv.2.2.1
          ⟨hτ.2.1, hτ.2.2.2.2⟩ hinner (by apply Prod.Lex.left; simp; omega))
  | activatedResBorrow he ht hinner =>
      subst he; subst ht
      exact .activatedResBorrow rfl rfl
        (recurse hfreshΓ hfreshΓ' hw.2.1 hv.2.2.1
          ⟨hτ.2.1, hτ.2.2.2, hτ.2.2.1⟩ hinner (by apply Prod.Lex.left; simp; omega))
  | activatedResLoanSkip he hinner =>
      subst he
      exact .activatedResLoanSkip rfl
        (recurse hfreshΓ hfreshΓ' hw.2.2.1 hv.2.2.1 hτ hinner
          (by apply Prod.Lex.left; simp; omega))
  | activatedResBorrowSkip he hinner =>
      subst he
      exact .activatedResBorrowSkip rfl
        (recurse hfreshΓ hfreshΓ' hw.2.1 hv.2.2.1 hτ hinner
          (by apply Prod.Lex.left; simp; omega))
  | lit heq hty hs =>
      exact .lit heq hty
        (BC.SharedSubtype.addLive hD (by simp)
          (by simp [BC.Value.lifetimes]) (by simp [BC.Value.lifetimes])
          (by simp [BC.Value.LCv]) (by simp [BC.Value.LCv]) hs)
  | fnPtr heq hτ' hs =>
      subst heq
      exact .fnPtr rfl hτ' (BC.SharedSubtype.addLive hD hw.fnPtr_pin.2.1
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hv.2.2.toLCv hτ.toLCv hs)
  | symbolicElim heq hty hs =>
      subst heq
      rename_i s vis lv τ_lit
      exact .symbolicElim rfl hty
        (recurse (Γw := Γwf) (Αw := Αwf) (ad := allowDead)
          hfreshΓ hfreshΓ' trivial trivial trivial hs
          (by apply Prod.Lex.left; simp; omega))
  | symbolicSubtype heq hty hs =>
      subst heq
      rename_i s vis lv τ_lit
      exact .symbolicSubtype rfl hty
        (recurse (Γw := Γwf) (Αw := Αwf) (ad := allowDead)
          hfreshΓ hfreshΓ' trivial trivial trivial hs
          (by apply Prod.Lex.left; simp; omega))
  | ifThenElseTrue heq hty hs hi =>
      subst heq; subst hty
      exact .ifThenElseTrue rfl rfl
        (recurse hfreshΓ hfreshΓ' hw.1 hv.1 hτ.1 hs
          (by apply Prod.Lex.left; simp; omega))
        (BC.SharedSubtype.addLive hD hw.2.2.2.2
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2) hv.2.1.toLCv hτ.2.toLCv hi)
  | ifThenElseFalse heq hty hi hs =>
      subst heq; subst hty
      exact .ifThenElseFalse rfl rfl
        (BC.SharedSubtype.addLive hD hw.2.2.2.2
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.1) hv.2.1.toLCv hτ.1.toLCv hi)
        (recurse hfreshΓ hfreshΓ' hw.1 hv.1 hτ.2 hs
          (by apply Prod.Lex.left; simp; omega))
  | var heq hty hcontains => exact .var heq hty hcontains
  | tuple heq hty hlen hcomponents =>
      subst heq
      subst hty
      rename_i vs τs
      refine .tuple rfl rfl hlen ?_
      intro i hi
      have hsmall := Values.getElem_sizeOf_lt vs i hi
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw i hi)
        (Values.AllValidLifetimes.get hv i hi)
        (BC.Values.AllValidLifetimes.get hτ i (by omega)) (hcomponents i hi)
        (by apply Prod.Lex.left; simp; omega)
  | mutBorrow heq hty hle hc hinner =>
      subst heq
      subst hty
      have hwp₀ := (hw.2.2.1.wellFormedRec_iff hD).mp hw.2.2.2.2
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hD ((hc.wellFormedRec_iff hD).mpr hwp₀)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.1)
          hτ.2.1.toLCv hv.2.2.1.toLCv hc)
        (recurse hfreshΓ hfreshΓ' hw.2.2.2.1 hv.2.2.2.2 hτ.2.2 hinner
          (by apply Prod.Lex.left; simp; omega))
  | adt heq hty hd hα hlenτ hcompat hm hfield hlen hfields =>
      subst heq
      subst hty
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         so it needs no transport to the extended context. Each declared
         field type is live because the target's own arguments are. -/
      refine .adt rfl rfl hd hα hlenτ hcompat hm hfield hlen (fun k hk hk' => ?_)
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.1 k hk)
        (hv.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.TypeDecl.fieldTypes_allLive hD hd hτ.1 hτ.2 _
          (by rw [hfield]; exact List.getElem_mem hk')) (hfields k hk hk')
        (by apply Prod.Lex.left; simp; omega)
  | cons heq hty hlenτ hcompat hlen hfields =>
      subst heq
      subst hty
      /- likewise for `SharedSubtype-Cons`: its header premise is the same
         context-free `BC.Compat`. -/
      refine .cons rfl rfl hlenτ hcompat hlen ?_
      intro k hk
      have hsmall := Values.getElem_sizeOf_lt _ k hk
      exact recurse hfreshΓ hfreshΓ' (Values.WellFormed.get hw.2.1 k hk)
        (hv.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
        (BC.Values.AllValidLifetimes.get hτ k (by omega)) (hfields k hk)
        (by apply Prod.Lex.left; simp; omega)
  | deadMutBorrow heq hty hle hp hc =>
      subst heq
      subst hty
      exact .deadMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hD ((hp.wellFormedRec_iff hD).mpr hwv.2.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          hτ.2.1.toLCv hv.2.1.toLCv hp)
        (BC.SharedSubtype.addLive hD hwv.2.2.2.2.2.2
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.2)
          hv.2.2.2.1.toLCv hτ.2.2.toLCv hc)
  | cyclicMutBorrow heq hty hle hp hc =>
      subst heq
      subst hty
      exact .cyclicMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hD
          ((hp.wellFormedRec_iff hD).mpr hwv.2.2.2.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.1)
          hτ.2.1.toLCv hv.2.2.1.toLCv hp)
        (BC.SharedSubtype.addLive hD hwv.2.2.2.2.2.2.2.2
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.2)
          hv.2.2.2.2.1.toLCv hτ.2.2.toLCv hc)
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
          (BC.SharedSubtype.addLive hD hwView
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hview.toLCv hτ.toLCv
            (BC.SharedSubtype.mutLoan_source_inv hshared)))
  | shrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hD hwv.2.1
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2) hv.2.1.toLCv hτ.2.toLCv
          hshared)
  | deadShrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      exact .deadShrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hD hwv.2.2
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2)
          hv.2.1.toLCv hτ.2.toLCv hshared)
  | mutLoan heq hle hmem hshared =>
      subst heq
      rename_i ℓ α₀ β γ τ_f τ_view τs
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.1
        · exact hv.2.2.2 τ_view hmem
      have hwView := (List.forall_mem_cons.mpr
        ⟨hwv.1, fun _ hmem => (hwv.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some (.free α₀) : Option BC.LftVar) ≠ some (.free α) :=
        BC.LftLiveOpt.ne_fresh hfreshΓ' hv.1
      by_cases hγ : γ = some (.free α)
      · obtain ⟨δ, hδ, hdead, hle'⟩ :=
          BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe
            (hγ ▸ hle)
        have hinner :=
          BC.SharedSubtype.mutLoan_source_inv (hγ ▸ hshared)
        have hinner' := BC.SharedSubtype.addLive hD hwView
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hview.toLCv hτ.toLCv hinner
        exact .mutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        by_cases hγLC : BC.LftVar.LC [] γ
        · exact .mutLoan rfl
            (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
            (BC.SharedSubtype.addLive hD (BC.Value.WellFormedRec.mutLoan_iff.mpr hwView) hsource
              (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
              ⟨hγLC, hview.toLCv⟩ hτ.toLCv hshared)
        · /- A non-closed `γ` is only reachable from a dead `α₀`: re-anchor the
             view at `α₀` itself. -/
          have hdead := BC.LftDead.addLive_of_ne hfreshΓ hsourceNe (BC.LftLe.dead_of_not_lc hle hγLC)
          have hinner' := BC.SharedSubtype.addLive hD hwView
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hview.toLCv hτ.toLCv
            (BC.SharedSubtype.mutLoan_source_inv hshared)
          exact .mutLoan rfl (.refl rfl) hmem (.mutLoanDeadLeft rfl rfl hdead hinner')
  | virtualMutLoan heq hle hmem hshared =>
      subst heq
      rename_i α₀ β γ v_inner τ_f τ_view τs
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.2.1
        · exact hv.2.2.2.2 τ_view hmem
      have hwView := (List.forall_mem_cons.mpr
        ⟨hwv.2.2.1, fun _ hmem => (hwv.2.2.2 _ hmem).1⟩) _ hmem
      have hsourceNe : (some (.free α₀) : Option BC.LftVar) ≠ some (.free α) :=
        BC.LftLiveOpt.ne_fresh hfreshΓ' hv.1
      by_cases hγ : γ = some (.free α)
      · obtain ⟨δ, hδ, hdead, hle'⟩ :=
          BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe
            (hγ ▸ hle)
        have hinner :=
          BC.SharedSubtype.mutLoan_source_inv (hγ ▸ hshared)
        have hinner' := BC.SharedSubtype.addLive hD hwView
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hview.toLCv hτ.toLCv hinner
        exact .virtualMutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        by_cases hγLC : BC.LftVar.LC [] γ
        · exact .virtualMutLoan rfl
            (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
            (BC.SharedSubtype.addLive hD (BC.Value.WellFormedRec.mutLoan_iff.mpr hwView) hsource
              (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
              ⟨hγLC, hview.toLCv⟩ hτ.toLCv hshared)
        · /- A non-closed `γ` is only reachable from a dead `α₀`: re-anchor the
             view at `α₀` itself. -/
          have hdead := BC.LftDead.addLive_of_ne hfreshΓ hsourceNe (BC.LftLe.dead_of_not_lc hle hγLC)
          have hinner' := BC.SharedSubtype.addLive hD hwView
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hview.toLCv hτ.toLCv
            (BC.SharedSubtype.mutLoan_source_inv hshared)
          exact .virtualMutLoan rfl (.refl rfl) hmem (.mutLoanDeadLeft rfl rfl hdead hinner')
  | fakeMutLoan heq hty hle hinner =>
      subst heq
      subst hty
      exact .fakeMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hv.1) hle)
        (recurse hfreshΓ hfreshΓ' hw hv.2 hτ.2 hinner
          (by apply Prod.Lex.left; simp; omega))
  | virtualMutLoanSkip heq hinner =>
      subst heq
      exact .virtualMutLoanSkip rfl
        (recurse hfreshΓ hfreshΓ' hw.1 hv.2.2.1 hτ hinner
          (by apply Prod.Lex.left; simp; omega))
  | fakeMutLoanSkip heq hinner =>
      subst heq
      exact .fakeMutLoanSkip rfl
        (recurse hfreshΓ hfreshΓ' hw hv.2 hτ hinner
          (by apply Prod.Lex.left; simp; omega))
  | shrLoan heq hty hinner =>
      subst heq
      subst hty
      exact .shrLoan rfl rfl
        (recurse hfreshΓ hfreshΓ' hw.2 hv.2 hτ.2 hinner
          (by apply Prod.Lex.left; simp; omega))
  | box heq hty hinner =>
      subst heq
      subst hty
      exact .box rfl rfl (recurse hfreshΓ hfreshΓ' hw hv hτ hinner
        (by apply Prod.Lex.left; simp))
  | botBot heq hty hc => exact .botBot heq hty hc
  | botEnter heq hinner =>
      subst heq
      exact .botEnter rfl (recurse hfreshΓ hfreshΓ' hw.2.2.1 hv hτ hinner
        (by apply Prod.Lex.left; simp; omega))
  | bot hty hc => exact .bot hty hc
  | shrLoanLeft heq hinner =>
      subst heq
      exact .shrLoanLeft rfl
        (recurse hfreshΓ hfreshΓ' hw.2 hv.2 hτ hinner
          (by apply Prod.Lex.left; simp; omega))
  | mutLoanRight hty hbody =>
      subst hty
      have hinner := recurse (BC.LftCtx.fresh_kill hfreshΓ)
        hfreshΓ' hw hv hτ.2 hbody (by apply Prod.Lex.right; simp; omega)
      rw [← BC.LftCtx.addLive_kill hfreshΓ
        (BC.LftValidOrBound.ne_fresh hfreshΓ' hτ.1)] at hinner
      exact .mutLoanRight rfl hinner
  | shrLoanRight hty hinner =>
      subst hty
      exact .shrLoanRight rfl
        (recurse hfreshΓ hfreshΓ' hw hv hτ.2 hinner
          (by apply Prod.Lex.right; simp; omega))
private theorem SharedSubtypeVT.addLive {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {α : Lifetime} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwv : v.WellFormed D Δ Γwf Αwf allowDead) (hfresh : Γ.fresh α)
    (hv : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ :=
  SharedSubtypeVT.addLiveAux hD hfresh hfresh hwv hv hτ h

private theorem relatedMutb.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hwp : τ_p.WellFormedRec D Δ.toBC)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hp : BC.Value.AllValidLifetimes Γ τ_p)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (Γ.addLive α) α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, BC.Subtype.addLive hD BC.LftSet.empty_ne hwp
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hp)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hf) hp.toLCv hf.toLCv h.2⟩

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
    exact BC.LftDead.mem hβ

private theorem Env.WellFormedAndLive.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (Γ.addLive α) Ω := by
  have transport : ∀ {a b : BC.Value}, a.WellFormedRec D Δ.toBC →
      BC.Value.AllValidLifetimes Γ a → BC.Value.AllValidLifetimes Γ b →
      BC.Subtype D Δ.toBC Γ ∅ a b → BC.Subtype D Δ.toBC (Γ.addLive α) ∅ a b := by
    intro a b hw ha hb hs
    exact BC.Subtype.addLive h.declsWf BC.LftSet.empty_ne hw
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh ha)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hb) ha.toLCv hb.toLCv hs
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
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan,
      relatedMutb.addLive h.declsWf hfresh hwfb.2.2.2.2
        hall.2.2.1 halb.2.2.2.1 hrel⟩
  · intro π_l vis ℓ Α_c α_l τ_f τs hloan
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    refine ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, ?_⟩
    exact BC.Subtype.addLive h.declsWf BC.LftSet.empty_ne
      (Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf) halb.2.2.2.2.2.2 rfl))
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall.2.2.1)
      (BorrowCheck.BC.Value.AllValidLifetimes.toLCv (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf)
      halb.2.2.2.2.2.2 rfl)) hall.2.2.1.toLCv
      htype
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
    obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, htype⟩ := h.cmbToCml hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    refine ⟨π_l, vis, α_l, τ_f, τs, hloan, ?_⟩
    exact BC.Subtype.addLive h.declsWf BC.LftSet.empty_ne
      (Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf) halb.2.2.2.2.2.2 rfl))
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall.2.2.1)
      (BorrowCheck.BC.Value.AllValidLifetimes.toLCv (toBC_allLive (hwfb.2.2.2.1.weak h.declsWf)
      halb.2.2.2.2.2.2 rfl)) hall.2.2.1.toLCv
      htype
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
      HasType.addLive h.declsWf hfresh BC.LftSet.empty_ne hwl.2.2.2.1 hll.2.2.2.1
        hlb.2.2.2.2.2.1 ht,
      transport hwb.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨π_l, vis, b, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrl hb
    have hll := h.allLive_read hl
    have hlb := h.allLive_read hb
    obtain ⟨_, hwl⟩ := h.toWellFormed.wellFormed_read hl
    obtain ⟨_, hwb⟩ := h.toWellFormed.wellFormed_read hb
    exact ⟨π_l, vis, b, f_l, ts_l, c, hl,
      HasType.addLive h.declsWf hfresh BC.LftSet.empty_ne hwl.2.2.2.1 hll.2.2.2.1
        hlb.2.2.2.2.2.1 ht,
      transport hwb.2.2.2.2.2.1 hlb.2.2.2.2.1 hll.2.2.2.2.1 hf⟩
  · intro π_b ℓ α₀ τ₀ β τ hborrow
    obtain ⟨π_l, vis, γ, v_l, hloan, hle, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_read hborrow
    have hall := h.allLive_read hloan
    have hreadValue := hloan.append (.shrLoan rfl rfl (.base rfl rfl))
    obtain ⟨Α_v, hwValue⟩ := h.toWellFormed.wellFormed_read hreadValue
    have hα₀ : (some (.free α₀) : Option BC.LftVar) ≠ some (.free α) :=
      BC.LftLiveOpt.ne_fresh hfresh halb.1
    exact ⟨π_l, vis, γ, v_l, hloan,
      BC.LftLe.addLive_of_ne hfresh hα₀ hle,
      SharedSubtypeVT.addLive h.declsWf hwValue hfresh hall.2 halb.2.1 hsub⟩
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
    exact BC.Value.AllFrozen.addLive (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono (BC.Ctx.Le.frozenOnly_addLive hfresh)⟩

end BorrowCheck.LLBCA

end
