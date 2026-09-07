module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Place
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.BC.Proofs.EndableSubst

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem BC.LftLe.addLive_aux {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    (β ≠ some α → BC.LftLe (Γ.addLive α) β γ) ∧
    (γ = some α → β ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) β δ) := by
  let PLe := fun a b (_ : BC.LftLe Γ a b) =>
    (a ≠ some α → BC.LftLe (Γ.addLive α) a b) ∧
    (b = some α → a ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) a δ)
  let PDead := fun a (_ : BC.LftDead Γ a) =>
    a ≠ some α → BC.LftDead (Γ.addLive α) a
  have hmain : PLe β γ h :=
    @BC.LftLe.rec Γ PLe PDead
      (fun heq => ⟨fun _ => .refl heq,
        fun hb ha => (ha (heq.trans hb)).elim⟩)
      (fun hmem => ⟨fun _ => .assum hmem,
        fun hb _ => by
          injection hb with hb
          exact ((hfresh.2.2 _ hmem).2 hb).elim⟩)
      (fun {a b c} _ _ ih₀ ih₁ => ⟨fun ha => by
          by_cases hb : b = some α
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₀.2 hb ha
            exact .trans hle (.deadLe hdead)
          · exact .trans (ih₀.1 ha) (ih₁.1 hb),
        fun hc ha => by
          by_cases hb : b = some α
          · exact ih₀.2 hb ha
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₁.2 hc hb
            exact ⟨δ, hδ, hdead, .trans (ih₀.1 ha) hle⟩⟩)
      (fun {a b} _ ihdead => ⟨fun ha => .deadLe (ihdead ha),
        fun _ ha => ⟨_, ha, ihdead ha, .refl rfl⟩⟩)
      (fun hnot ha => .mem (by
        intro hlive
        simp only [BC.LftLive, BC.LftCtx.addLive,
          Set.mem_insert_iff] at hlive
        rcases hlive with heq | hlive
        · exact ha (congrArg some heq)
        · exact hnot hlive))
      (fun _ => .empty)
      (fun {a b} _ _ ihdead ihle ha => by
        by_cases htarget : a = some α
        · obtain ⟨δ, hδ, hdead, hle⟩ :=
            ihle.2 htarget ha
          exact .leDead hdead hle
        · exact .leDead (ihdead htarget) (ihle.1 ha))
      β γ h
  exact hmain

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
  let PLe := fun a b (_ : BC.LftLe Γ a b) =>
    (a ≠ some α → BC.LftLe (Γ.addLive α) a b) ∧
    (b = some α → a ≠ some α →
      ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
        BC.LftLe (Γ.addLive α) a δ)
  let PDead := fun a (_ : BC.LftDead Γ a) =>
    a ≠ some α → BC.LftDead (Γ.addLive α) a
  have hmain : PDead β h :=
    @BC.LftDead.rec Γ PLe PDead
      (fun heq => ⟨fun _ => .refl heq,
        fun hb ha => (ha (heq.trans hb)).elim⟩)
      (fun hmem => ⟨fun _ => .assum hmem,
        fun hb _ => by
          injection hb with hb
          exact ((hfresh.2.2 _ hmem).2 hb).elim⟩)
      (fun {a b c} _ _ ih₀ ih₁ => ⟨fun ha => by
          by_cases hb : b = some α
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₀.2 hb ha
            exact .trans hle (.deadLe hdead)
          · exact .trans (ih₀.1 ha) (ih₁.1 hb),
        fun hc ha => by
          by_cases hb : b = some α
          · exact ih₀.2 hb ha
          · obtain ⟨δ, hδ, hdead, hle⟩ := ih₁.2 hc hb
            exact ⟨δ, hδ, hdead, .trans (ih₀.1 ha) hle⟩⟩)
      (fun {a b} _ ihdead => ⟨fun ha => .deadLe (ihdead ha),
        fun _ ha => ⟨_, ha, ihdead ha, .refl rfl⟩⟩)
      (fun hnot ha => .mem (by
        intro hlive
        simp only [BC.LftLive, BC.LftCtx.addLive,
          Set.mem_insert_iff] at hlive
        rcases hlive with heq | hlive
        · exact ha (congrArg some heq)
        · exact hnot hlive))
      (fun _ => .empty)
      (fun {a b} _ _ ihdead ihle ha => by
        by_cases htarget : a = some α
        · obtain ⟨δ, hδ, hdead, hle⟩ :=
            ihle.2 htarget ha
          exact .leDead hdead hle
        · exact .leDead (ihdead htarget) (ihle.1 ha))
      β h
  exact hmain hβ

/-- Adding a *live* lifetime is a weakening in the **reverse** direction: it
    only ever makes fewer lifetimes dead, and leaves the constraints alone. This
    is what transports the strict mode's "no dead shared loan" condition, which
    is anti-monotone in the context. -/
private theorem BC.Ctx.Le.addLive_rev {Γ : BC.LftCtx} (α : Lifetime) :
    BC.Ctx.Le (Γ.addLive α) Γ :=
  ⟨Set.Subset.rfl,
    fun _ hlive => BC.LftDead.mem (fun hc => hlive (Set.mem_insert_of_mem _ hc))⟩

private theorem BC.LftCtx.fresh_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) :
    (Γ.kill β).fresh α := by
  cases β with
  | none => exact hfresh
  | some β =>
      refine ⟨?_, ?_, ?_⟩
      · exact fun h => hfresh.1 h.1
      · exact fun h => hfresh.2.1 h.1
      · exact hfresh.2.2

private theorem BC.LftCtx.addLive_kill {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hne : β ≠ some α) :
    (Γ.addLive α).kill β = (Γ.kill β).addLive α := by
  cases β with
  | none => rfl
  | some β =>
      cases Γ with
      | mk live frozen constraints =>
          simp only [BC.LftCtx.addLive, BC.LftCtx.kill]
          congr 1
          ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          aesop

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
    {αs : List (Option Lifetime)} {x : Lifetime} :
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
    {α : Lifetime} {T : String} {αs : List (Option Lifetime)}    {τs : List BC.Value}
    (h : α ∉ (BC.Value.adt T αs τs).lifetimes) :
    (∀ β ∈ αs, β ≠ some α) ∧
      ∀ i (hi : i < τs.length), α ∉ τs[i].lifetimes := by
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h
  refine ⟨fun β hβ hβα => ?_, fun i hi hmem => ?_⟩
  · subst hβα
    exact h.1 (by
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨some α, hβ, by simp⟩)
  · exact h.2 (BC.mem_foldl_lifetimes_of_get (acc := ∅) i hi hmem)

/-- If a lifetime occurs in none of the arguments of a folded ADT, it occurs in
    none of the instantiated declared field types either: `Value.substDecl`
    introduces no lifetime of its own (`BC.Value.mem_substDecl_lifetimes`). -/
private theorem BC.Value.not_mem_fieldTypes_lifetimes
    {α : Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs τf : List BC.Value}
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
    {α : Lifetime} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List BC.Value}
    (h : α ∉ (BC.Value.cons T n αs τs υs).lifetimes) :
    (∀ β ∈ αs, β ≠ some α) ∧
      (∀ i (hi : i < τs.length), α ∉ τs[i].lifetimes) ∧
      ∀ k (hk : k < υs.length), α ∉ υs[k].lifetimes := by
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h
  refine ⟨fun β hβ hβα => ?_, fun i hi hmem => ?_, fun k hk hmem => ?_⟩
  · subst hβα
    exact h.1.1 (by
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨some α, hβ, by simp⟩)
  · exact h.1.2 (BC.mem_foldl_lifetimes_of_get (acc := ∅) i hi hmem)
  · exact h.2 (BC.mem_foldl_lifetimes_of_get (acc := ∅) k hk hmem)

private theorem BC.LftComp.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {p : BC.Variance} {β γ : Option Lifetime}
    (hfresh : Γ.fresh α) (hβ : β ≠ some α) (hγ : γ ≠ some α)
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
private def BC.eraseLft (α : Lifetime) (β : Option Lifetime) : Option Lifetime :=
  if β = some α then none else β

private theorem BC.eraseLft_none {α : Lifetime} : BC.eraseLft α none = none := by
  simp [BC.eraseLft]

private theorem BC.eraseLft_eq_self {α : Lifetime} {β : Option Lifetime}
    (hβ : β ≠ some α) : BC.eraseLft α β = β := by
  simp [BC.eraseLft, hβ]

private theorem BC.eraseLft_self {α : Lifetime} :
    BC.eraseLft α (some α) = none := by
  simp [BC.eraseLft]

private theorem BC.LftLe.addLive_erase {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) (BC.eraseLft α β) (BC.eraseLft α γ) := by
  by_cases hβ : β = some α
  · subst hβ
    rw [BC.eraseLft_self]
    exact BC.LftLe.deadLe BC.LftDead.empty
  by_cases hγ : γ = some α
  · subst hγ
    rw [BC.eraseLft_eq_self hβ, BC.eraseLft_self]
    obtain ⟨δ, _, hdead, hle⟩ := BC.LftLe.addLive_to_fresh hfresh hβ h
    exact BC.LftLe.deadLe (BC.LftDead.leDead hdead hle)
  · rw [BC.eraseLft_eq_self hβ, BC.eraseLft_eq_self hγ]
    exact BC.LftLe.addLive_of_ne hfresh hβ h

private theorem BC.LftComp.addLive_erase {Γ : BC.LftCtx}
    {α : Lifetime} {p : BC.Variance} {β γ : Option Lifetime}
    (hfresh : Γ.fresh α) (h : BC.LftComp Γ p β γ) :
    BC.LftComp (Γ.addLive α) p (BC.eraseLft α β) (BC.eraseLft α γ) := by
  cases p with
  | covariant => exact BC.LftLe.addLive_erase hfresh h
  | contravariant => exact BC.LftLe.addLive_erase hfresh h
  | invariant =>
      exact ⟨BC.LftLe.addLive_erase hfresh h.1, BC.LftLe.addLive_erase hfresh h.2⟩

private theorem BC.AdtLftForgettable.addLive {Γ : BC.LftCtx} {α : Lifetime}
    {T : String} {αs : List (Option Lifetime)}
    (hfresh : Γ.fresh α) (hα : ∀ β ∈ αs, β ≠ some α)
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D (Γ.addLive α) T αs := by
  obtain ⟨αs', hlen, hcomp, hcons⟩ := h
  have hmap : ∀ x, (D.lookup T).lftArg (αs'.map (BC.eraseLft α)) x =
      BC.eraseLft α ((D.lookup T).lftArg αs' x) :=
    fun _ => (BC.TypeDecl.lftArg_map (f := BC.eraseLft α) BC.eraseLft_none).symm
  refine ⟨αs'.map (BC.eraseLft α), by simpa only [List.length_map], fun i hi => ?_,
    fun c hc => ?_⟩
  · rw [← BC.eraseLft_eq_self (hα _ (List.getElem_mem hi))]
    simpa only [List.getElem_map] using BC.LftComp.addLive_erase hfresh (hcomp i hi)
  · simpa only [hmap] using BC.LftLe.addLive_erase hfresh (hcons c hc)

private theorem BC.Value.not_mem_flatMap_lifetimes
    {α : Lifetime} {αs : List (Option Lifetime)}
    (h : ∀ β ∈ αs, β ≠ some α) :
    α ∉ (αs.flatMap Option.toList).toFinset := by
  simp only [List.mem_toFinset, List.mem_flatMap, not_exists]
  rintro β ⟨hβ, hmem⟩
  cases β with
  | none => simp at hmem
  | some β =>
      simp only [Option.toList, List.mem_singleton] at hmem
      exact h (some β) hβ (by rw [hmem])

private theorem BC.Value.not_mem_adt_lifetimes_of_get
    {α : Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Value}
    (hα : ∀ β ∈ αs, β ≠ some α)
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
    {α : Lifetime} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs υs : List BC.Value}
    (hα : ∀ β ∈ αs, β ≠ some α)
    (hτ : ∀ i (hi : i < τs.length), α ∉ τs[i].lifetimes)
    (hυ : ∀ k (hk : k < υs.length), α ∉ υs[k].lifetimes) :
    α ∉ (BC.Value.cons T n αs τs υs).lifetimes := by
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
  refine ⟨⟨BC.Value.not_mem_flatMap_lifetimes hα, ?_⟩, ?_⟩
  · apply BC.not_mem_foldl_lifetimes
    · simp
    · intro τ hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact hτ i hi
  · apply BC.not_mem_foldl_lifetimes
    · simp
    · intro υ hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact hυ k hk

private theorem BC.Values.AllValidLifetimes.get {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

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
    α ∉ τ.lifetimes := by
  induction hsize : sizeOf τ using Nat.strong_induction_on
      generalizing τ with
  | h n ih =>
    cases τ with
    | lit => simp [BC.Value.lifetimes]
    | var => simp [BC.Value.lifetimes]
    | tuple τs =>
      exact BC.Value.not_mem_tuple_lifetimes_of_get
        (fun i hi => ih (sizeOf τs[i]) (by
          have hlt := BC.Value.getElem_size_lt τs i hi
          omega) (BC.Values.AllValidLifetimes.get hall i hi) rfl)
    | adt T αs τs =>
      simp only [BC.Value.AllValidLifetimes] at hall
      refine BC.Value.not_mem_adt_lifetimes_of_get (fun β hβ => ?_)
        (fun i hi => ih (sizeOf τs[i]) (by
          have hlt := BC.Value.getElem_size_lt τs i hi
          simp only [BC.Value.adt.sizeOf_spec] at hsize
          simp only [BC.Value.tuple.sizeOf_spec] at hlt
          omega) (BC.Values.AllValidLifetimes.get hall.2 i hi) rfl)
      cases β with
      | none => simp
      | some β =>
          intro heq
          have hlive := hall.1 (some β) hβ
          injection heq with heq
          exact hfresh.1 (heq ▸ hlive)
    | cons T n αs τs υs =>
      simp only [BC.Value.AllValidLifetimes] at hall
      refine BC.Value.not_mem_cons_lifetimes_of_get (fun β hβ => ?_)
        (fun i hi => ih (sizeOf τs[i]) (by
          have hlt := BC.Value.getElem_size_lt τs i hi
          simp only [BC.Value.cons.sizeOf_spec] at hsize
          simp only [BC.Value.tuple.sizeOf_spec] at hlt
          omega) (BC.Values.AllValidLifetimes.get hall.2.1 i hi) rfl)
        (fun k hk => ih (sizeOf υs[k]) (by
          have hlt := BC.Value.getElem_size_lt υs k hk
          simp only [BC.Value.cons.sizeOf_spec] at hsize
          simp only [BC.Value.tuple.sizeOf_spec] at hlt
          omega) (BC.Values.AllValidLifetimes.get hall.2.2 k hk) rfl)
      cases β with
      | none => simp
      | some β =>
          intro heq
          have hlive := hall.1 (some β) hβ
          injection heq with heq
          exact hfresh.1 (heq ▸ hlive)
    | mutBorrow β τ_p τ_c =>
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hmem
        have heq : β = some α := by
          cases β with
          | none => simp at hmem
          | some β =>
              simp at hmem
              exact congrArg some hmem.symm
        cases β with
        | none => simp at heq
        | some β =>
            injection heq with heq
            exact hfresh.1 (heq ▸ hall.1)
      · exact ih (sizeOf τ_p) (by
          simp at hsize ⊢
          omega) hall.2.1 (τ := τ_p) rfl
      · exact ih (sizeOf τ_c) (by
          simp at hsize ⊢
          omega) hall.2.2 (τ := τ_c) rfl
    | shrBorrow β inner =>
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨?_, ih (sizeOf inner) (by
        simp at hsize ⊢
        omega) hall.2 (τ := inner) rfl⟩
      intro hmem
      cases β with
      | none => simp at hmem
      | some β =>
          simp at hmem
          exact hfresh.1 (hmem ▸ hall.1)
    | mutLoan β inner =>
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨?_, ih (sizeOf inner) (by
        simp at hsize ⊢
        omega) hall.2 (τ := inner) rfl⟩
      intro hmem
      cases β with
      | none => simp at hmem
      | some β =>
          simp at hmem
          exact hfresh.1 (hmem ▸ hall.1)
    | shrLoan β inner =>
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or]
      refine ⟨?_, ih (sizeOf inner) (by
        simp at hsize ⊢
        omega) hall.2 (τ := inner) rfl⟩
      intro hmem
      cases β with
      | none => simp at hmem
      | some β =>
          simp at hmem
          exact hfresh.1 (hmem ▸ hall.1)
    | box inner =>
      simpa only [BC.Value.lifetimes] using
        ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) hall (τ := inner) rfl
    | bot => simp [BC.Value.lifetimes]

/-! ### Reviving a lifetime while erasing it from the types

`BC.addLiveBoth` cannot be proved with the types held fixed: `Subtype-Trans`
introduces an intermediate type out of thin air, and nothing forces that
intermediate to avoid the lifetime `α` that is about to be revived. A
derivation of `Γ ⊢ τ₀ ≤ τ₁` with `α`-free endpoints may perfectly well go
through `α` — and every step that did so used `Γ ⊢ dead(α)`, which reviving `α`
destroys.

The repair is the one `KillRel` was built for: prove the statement for types
from which `α` has been *erased*, and let the `Subtype-Trans` case erase its own
intermediate. The public wrappers recover the original statement because
erasure is the identity on `α`-free types.

`BC.LftCtx.without α` is the context that keeps every lifetime but `α` alive,
so its `killOpt` is exactly `BC.eraseLft α` and `BC.KillRel` at that context is
"the same type with `α` erased, up to bottom payloads". -/

/-- The lifetime context in which every lifetime except `α` is live. -/
private def BC.LftCtx.without (α : Lifetime) : BC.LftCtx :=
  { live := {β | β ≠ α}, frozen := ∅, constraints := ∅ }

private theorem BC.LftCtx.live_without {α β : Lifetime} :
    BC.LftLive (BC.LftCtx.without α) β ↔ β ≠ α := Iff.rfl

private theorem BC.LftCtx.killOpt_without (α : Lifetime) (β : Option Lifetime) :
    (BC.LftCtx.without α).killOpt β = BC.eraseLft α β := by
  cases β with
  | none => simp [BC.eraseLft]
  | some β =>
      by_cases h : β = α
      · subst h
        simp [BC.LftCtx.killOpt, BC.eraseLft, BC.LftCtx.live_without]
      · simp [BC.LftCtx.killOpt, BC.eraseLft, BC.LftCtx.live_without, h]

private theorem BC.LftCtx.fresh_without (α : Lifetime) :
    (BC.LftCtx.without α).fresh α :=
  ⟨by simp [BC.LftCtx.without], by simp [BC.LftCtx.without],
    by simp [BC.LftCtx.without]⟩

private theorem BC.LftLiveOpt.without_ne {α : Lifetime} {β : Option Lifetime}
    (h : β ≠ some α) : BC.LftLiveOpt (BC.LftCtx.without α) β := by
  cases β with
  | none => trivial
  | some β => exact BC.LftCtx.live_without.mpr (fun hβ => h (by rw [hβ]))

private theorem BC.LftLiveOpt.without {α : Lifetime} {β : Option Lifetime}
    (h : α ∉ β.toList.toFinset) : BC.LftLiveOpt (BC.LftCtx.without α) β :=
  BC.LftLiveOpt.without_ne (optionalLifetimeSet_not_mem h)

/-- A fresh lifetime is not live, so `Γ` keeps nothing that `without α` drops. -/
private theorem BC.LftCtx.live_of_fresh {Γ : BC.LftCtx} {α : Lifetime}
    (hfresh : Γ.fresh α) :
    ∀ x : Lifetime, BC.LftLive Γ x → BC.LftLive (BC.LftCtx.without α) x :=
  fun _ hx hxα => hfresh.1 (hxα ▸ hx)

/-- A fresh lifetime occurs in no constraint, so dropping it keeps the live set
    of `without α` upward closed along `Γ`'s constraints. -/
private theorem BC.LftCtx.upClosed_without {Γ : BC.LftCtx} {α : Lifetime}
    (hfresh : Γ.fresh α) : BC.LftCtx.UpClosed Γ (BC.LftCtx.without α) :=
  fun _ _ _ hmem => (hfresh.2.2 _ hmem).2

/-- Everything `KillRel (without α)` produces is `α`-free. -/
private theorem BC.KillRel.not_mem_lifetimes {α : Lifetime} {a b : BC.Value}
    (h : BC.KillRel (BC.LftCtx.without α) a b) : α ∉ b.lifetimes :=
  BC.Value.AllValidLifetimes.not_mem_lifetimes (BC.LftCtx.fresh_without α) h.allLive

/-- Conversely, a type that does not mention `α` has all its lifetimes live in
    `without α` — the two notions only differ inside bottoms, which neither
    looks at. -/
private theorem BC.Value.allLive_without {α : Lifetime} :
    ∀ {τ : BC.Value}, α ∉ τ.lifetimes →
      BC.Value.AllValidLifetimes (BC.LftCtx.without α) τ := by
  intro τ
  induction τ using BC.Value.induct with
  | lit _ => intro _; trivial
  | var _ => intro _; trivial
  | bot _ => intro _; trivial
  | box _ ih => intro h; exact ih (by simpa only [BC.Value.lifetimes] using h)
  | tuple τs ih =>
      intro h
      refine BC.Values.AllValidLifetimes.of_forall (fun τ' hτ' => ih τ' hτ' ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
      exact BC.Value.not_mem_lifetimes_get h i hi
  | mutBorrow _ _ _ ihp ihc =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h
      exact ⟨BC.LftLiveOpt.without h.1.1, ihp h.1.2, ihc h.2⟩
  | shrBorrow _ _ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h
      exact ⟨BC.LftLiveOpt.without h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h
      exact ⟨BC.LftLiveOpt.without h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h
      exact ⟨BC.LftLiveOpt.without h.1, ih h.2⟩
  | adt _ _ τs ih =>
      intro h
      obtain ⟨hα, hτ⟩ := BC.Value.not_mem_adt_lifetimes_get h
      refine ⟨fun β hβ => BC.LftLiveOpt.without_ne (hα β hβ), ?_⟩
      refine BC.Values.AllValidLifetimes.of_forall (fun τ' hτ' => ih τ' hτ' ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
      exact hτ i hi
  | cons _ _ _ τs υs ihτ ihυ =>
      intro h
      obtain ⟨hα, hτ, hυ⟩ := BC.Value.not_mem_cons_lifetimes_get h
      refine ⟨fun β hβ => BC.LftLiveOpt.without_ne (hα β hβ), ?_, ?_⟩
      · refine BC.Values.AllValidLifetimes.of_forall (fun τ' hτ' => ihτ τ' hτ' ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ'
        exact hτ i hi
      · refine BC.Values.AllValidLifetimes.of_forall (fun υ' hυ' => ihυ υ' hυ' ?_)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ'
        exact hυ k hk

private theorem BC.LftLe.addLive_killOpt {Γ : BC.LftCtx} {α : Lifetime}
    {β γ : Option Lifetime} (hfresh : Γ.fresh α) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) ((BC.LftCtx.without α).killOpt β)
      ((BC.LftCtx.without α).killOpt γ) := by
  simp only [BC.LftCtx.killOpt_without]
  exact BC.LftLe.addLive_erase hfresh h

private theorem BC.LftDead.addLive_erase {Γ : BC.LftCtx} {α : Lifetime}
    {β : Option Lifetime} (hfresh : Γ.fresh α) (h : BC.LftDead Γ β) :
    BC.LftDead (Γ.addLive α) (BC.eraseLft α β) := by
  by_cases hβ : β = some α
  · subst hβ
    rw [BC.eraseLft_self]
    exact .empty
  · rw [BC.eraseLft_eq_self hβ]
    exact BC.LftDead.addLive_of_ne hfresh hβ h

private theorem BC.LftDead.addLive_killOpt {Γ : BC.LftCtx} {α : Lifetime}
    {β : Option Lifetime} (hfresh : Γ.fresh α) (h : BC.LftDead Γ β) :
    BC.LftDead (Γ.addLive α) ((BC.LftCtx.without α).killOpt β) := by
  simp only [BC.LftCtx.killOpt_without]
  exact BC.LftDead.addLive_erase hfresh h

private theorem BC.LftComp.addLive_killOpt {Γ : BC.LftCtx} {α : Lifetime}
    {p : BC.Variance} {β γ : Option Lifetime}
    (hfresh : Γ.fresh α) (h : BC.LftComp Γ p β γ) :
    BC.LftComp (Γ.addLive α) p ((BC.LftCtx.without α).killOpt β)
      ((BC.LftCtx.without α).killOpt γ) := by
  simp only [BC.LftCtx.killOpt_without]
  exact BC.LftComp.addLive_erase hfresh h

/-- Killing a lifetime that is already fresh is a no-op. -/
private theorem BC.LftCtx.kill_fresh {Γ : BC.LftCtx} {α : Lifetime}
    (hfresh : Γ.fresh α) : Γ.kill (some α) = Γ := by
  obtain ⟨hlive, hfrozen, _⟩ := hfresh
  cases Γ with
  | mk live frozen constraints =>
      simp only [BC.LftCtx.kill, BC.LftCtx.mk.injEq]
      exact ⟨Set.sdiff_singleton_eq_self hlive,
        Set.sdiff_singleton_eq_self hfrozen, trivial⟩

/-- Reviving `α` commutes with killing an erased lifetime: the erased lifetime
    is never `α`, so the two operations are independent, and when the killed
    lifetime *was* `α` both sides do nothing. -/
private theorem BC.LftCtx.addLive_kill_killOpt {Γ : BC.LftCtx} {α : Lifetime}
    (hfresh : Γ.fresh α) (β : Option Lifetime) :
    (Γ.addLive α).kill ((BC.LftCtx.without α).killOpt β) =
      (Γ.kill β).addLive α := by
  rw [BC.LftCtx.killOpt_without]
  by_cases hβ : β = some α
  · subst hβ
    rw [BC.eraseLft_self, BC.LftCtx.kill_fresh hfresh]
    simp only [BC.LftCtx.kill]
  · rw [BC.eraseLft_eq_self hβ]
    exact BC.LftCtx.addLive_kill hβ

private theorem BC.SharedSubtype.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.SharedSubtype D Δ.toBC Γ τ₀ τ₁) :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α) τ₀ τ₁ := by
  induction h using BC.SharedSubtype.rec
    (motive_2 := fun Γ p τ τ' _ =>
      ∀ α : Lifetime, Γ.fresh α → α ∉ τ.lifetimes → α ∉ τ'.lifetimes →
        BC.SharedSubtypeV D Δ.toBC (Γ.addLive α) p τ τ')
    generalizing α with
  | refl heq => exact .refl heq
  | mutBorrow he₀ he₁ hle hc _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1.1) hle)
        hc (ih hfresh h₀.2 h₁.2)
  | shrBorrow he₀ he₁ hle _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hle)
        (ih hfresh h₀.2 h₁.2)
  | mutLoan he₀ he₁ hle _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .mutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hle)
        (ih hfresh h₀.2 h₁.2)
  | shrLoan he₀ he₁ _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀ h₁
      exact .shrLoan rfl rfl
        (ih hfresh h₀.2 h₁.2)
  | box he₀ he₁ _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes] at h₀ h₁
      exact .box rfl rfl (ih hfresh h₀ h₁)
  | tuple he₀ he₁ hlen hcomponents ih =>
      subst_vars
      rename_i τs τs'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi hfresh
          (BC.Value.not_mem_lifetimes_get h₀ i hi)
          (BC.Value.not_mem_lifetimes_get h₁ i (by omega)))
  | bot he₀ he₁ hc =>
      exact .bot he₀ he₁ hc
  | mutBorrowDeadRight he₁ hdead hc =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1.1) hdead) hc
  | shrBorrowDeadRight he₁ hdead hc =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hdead) hc
  | mutLoanDeadLeft he₀ he₁ hdead _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hdead)
        (ih hfresh h₀.2 h₁)
  | shrLoanLeft he₀ he₁ _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₀
      exact .shrLoanLeft rfl rfl (ih hfresh h₀.2 h₁)
  | mutLoanRight he₀ he₁ _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      have hinner := ih (BC.LftCtx.fresh_kill hfresh) h₀ h₁.2
      rw [← BC.LftCtx.addLive_kill
        (optionalLifetimeSet_not_mem h₁.1)] at hinner
      exact .mutLoanRight rfl rfl
        hinner
  | shrLoanRight he₀ he₁ _ ih =>
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union,
        not_or] at h₁
      exact .shrLoanRight rfl rfl
        (ih hfresh h₀ h₁.2)
  | adt he₀ he₁ hlenα hlft hlenτ _ ih =>
      subst_vars
      obtain ⟨hα₀, hτ₀⟩ := BC.Value.not_mem_adt_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁⟩ := BC.Value.not_mem_adt_lifetimes_get h₁
      exact .adt rfl rfl hlenα
        (fun i hi =>
          BC.LftComp.addLive_of_ne hfresh
            (hα₀ _ (List.getElem_mem hi))
            (hα₁ _ (List.getElem_mem (by omega)))
            (hlft i hi))
        hlenτ
        (fun j hj => ih j hj _ hfresh (hτ₀ j hj) (hτ₁ j (by omega)))
  | cons he₀ he₁ _ hlenυ _ ihadt ihυ =>
      subst_vars
      obtain ⟨hα₀, hτ₀, hυ₀⟩ := BC.Value.not_mem_cons_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁, hυ₁⟩ := BC.Value.not_mem_cons_lifetimes_get h₁
      exact .cons rfl rfl
        (ihadt hfresh
          (BC.Value.not_mem_adt_lifetimes_of_get hα₀ hτ₀)
          (BC.Value.not_mem_adt_lifetimes_of_get hα₁ hτ₁))
        hlenυ
        (fun k hk => ihυ k hk hfresh (hυ₀ k hk) (hυ₁ k (by omega)))
  | consAdt he₀ he₁ hadt hn hfields hlenυ hsubs ihadt ihυ =>
      subst he₀; subst he₁
      obtain ⟨hα₀, hτ₀, hυ₀⟩ := BC.Value.not_mem_cons_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁⟩ := BC.Value.not_mem_adt_lifetimes_get h₁
      have hτf := BC.Value.not_mem_fieldTypes_lifetimes hfields h₁
      exact .consAdt rfl rfl
        (ihadt hfresh
          (BC.Value.not_mem_adt_lifetimes_of_get hα₀ hτ₀) h₁) hn
        hfields hlenυ
        (fun k hk => ihυ k hk hfresh (hυ₀ k hk) (hτf k (by omega)))
  | adtStruct he₀ he₁ hone hadt hfields hlenυ hsubs ihadt ihυ =>
      rename_i T αs αs' τs τs' υs τf
      subst he₀; subst he₁
      obtain ⟨hα₀, hτ₀⟩ := BC.Value.not_mem_adt_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁, hυ₁⟩ := BC.Value.not_mem_cons_lifetimes_get h₁
      have hadtTarget : α ∉ (BC.Value.adt T αs' τs').lifetimes :=
        BC.Value.not_mem_adt_lifetimes_of_get hα₁ hτ₁
      have hτf := BC.Value.not_mem_fieldTypes_lifetimes hfields h₀
      exact .adtStruct rfl rfl hone
        (ihadt hfresh h₀ hadtTarget)
        hfields hlenυ
        (fun k hk => ihυ k hk hfresh (hτf k hk) (hυ₁ k (by omega)))
  | covariant _ ih =>
      rename_i αv hfr ha hb
      exact .covariant (ih hfr ha hb)
  | contravariant _ ih =>
      rename_i αv hfr ha hb
      exact .contravariant (ih hfr hb ha)
  | invariant _ _ ih ih' =>
      rename_i αv hfr ha hb
      exact .invariant (ih hfr ha hb) (ih' hfr hb ha)

/-- Nullifying a lifetime never produces `α` itself. -/
private theorem BC.LftCtx.killOpt_without_ne {α : Lifetime}
    (β : Option Lifetime) : (BC.LftCtx.without α).killOpt β ≠ some α := by
  rw [BC.LftCtx.killOpt_without]
  by_cases h : β = some α
  · subst h; simp [BC.eraseLft]
  · rw [BC.eraseLft_eq_self h]; exact h

private theorem BC.AdtLftForgettable.addLive_killOpt {Γ : BC.LftCtx}
    {α : Lifetime} {T : String} {αs : List (Option Lifetime)}
    (hfresh : Γ.fresh α) (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D (Γ.addLive α) T
      (αs.map (BC.LftCtx.without α).killOpt) :=
  BC.AdtLftForgettable.addLive hfresh
    (fun _ hβ => by
      obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hβ
      exact BC.LftCtx.killOpt_without_ne γ)
    (BC.AdtLftForgettable.killOutside (BC.LftCtx.upClosed_without hfresh) h)

/-- The shared-subtyping premise of `Subtype-SharedBorrow`, moved onto the
    erased types and the revived context: erase first at `Γ` — where the
    derivation still lives — then revive, which is legitimate because the
    erased types no longer mention `α`. -/
private theorem BC.SharedSubtype.addLive_killRel {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {a b a' b' : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (h : BC.SharedSubtype D Δ.toBC Γ a b)
    (hwa : a.WellFormed D Δ.toBC) (hwb : b.WellFormed D Δ.toBC)
    (hwa' : a'.WellFormed D Δ.toBC) (hwb' : b'.WellFormed D Δ.toBC)
    (hra : BC.KillRel (BC.LftCtx.without α) a a')
    (hrb : BC.KillRel (BC.LftCtx.without α) b b') :
    BC.SharedSubtype D Δ.toBC (Γ.addLive α) a' b' :=
  BC.SharedSubtype.addLive hfresh (BC.KillRel.not_mem_lifetimes hra)
    (BC.KillRel.not_mem_lifetimes hrb)
    (BC.SharedSubtype.killRel hD h (BC.LftCtx.upClosed_without hfresh)
      (BC.LftCtx.live_of_fresh hfresh) hwa hwb hwa' hwb' hra hrb)

/-! ### The main induction

The three motives are stated over *erased* types: a derivation at `Γ` yields one
at `Γ.addLive α` for any pair of `KillRel (without α)`-images of its endpoints.
That is what makes `Subtype-Trans` go through — its intermediate type is erased
along with everything else, and `KillRel.killOutside` provides the witness.
Everything else is the `killRelCases` analysis of `BC.Proofs.KillLifetimes`
with the lifetime side conditions discharged at `Γ.addLive α` instead of `Γ`;
the two rules whose premise sits at `Γ.kill β` use
`BC.LftCtx.addLive_kill_killOpt`, which holds *on the nose* because the erased
lifetime is never `α`.

`Subtype` and `Forgettable` share an eliminator read off different motives, so
the case analysis is held once in a macro. -/

local syntax "addLiveCases" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| addLiveCases) => `(tactic| (
      case refl =>
          /- The erased images of the *same* value need not be equal: a bottom
             payload may be erased independently on each side. -/
          intro _ _ _ _ he₀ _ a' b' _ _ hwa' hwb' hra hrb
          subst he₀
          exact (BC.KillRel.subtypeDiag _ hwa' hwb' hra hrb).of_empty_alpha
      case transRule =>
          intro _ _ _ _ _ h₀ _ ih₀ ih₁ hfresh a' b' hwa hwb hwa' hwb' hra hrb
          have hwm : _ := (BC.Subtype.wellFormed_compat hD h₀).1.mp hwa
          exact .transRule
            (ih₀ hfresh hwa hwm hwa'
              (BC.Value.wellFormed_killOutside hD hwm) hra (BC.KillRel.killOutside (BC.LftCtx.without α) _))
            (ih₁ hfresh hwm hwb
              (BC.Value.wellFormed_killOutside hD hwm) hwb'
              (BC.KillRel.killOutside (BC.LftCtx.without α) _) hrb)
      case mutBorrow =>
          intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hl₁, hp₁, hc₁⟩ := hra
              obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [BC.Value.WellFormed.mutBorrow_iff] at hwa hwb hwa' hwb'
              have hsp : _ :=
                ihp hfresh hwb.2.1 hwa.2.1 hwb'.2.1 hwa'.2.1 hp₂ hp₁
              have hsc : _ :=
                ihc hfresh hwa.2.2 hwb.2.2 hwa'.2.2 hwb'.2.2 hc₁ hc₂
              rw [Finset.image_empty] at hsp hsc
              exact .mutBorrow rfl rfl (BC.LftLe.addLive_killOpt hfresh hlft)
                hsp hsc
      case shrBorrow =>
          intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .shrBorrow _ _, .shrBorrow _ _ =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hl₁, h₁⟩ := hra
              obtain ⟨hl₂, h₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [BC.Value.WellFormed.shrBorrow_iff] at hwa hwb hwa' hwb'
              exact .shrBorrow rfl rfl (BC.LftLe.addLive_killOpt hfresh hlft)
                (BC.SharedSubtype.addLive_killRel hD hfresh hss hwa hwb hwa' hwb' h₁ h₂)
      case mutLoan =>
          intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .mutLoan _ _, .mutLoan _ _ =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hl₁, h₁⟩ := hra
              obtain ⟨hl₂, h₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [BC.Value.WellFormed.mutLoan_iff] at hwa hwb hwa' hwb'
              exact .mutLoan rfl rfl (BC.LftLe.addLive_killOpt hfresh hlft)
                (ih hfresh hwa hwb hwa' hwb' h₁ h₂)
      case shrLoan =>
          intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .shrLoan _ _, .shrLoan _ _ =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hl₁, h₁⟩ := hra
              obtain ⟨hl₂, h₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwb hwa' hwb'
              have hin : _ := ih hfresh hwa hwb hwa' hwb' h₁ h₂
              rw [Finset.image_insert] at hin
              exact .shrLoan rfl rfl (BC.LftLe.addLive_killOpt hfresh hlft) hin
      case shrLoanSubsumed =>
          /- `Subtype-SharedLoan-Subsumed` peels a shared loan off the *source*
             only, so the target side is untouched and the enclosing index
             element `β` moves to its erased image, which is still in the
             erased index. -/
          intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a' with
          | .shrLoan _ _ =>
              simp only [BC.KillRel] at hra
              obtain ⟨hl, h₁⟩ := hra
              subst hl
              rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwa'
              exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
                (BC.LftLe.addLive_killOpt hfresh hlft)
                (ih hfresh hwa hwb hwa' hwb' h₁ hrb)
      case box =>
          intro _ _ _ _ _ _ he₀ he₁ _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .box _, .box _ =>
              simp only [BC.KillRel] at hra hrb
              rw [BC.Value.WellFormed.box_iff] at hwa hwb hwa' hwb'
              exact .box rfl rfl (ih hfresh hwa hwb hwa' hwb' hra hrb)
      case tuple =>
          intro _ _ _ _ τs τs' he₀ he₁ hlen _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .tuple σs, .tuple σs' =>
              simp only [BC.KillRel] at hra hrb
              rw [BC.Value.WellFormed.tuple_iff] at hwa hwb hwa' hwb'
              have hl₁ := hra.length
              have hl₂ := hrb.length
              refine .tuple rfl rfl (by omega) ?_
              intro i hi
              have hi₀ : i < τs.length := by omega
              have hi₁ : i < τs'.length := by omega
              have hi' : i < σs'.length := by omega
              exact ih i hi₀ hfresh
                (hwa _ (List.getElem_mem hi₀)) (hwb _ (List.getElem_mem hi₁))
                (hwa' _ (List.getElem_mem hi)) (hwb' _ (List.getElem_mem hi'))
                (hra.get i hi₀ hi) (hrb.get i hi₁ hi')
      case bot =>
          intro _ _ _ _ _ _ he₀ he₁ _ hcp ihf hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .bot _ =>
              simp only [BC.KillRel] at hrb
              rw [BC.Value.WellFormed.bot_iff] at hwb hwb'
              exact .bot rfl rfl (ihf hfresh hwa hwa' hra)
                (BC.Compat.trans (BC.Compat.ofShape hwb' hwb hrb.symm)
                  (BC.Compat.trans hcp (BC.KillRel.toCompat hwa hwa' hra)))
      case mutBorrowDeadRight =>
          intro _ _ _ _ _ _ _ he₁ hdead _ hpc hc ihf hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₁
          match b' with
          | .mutBorrow _ _ _ =>
              have hrb' := hrb
              simp only [BC.KillRel] at hrb'
              obtain ⟨hl, hp, hc'⟩ := hrb'
              subst hl
              have hwbi := hwb
              have hwbi' := hwb'
              rw [BC.Value.WellFormed.mutBorrow_iff] at hwbi hwbi'
              exact .mutBorrowDeadRight rfl (BC.LftDead.addLive_killOpt hfresh hdead)
                (ihf hfresh hwa hwa' hra)
                (BC.Compat.killRel hwbi.2.1 hwbi.2.2 hwbi'.2.1 hwbi'.2.2 hp hc' hpc)
                (BC.Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
      case shrBorrowDeadRight =>
          intro _ _ _ _ _ _ he₁ hdead _ hc ihf hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₁
          match b' with
          | .shrBorrow _ _ =>
              have hrb' := hrb
              simp only [BC.KillRel] at hrb'
              obtain ⟨hl, _⟩ := hrb'
              subst hl
              exact .shrBorrowDeadRight rfl (BC.LftDead.addLive_killOpt hfresh hdead)
                (ihf hfresh hwa hwa' hra)
                (BC.Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
      case mutLoanDeadLeft =>
          intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a' with
          | .mutLoan _ _ =>
              simp only [BC.KillRel] at hra
              obtain ⟨hl, h₁⟩ := hra
              subst hl
              rw [BC.Value.WellFormed.mutLoan_iff] at hwa hwa'
              exact .mutLoanDeadLeft rfl rfl (BC.LftDead.addLive_killOpt hfresh hdead)
                (ih hfresh hwa hwb hwa' hwb' h₁ hrb)
      case shrLoanDeadLeft =>
          intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a' with
          | .shrLoan _ _ =>
              simp only [BC.KillRel] at hra
              obtain ⟨hl, h₁⟩ := hra
              subst hl
              rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwa'
              exact .shrLoanDeadLeft rfl rfl (BC.LftDead.addLive_killOpt hfresh hdead)
                (ih hfresh hwa hwb hwa' hwb' h₁ hrb)
      case mutLoanRight =>
          intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih ihf hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .mutLoan _ _ =>
              simp only [BC.KillRel] at hrb
              obtain ⟨hl, h₁⟩ := hrb
              subst hl
              rw [BC.Value.WellFormed.mutLoan_iff] at hwb hwb'
              refine .mutLoanRight rfl rfl ?_ (ihf hfresh hwa hwa' hra)
              rw [BC.LftCtx.addLive_kill_killOpt hfresh]
              exact ih (BC.LftCtx.fresh_kill hfresh) hwa hwb hwa' hwb' hra h₁
      case mutLoanSame =>
          intro _ _ _ _ _ _ _ he₀ he₁ _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .mutLoan _ _ =>
              simp only [BC.KillRel] at hrb
              obtain ⟨_, h₁⟩ := hrb
              rw [BC.Value.WellFormed.mutLoan_iff] at hwb hwb'
              exact .mutLoanSame rfl rfl (ih hfresh hwa hwb hwa' hwb' hra h₁)
      case shrLoanRight =>
          intro _ _ _ _ _ _ _ he₀ he₁ _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .shrLoan _ _ =>
              simp only [BC.KillRel] at hrb
              obtain ⟨hl, h₁⟩ := hrb
              subst hl
              rw [BC.Value.WellFormed.shrLoan_iff] at hwb hwb'
              have hin : _ := ih hfresh hwa hwb hwa' hwb' hra h₁
              rw [Finset.image_insert] at hin
              exact .shrLoanRight rfl rfl hin
      case adt =>
          intro _ _ _ _ _ αs αs' τs τs' he₀ he₁ hlenα hα _ _ ih hfresh a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .adt _ _ σs, .adt _ _ σs' =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hT₁, hα₁, hs₁⟩ := hra
              obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
              subst hT₁; subst hT₂; subst hα₁; subst hα₂
              rw [BC.Value.WellFormed.adt_iff] at hwa hwb hwa' hwb'
              have hl₁ := hs₁.length
              have hl₂ := hs₂.length
              refine .adt rfl rfl (by simp only [List.length_map]; exact hlenα) ?_
                (by omega) ?_
              · intro i hi
                simp only [List.length_map] at hi
                simp only [List.getElem_map]
                exact BC.LftComp.addLive_killOpt hfresh (hα i hi)
              · intro j hj
                have hj₀ : j < τs.length := by omega
                have hj₁ : j < τs'.length := by omega
                have hj' : j < σs'.length := by omega
                exact ih j hj₀ hfresh
                  (hwa.2 _ (List.getElem_mem hj₀)) (hwb.2 _ (List.getElem_mem hj₁))
                  (hwa'.2 _ (List.getElem_mem hj)) (hwb'.2 _ (List.getElem_mem hj'))
                  (hs₁.get j hj₀ hj) (hs₂.get j hj₁ hj')
      case cons =>
          intro _ _ _ _ _ _ _ _ _ _ υs υs' he₀ he₁ _ _ _ ihadt ihυ hfresh
            a' b' hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .cons _ _ _ σs ωs, .cons _ _ _ σs' ωs' =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
              obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
              subst hT₁; subst hT₂; subst hn₁; subst hn₂; subst hα₁; subst hα₂
              rw [BC.Value.WellFormed.cons_iff] at hwa hwb hwa' hwb'
              have hm₁ := hu₁.length
              have hm₂ := hu₂.length
              refine .cons rfl rfl
                (ihadt hfresh hwa.1 hwb.1 hwa'.1 hwb'.1
                  (BC.KillRel.adtHeader hs₁) (BC.KillRel.adtHeader hs₂))
                (by omega) ?_
              intro k hk
              have hk₀ : k < υs.length := by omega
              have hk₁ : k < υs'.length := by omega
              have hk' : k < ωs'.length := by omega
              exact ihυ k hk₀ hfresh
                (hwa.2.2 _ (List.getElem_mem hk₀)) (hwb.2.2 _ (List.getElem_mem hk₁))
                (hwa'.2.2 _ (List.getElem_mem hk)) (hwb'.2.2 _ (List.getElem_mem hk'))
                (hu₁.get k hk₀ hk) (hu₂.get k hk₁ hk')
      case consAdt =>
          intro _ _ _ _ T n _ αs' _ τs' υs _ he₀ he₁ _ hn hf _ _ ihadt ihυ
            hfresh a' b' hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁; subst hf
          match a', b' with
          | .cons _ _ _ σs ωs, .adt _ _ σs' =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
              obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
              subst hT₁; subst hT₂; subst hn₁; subst hα₁; subst hα₂
              rw [BC.Value.WellFormed.cons_iff] at hwa hwa'
              have hfr : BC.KillRels (BC.LftCtx.without α) ((D.lookup T).fieldTypes n αs' τs')
                  ((D.lookup T).fieldTypes n (αs'.map (BC.LftCtx.without α).killOpt) σs') :=
                BC.KillRels.fieldTypes hs₂
              have hm₁ := hu₁.length
              have hmf := hfr.length
              refine .consAdt rfl rfl
                (ihadt hfresh hwa.1 hwb hwa'.1 hwb'
                  (BC.KillRel.adtHeader hs₁) (BC.KillRel.adtHeader hs₂))
                hn rfl (by omega) ?_
              intro k hk
              have hk₀ : k < υs.length := by omega
              have hkf : k < ((D.lookup T).fieldTypes n αs' τs').length := by omega
              have hkf' : k < ((D.lookup T).fieldTypes n
                  (αs'.map (BC.LftCtx.without α).killOpt) σs').length := by omega
              exact ihυ k hk₀ hfresh
                (hwa.2.2 _ (List.getElem_mem hk₀))
                (BC.TypeDecl.fieldTypes_wellFormed hD hwb k hkf)
                (hwa'.2.2 _ (List.getElem_mem hk))
                (BC.TypeDecl.fieldTypes_wellFormed hD hwb' k hkf')
                (hu₁.get k hk₀ hk) (hfr.get k hkf hkf')
      case adtStruct =>
          intro _ _ _ _ T αs _ τs _ υs _ he₀ he₁ hone _ hf _ _ ihadt ihυ
            hfresh a' b' hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁; subst hf
          match a', b' with
          | .adt _ _ σs, .cons _ _ _ σs' ωs =>
              simp only [BC.KillRel] at hra hrb
              obtain ⟨hT₁, hα₁, hs₁⟩ := hra
              obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
              subst hT₁; subst hT₂; subst hn₂; subst hα₁; subst hα₂
              rw [BC.Value.WellFormed.cons_iff] at hwb hwb'
              have hfr : BC.KillRels (BC.LftCtx.without α) ((D.lookup T).fieldTypes 0 αs τs)
                  ((D.lookup T).fieldTypes 0 (αs.map (BC.LftCtx.without α).killOpt) σs) :=
                BC.KillRels.fieldTypes hs₁
              have hm₂ := hu₂.length
              have hmf := hfr.length
              refine .adtStruct rfl rfl hone
                (ihadt hfresh hwa hwb.1 hwa' hwb'.1
                  (BC.KillRel.adtHeader hs₁) (BC.KillRel.adtHeader hs₂))
                rfl (by omega) ?_
              intro k hk
              have hkf : k < ((D.lookup T).fieldTypes 0 αs τs).length := by omega
              have hk₀ : k < υs.length := by omega
              have hk' : k < ωs.length := by omega
              exact ihυ k hkf hfresh
                (BC.TypeDecl.fieldTypes_wellFormed hD hwa k hkf)
                (hwb.2.2 _ (List.getElem_mem hk₀))
                (BC.TypeDecl.fieldTypes_wellFormed hD hwa' k hk)
                (hwb'.2.2 _ (List.getElem_mem hk'))
                (hfr.get k hkf hk) (hu₂.get k hk₀ hk')
      case covariant =>
          intro _ _ _ _ ih hfresh σ σ' hwa hwb hwa' hwb' hra hrb
          exact .covariant (ih hfresh hwa hwb hwa' hwb' hra hrb)
      case contravariant =>
          intro _ _ _ _ ih hfresh σ σ' hwa hwb hwa' hwb' hra hrb
          exact .contravariant (ih hfresh hwb hwa hwb' hwa' hrb hra)
      case invariant =>
          intro _ _ _ _ _ ih₀ ih₁ hfresh σ σ' hwa hwb hwa' hwb' hra hrb
          exact .invariant (ih₀ hfresh hwa hwb hwa' hwb' hra hrb)
            (ih₁ hfresh hwb hwa hwb' hwa' hrb hra)
      case fVar =>
          intro _ _ _ _ _ _ he hforget himp _ σ _ _ hr
          subst he
          match σ with
          | .var _ =>
              simp only [BC.KillRel] at hr
              subst hr
              exact .var rfl hforget himp
      case fBox =>
          intro _ _ _ _ _ he _ ih hfresh σ hw hw' hr
          subst he
          match σ with
          | .box _ =>
              simp only [BC.KillRel] at hr
              rw [BC.Value.WellFormed.box_iff] at hw hw'
              exact .box rfl (ih hfresh hw hw' hr)
      case fTuple =>
          intro _ _ _ _ τs he _ ih hfresh σ hw hw' hr
          subst he
          match σ with
          | .tuple σs =>
              simp only [BC.KillRel] at hr
              rw [BC.Value.WellFormed.tuple_iff] at hw hw'
              have hl := hr.length
              refine .tuple rfl ?_
              intro i hi
              have hi₀ : i < τs.length := by omega
              exact ih i hi₀ hfresh
                (hw _ (List.getElem_mem hi₀)) (hw' _ (List.getElem_mem hi))
                (hr.get i hi₀ hi)
      case fLit =>
          intro _ _ _ _ _ he _ σ _ _ hr
          subst he
          match σ with
          | .lit _ =>
              simp only [BC.KillRel] at hr
              subst hr
              exact .lit rfl
      case fMutBorrow =>
          intro _ _ _ _ _ _ _ he _ _ ihs ihf hfresh σ hw hw' hr
          subst he
          match σ with
          | .mutBorrow _ _ _ =>
              simp only [BC.KillRel] at hr
              obtain ⟨hl, hp, hc⟩ := hr
              subst hl
              rw [BC.Value.WellFormed.mutBorrow_iff] at hw hw'
              have hf : _ := ihf hfresh hw.2.2 hw'.2.2 hc
              rw [Finset.image_empty] at hf
              refine .mutBorrow rfl ?_ hf
              rw [BC.LftCtx.addLive_kill_killOpt hfresh]
              have hs : _ := ihs (BC.LftCtx.fresh_kill hfresh)
                hw.2.2 hw.2.1 hw'.2.2 hw'.2.1 hc hp
              rwa [Finset.image_empty] at hs
      case fShrBorrow =>
          intro _ _ _ _ _ _ he _ σ _ _ hr
          subst he
          match σ with
          | .shrBorrow _ _ => exact .shrBorrow rfl
      case fMutLoan =>
          intro _ _ _ _ _ _ he _ hor ih hfresh σ hw hw' hr
          subst he
          match σ with
          | .mutLoan _ _ =>
              simp only [BC.KillRel] at hr
              obtain ⟨hl, h₁⟩ := hr
              subst hl
              rw [BC.Value.WellFormed.mutLoan_iff] at hw hw'
              exact .mutLoan rfl (ih hfresh hw hw' h₁)
                (hor.imp id (BC.LftDead.addLive_killOpt hfresh))
      case fShrLoan =>
          intro _ _ _ _ _ _ he _ hor ih hfresh σ hw hw' hr
          subst he
          match σ with
          | .shrLoan _ _ =>
              simp only [BC.KillRel] at hr
              obtain ⟨hl, h₁⟩ := hr
              subst hl
              rw [BC.Value.WellFormed.shrLoan_iff] at hw hw'
              refine .shrLoan rfl (ih hfresh hw hw' h₁) ?_
              rcases hor with hins | hdead | ⟨γ, hγ, hle⟩
              · exact Or.inl hins
              · exact Or.inr (Or.inl (BC.LftDead.addLive_killOpt hfresh hdead))
              · exact Or.inr (Or.inr
                  ⟨(BC.LftCtx.without α).killOpt γ,
                    Finset.mem_image_of_mem _ hγ,
                    BC.LftLe.addLive_killOpt hfresh hle⟩)
      case fAdt =>
          intro _ _ _ _ _ _ _ τs he hlenα hlenτ hforget himp hlft _ ih
            hfresh σ hw hw' hr
          subst he
          match σ with
          | .adt _ _ σs =>
              simp only [BC.KillRel] at hr
              obtain ⟨hT, hα, hs⟩ := hr
              subst hT; subst hα
              rw [BC.Value.WellFormed.adt_iff] at hw hw'
              have hl := hs.length
              refine .adt rfl (by simp only [List.length_map]; exact hlenα)
                (by omega) hforget himp
                (BC.AdtLftForgettable.addLive_killOpt hfresh hlft) ?_
              intro j hj inside_j hcv
              have hj₀ : j < τs.length := by omega
              have hfj : _ := ih j hj₀ inside_j hcv hfresh
                (hw.2 _ (List.getElem_mem hj₀)) (hw'.2 _ (List.getElem_mem hj))
                (hs.get j hj₀ hj)
              rwa [Finset.image_empty] at hfj
      case fCons =>
          intro _ _ _ _ _ _ _ _ υs he hlenα hlenτ hn _ _ ih hfresh σ hw hw' hr
          subst he
          match σ with
          | .cons _ _ _ σs ωs =>
              simp only [BC.KillRel] at hr
              obtain ⟨hT, hnn, hα, hs, hu⟩ := hr
              subst hT; subst hnn; subst hα
              rw [BC.Value.WellFormed.cons_iff] at hw hw'
              have hl := hs.length
              have hm := hu.length
              refine .cons rfl (by simp only [List.length_map]; exact hlenα)
                (by omega) hn (by omega) ?_
              intro k hk
              have hk₀ : k < υs.length := by omega
              exact ih k hk₀ hfresh
                (hw.2.2 _ (List.getElem_mem hk₀)) (hw'.2.2 _ (List.getElem_mem hk))
                (hu.get k hk₀ hk)
      case fStruct =>
          intro _ _ _ _ T αs τs _ he hlenα hlenτ hone hf _ ih hfresh σ hw hw' hr
          subst he; subst hf
          match σ with
          | .adt _ _ σs =>
              simp only [BC.KillRel] at hr
              obtain ⟨hT, hα, hs⟩ := hr
              subst hT; subst hα
              have hfr : BC.KillRels (BC.LftCtx.without α) ((D.lookup T).fieldTypes 0 αs τs)
                  ((D.lookup T).fieldTypes 0 (αs.map (BC.LftCtx.without α).killOpt) σs) :=
                BC.KillRels.fieldTypes hs
              have hl := hs.length
              have hmf := hfr.length
              refine .struct rfl (by simp only [List.length_map]; exact hlenα)
                (by omega) hone rfl ?_
              intro k hk
              have hkf : k < ((D.lookup T).fieldTypes 0 αs τs).length := by omega
              exact ih k hkf hfresh
                (BC.TypeDecl.fieldTypes_wellFormed hD hw k hkf)
                (BC.TypeDecl.fieldTypes_wellFormed hD hw' k hk)
                (hfr.get k hkf hk)
      case fBot =>
          intro _ _ _ _ _ he _ σ _ _ hr
          subst he
          match σ with
          | .bot _ => exact .bot rfl))

end

set_option maxHeartbeats 1000000 in
/-- **Reviving a fresh lifetime preserves subtyping, on the erased types.**

    A derivation may go through `α` even when its endpoints do not mention it —
    through `Subtype-Trans`'s intermediate, or through a `Lft-Dead` premise on
    `α` itself. Erasing `α` from every type removes both: what was justified by
    `Γ ⊢ dead(α)` is justified by `Lft-Empty-Dead` after erasure. -/
private theorem BC.addLiveBoth {Δ : TyVarCtx} {Γ : BC.LftCtx} {α : Lifetime}
    {Α : BC.LftSet} {a b : BC.Value}
    (hD : D.WellFormed) (h : BC.Subtype D Δ.toBC Γ Α a b) :
    Γ.fresh α → ∀ {a' b' : BC.Value},
      a.WellFormed D Δ.toBC → b.WellFormed D Δ.toBC →
      a'.WellFormed D Δ.toBC → b'.WellFormed D Δ.toBC →
      BC.KillRel (BC.LftCtx.without α) a a' →
      BC.KillRel (BC.LftCtx.without α) b b' →
      BC.Subtype D Δ.toBC (Γ.addLive α)
        (Α.image (BC.LftCtx.without α).killOpt) a' b' := by
  refine BC.Subtype.rec (t := h)
    (motive_1 := fun Γ Α a b _ =>
      Γ.fresh α → ∀ {a' b' : BC.Value},
        a.WellFormed D Δ.toBC → b.WellFormed D Δ.toBC →
        a'.WellFormed D Δ.toBC → b'.WellFormed D Δ.toBC →
        BC.KillRel (BC.LftCtx.without α) a a' →
        BC.KillRel (BC.LftCtx.without α) b b' →
        BC.Subtype D Δ.toBC (Γ.addLive α)
          (Α.image (BC.LftCtx.without α).killOpt) a' b')
    (motive_2 := fun Γ q τ τ' _ =>
      Γ.fresh α → ∀ {σ σ' : BC.Value},
        τ.WellFormed D Δ.toBC → τ'.WellFormed D Δ.toBC →
        σ.WellFormed D Δ.toBC → σ'.WellFormed D Δ.toBC →
        BC.KillRel (BC.LftCtx.without α) τ σ →
        BC.KillRel (BC.LftCtx.without α) τ' σ' →
        BC.SubtypeV D Δ.toBC (Γ.addLive α) q σ σ')
    (motive_3 := fun Γ Α inside τ _ =>
      Γ.fresh α → ∀ {σ : BC.Value},
        τ.WellFormed D Δ.toBC → σ.WellFormed D Δ.toBC →
        BC.KillRel (BC.LftCtx.without α) τ σ →
        BC.Forgettable D Δ.toBC (Γ.addLive α)
          (Α.image (BC.LftCtx.without α).killOpt) inside σ)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot

  addLiveCases

set_option maxHeartbeats 1000000 in
/-- **Reviving a fresh lifetime preserves forgettability, on the erased type.**
    The same induction, read off the third motive. -/
private theorem BC.forgettableAddLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed) (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Γ.fresh α → ∀ {σ : BC.Value},
      τ.WellFormed D Δ.toBC → σ.WellFormed D Δ.toBC →
      BC.KillRel (BC.LftCtx.without α) τ σ →
      BC.Forgettable D Δ.toBC (Γ.addLive α)
        (Α.image (BC.LftCtx.without α).killOpt) inside σ := by
  refine BC.Forgettable.rec (t := h)
    (motive_1 := fun Γ Α a b _ =>
      Γ.fresh α → ∀ {a' b' : BC.Value},
        a.WellFormed D Δ.toBC → b.WellFormed D Δ.toBC →
        a'.WellFormed D Δ.toBC → b'.WellFormed D Δ.toBC →
        BC.KillRel (BC.LftCtx.without α) a a' →
        BC.KillRel (BC.LftCtx.without α) b b' →
        BC.Subtype D Δ.toBC (Γ.addLive α)
          (Α.image (BC.LftCtx.without α).killOpt) a' b')
    (motive_2 := fun Γ q τ τ' _ =>
      Γ.fresh α → ∀ {σ σ' : BC.Value},
        τ.WellFormed D Δ.toBC → τ'.WellFormed D Δ.toBC →
        σ.WellFormed D Δ.toBC → σ'.WellFormed D Δ.toBC →
        BC.KillRel (BC.LftCtx.without α) τ σ →
        BC.KillRel (BC.LftCtx.without α) τ' σ' →
        BC.SubtypeV D Δ.toBC (Γ.addLive α) q σ σ')
    (motive_3 := fun Γ Α inside τ _ =>
      Γ.fresh α → ∀ {σ : BC.Value},
        τ.WellFormed D Δ.toBC → σ.WellFormed D Δ.toBC →
        BC.KillRel (BC.LftCtx.without α) τ σ →
        BC.Forgettable D Δ.toBC (Γ.addLive α)
          (Α.image (BC.LftCtx.without α).killOpt) inside σ)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot

  addLiveCases

/-! ### The public statements

Erasure is the identity on an `α`-free type, so the wrappers keep the shape the
callers expect. -/

/-- A type that mentions no `α` is related to itself by `KillRel (without α)`. -/
private theorem BC.KillRel.self_of_not_mem {α : Lifetime} {τ : BC.Value}
    (h : α ∉ τ.lifetimes) :
    BC.KillRel (BC.LftCtx.without α) τ τ :=
  BC.KillRel.of_allLive (BC.Value.allLive_without h)

/-- An index that never mentions `α` is unchanged by erasing `α`. This is what
    lets the two wrappers below keep the index they were given: the callers
    only ever carry indices built from lifetimes live in `Γ`, and `α` is fresh
    for `Γ`. -/
private theorem BC.image_killOpt_without {α : Lifetime} {Α : BC.LftSet}
    (hΑ : ∀ β ∈ Α, β ≠ some α) :
    Α.image (BC.LftCtx.without α).killOpt = Α := by
  have hpoint : ∀ β ∈ Α, (BC.LftCtx.without α).killOpt β = β := by
    intro β hβ
    rw [BC.LftCtx.killOpt_without]
    exact BC.eraseLft_eq_self (hΑ β hβ)
  ext β
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [hpoint γ hγ]
    exact hγ
  · intro hβ
    exact ⟨β, hβ, hpoint β hβ⟩

/-- The empty index trivially mentions no `α`. -/
private theorem BC.LftSet.empty_ne {α : Lifetime} :
    ∀ β ∈ (∅ : BC.LftSet), β ≠ some α := by
  intro β hβ
  exact absurd hβ (Finset.notMem_empty β)

private theorem BC.Subtype.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw₀ : τ₀.WellFormed D Δ.toBC)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.Subtype D Δ.toBC Γ Α τ₀ τ₁) :
    BC.Subtype D Δ.toBC (Γ.addLive α) Α τ₀ τ₁ :=
  have hw₁ : τ₁.WellFormed D Δ.toBC := (BC.Subtype.wellFormed_iff hD h).mp hw₀
  BC.image_killOpt_without hΑ ▸
    BC.addLiveBoth hD h hfresh hw₀ hw₁ hw₀ hw₁
      (BC.KillRel.self_of_not_mem h₀) (BC.KillRel.self_of_not_mem h₁)

private theorem BC.Forgettable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hw : τ.WellFormed D Δ.toBC) (hτ : α ∉ τ.lifetimes)
    (h : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    BC.Forgettable D Δ.toBC (Γ.addLive α) Α inside τ :=
  BC.image_killOpt_without hΑ ▸
    BC.forgettableAddLive hD h hfresh hw hw (BC.KillRel.self_of_not_mem hτ)




private theorem BC.Value.AllValidLifetimes.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (hall : BC.Value.AllValidLifetimes Γ τ) :
    BC.Value.AllValidLifetimes (Γ.addLive α) τ := by
  induction hsize : sizeOf τ using Nat.strong_induction_on
      generalizing τ with
  | h n ih =>
    cases τ with
    | lit => trivial
    | var => trivial
    | tuple τs =>
      exact BC.Values.AllValidLifetimes.of_get (fun i hi =>
        ih (sizeOf τs[i]) (by
          have hlt := BC.Value.getElem_size_lt τs i hi
          omega) (BC.Values.AllValidLifetimes.get hall i hi) rfl)
    | adt T αs τs =>
      refine ⟨fun β hβ => ?_, BC.Values.AllValidLifetimes.of_get (fun i hi => ?_)⟩
      · cases β with
        | none => trivial
        | some β => exact Set.mem_insert_of_mem α (hall.1 _ hβ)
      · refine ih (sizeOf τs[i]) ?_ (BC.Values.AllValidLifetimes.get hall.2 i hi) rfl
        have hlt := BC.Values.getElem_sizeOf_lt τs i hi
        simp only [BC.Value.adt.sizeOf_spec] at hsize
        omega
    | cons T n αs τs υs =>
      refine ⟨fun β hβ => ?_, BC.Values.AllValidLifetimes.of_get (fun i hi => ?_),
        BC.Values.AllValidLifetimes.of_get (fun i hi => ?_)⟩
      · cases β with
        | none => trivial
        | some β => exact Set.mem_insert_of_mem α (hall.1 _ hβ)
      · refine ih (sizeOf τs[i]) ?_ (BC.Values.AllValidLifetimes.get hall.2.1 i hi) rfl
        have hlt := BC.Values.getElem_sizeOf_lt τs i hi
        simp only [BC.Value.cons.sizeOf_spec] at hsize
        omega
      · refine ih (sizeOf υs[i]) ?_ (BC.Values.AllValidLifetimes.get hall.2.2 i hi) rfl
        have hlt := BC.Values.getElem_sizeOf_lt υs i hi
        simp only [BC.Value.cons.sizeOf_spec] at hsize
        omega
    | mutBorrow β τ_p τ_c =>
      refine ⟨?_, ?_, ?_⟩
      · cases β with
        | none => trivial
        | some β =>
            exact Set.mem_insert_of_mem α hall.1
      · exact ih (sizeOf τ_p) (by
          simp at hsize ⊢
          omega) hall.2.1 (τ := τ_p) rfl
      · exact ih (sizeOf τ_c) (by
          simp at hsize ⊢
          omega) hall.2.2 (τ := τ_c) rfl
    | shrBorrow β inner =>
      refine ⟨?_, ih (sizeOf inner) (by
        simp at hsize ⊢
        omega) hall.2 (τ := inner) rfl⟩
      cases β with
      | none => trivial
      | some β =>
          exact Set.mem_insert_of_mem α hall.1
    | mutLoan β inner =>
      refine ⟨?_, ih (sizeOf inner) (by
        simp at hsize ⊢
        omega) hall.2 (τ := inner) rfl⟩
      cases β with
      | none => trivial
      | some β =>
          exact Set.mem_insert_of_mem α hall.1
    | shrLoan β inner =>
      refine ⟨?_, ih (sizeOf inner) (by
        simp at hsize ⊢
        omega) hall.2 (τ := inner) rfl⟩
      cases β with
      | none => trivial
      | some β =>
          exact Set.mem_insert_of_mem α hall.1
    | box inner =>
      exact ih (sizeOf inner) (by
        simp at hsize ⊢
        omega) hall (τ := inner) rfl
    | bot => trivial

private theorem BC.Value.AllFrozen.not_mem_lifetimes
    {Γ : BC.LftCtx} {α : Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (hall : τ.AllFrozen Γ) :
    α ∉ τ.lifetimes := by
  have hopt : ∀ {β : Option Lifetime},
      BC.LftFrozenOpt Γ β → α ∉ β.toList.toFinset := by
    intro β hβ
    cases β with
    | none => simp
    | some β =>
        simp only [BC.LftFrozenOpt] at hβ
        intro hmem
        have heq : α = β := by simpa using hmem
        exact hfresh.2.1 (heq ▸ hβ)
  induction τ using BC.Value.induct with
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
      cases β with
      | none => simp
      | some β =>
          intro heq
          injection heq with heq
          have := hall.1 (some β) hβ
          simp only [BC.LftFrozenOpt] at this
          exact hfresh.2.1 (heq ▸ this)
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hall
      refine BC.Value.not_mem_cons_lifetimes_of_get (fun β hβ => ?_)
        (fun i hi => ihτ τs[i] (List.getElem_mem hi)
          (hall.2.1 τs[i] (List.getElem_mem hi)))
        (fun k hk => ihυ υs[k] (List.getElem_mem hk)
          (hall.2.2 υs[k] (List.getElem_mem hk)))
      cases β with
      | none => simp
      | some β =>
          intro heq
          injection heq with heq
          have := hall.1 (some β) hβ
          simp only [BC.LftFrozenOpt] at this
          exact hfresh.2.1 (heq ▸ this)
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

private theorem BC.Value.AllFrozen.addLive
    {Γ : BC.LftCtx} {α : Lifetime} {τ : BC.Value}
    (hall : τ.AllFrozen Γ) : τ.AllFrozen (Γ.addLive α) := by
  induction τ using BC.Value.induct with
  | lit => simp only [BC.Value.AllFrozen]
  | var => simp only [BC.Value.AllFrozen]
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      intro τ hτ
      exact ihs τ hτ (hall τ hτ)
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, fun τ hτ => ihs τ hτ (hall.2 τ hτ)⟩
  | cons T n αs τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hall ⊢
      exact ⟨hall.1, fun τ hτ => ihτ τ hτ (hall.2.1 τ hτ),
        fun υ hυ => ihυ υ hυ (hall.2.2 υ hυ)⟩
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

private theorem BC.LftLe.addLive_fresh_left {Γ : BC.LftCtx}
    {α β : Lifetime} (hfresh : Γ.fresh α)
    (h : BC.LftLe (Γ.addLive α) α β) :
    β = α := by
  have key : ∀ {δ ε : Lifetime},
      BC.LftLe (Γ.addLive α) δ ε → δ = α → ε = α := by
    intro δ ε hδε hδα
    let PLe := fun a b
        (_ : BC.LftLe (Γ.addLive α) a b) =>
      ∀ δ, a = some δ → δ = α → b = some α
    let PDead := fun a
        (_ : BC.LftDead (Γ.addLive α) a) =>
      ∀ δ, a = some δ → δ = α → False
    have hmain : PLe (some δ) (some ε) hδε :=
      @BC.LftLe.rec (Γ.addLive α) PLe PDead
      (fun heq δ ha hδα => by simp [← heq, ha, hδα])
      (fun {x y} hmem δ ha hδα => by
        injection ha with ha
        subst δ
        subst x
        exact ((hfresh.2.2 _ hmem).1 rfl).elim)
      (fun {a b c} _ _ ih₀ ih₁ δ ha hδα => by
        have hb := ih₀ δ ha hδα
        exact ih₁ α hb rfl)
      (fun {a b} _ ihdead δ ha hδα =>
        (ihdead δ ha hδα).elim)
      (fun {x} hnot δ ha hδα => by
        injection ha with ha
        subst δ
        subst x
        exact hnot (Set.mem_insert_iff.mpr (Or.inl rfl)))
      (fun δ ha => by simp at ha)
      (fun {a b} _ _ ihdead ihle δ ha hδα =>
        (ihdead α (ihle δ ha hδα) rfl).elim)
      (some δ) (some ε) hδε
    exact Option.some.inj (hmain δ rfl hδα)
  exact key h rfl

private theorem LftCtxWellFormed.addLive {Γ : BC.LftCtx}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : LftCtxWellFormed Γ) :
    LftCtxWellFormed (Γ.addLive α) := by
  constructor
  · intro β hβ
    exact Set.mem_insert_of_mem α (h.1 hβ)
  · intro β γ hβ hle
    rcases Set.mem_insert_iff.mp hβ with rfl | hβ
    · have heq := BC.LftLe.addLive_fresh_left hfresh hle
      subst γ
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    · let Alive : Option Lifetime → Prop
        | none => False
        | some δ => BC.LftLive Γ δ
      let PLe := fun a b (_ : BC.LftLe (Γ.addLive α) a b) =>
        Alive a → Alive b
      let PDead := fun a (_ : BC.LftDead (Γ.addLive α) a) =>
        Alive a → False
      have hmain : PLe (some β) (some γ) hle :=
        @BC.LftLe.rec (Γ.addLive α) PLe PDead
        (fun heq ha => by simpa [← heq] using ha)
        (fun hmem ha => h.2 _ _ ha (.assum hmem))
        (fun _ _ ih₀ ih₁ ha => ih₁ (ih₀ ha))
        (fun _ ihdead ha => (ihdead ha).elim)
        (fun hnot ha => hnot
          (Set.mem_insert_of_mem α ha))
        (fun ha => ha)
        (fun _ _ ihdead ihle ha => ihdead (ihle ha))
        (some β) (some γ) hle
      exact Set.mem_insert_of_mem α (hmain hβ)

private theorem BC.LftLive.addLive {Γ : BC.LftCtx}
    {α β : Lifetime} (h : BC.LftLive Γ β) :
    BC.LftLive (Γ.addLive α) β :=
  Set.mem_insert_of_mem α h

private theorem BC.LftLiveOpt.ne_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime}
    (hfresh : Γ.fresh α) (h : BC.LftLiveOpt Γ β) :
    β ≠ some α := by
  cases β with
  | none => simp
  | some β =>
      intro heq
      injection heq with heq
      exact hfresh.1 (heq ▸ h)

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
            refine ⟨fun β hβ => hopt β (h.1 β hβ),
              fun τ hτ => BC.Value.AllValidLifetimes.addLive (h.2.1 τ hτ),
              Values.AllValidLifetimes.of_get (fun i hi => ?_)⟩
            refine ih vs[i] ?_ (Values.AllValidLifetimes.get h.2.2 i hi)
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
        | mutLoan ℓ α₀ β τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.addLive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ β τ_p v =>
            refine ⟨BC.LftLive.addLive h.1, ?_,
              BC.Value.AllValidLifetimes.addLive h.2.2.1,
              ih v (by simp_all; omega) h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.1
        | deadMutBorrow β τ_p τ_c inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2.1,
                  BC.Value.AllValidLifetimes.addLive h.2.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
            | some v =>
                refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2.1,
                  BC.Value.AllValidLifetimes.addLive h.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
        | cyclicMutLoan vis ℓ β τ_f τs =>
            refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2.1,
              fun τ hτ => BC.Value.AllValidLifetimes.addLive (h.2.2 τ hτ)⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2.1,
              BC.Value.AllValidLifetimes.addLive h.2.2.1,
              ih v (by simp_all; omega) h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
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
        | shrBorrow ℓ P α₀ τ₀ β τ =>
            refine ⟨BC.LftLive.addLive h.1,
              BC.Value.AllValidLifetimes.addLive h.2.1, ?_,
              BC.Value.AllValidLifetimes.addLive h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.2.1
        | deadShrBorrow β τ inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
            | some v =>
                refine ⟨?_, BC.Value.AllValidLifetimes.addLive h.2.1,
                  ih v (by simp_all; omega) h.2.2⟩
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
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv hP hallow (ih hk)
  | derefMutBorrowDerefCapa hv hP heq hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP heq
        (BC.LftLe.addLive_of_ne hfresh (by
          simpa [Capa.NoLifetime, heq] using hk) hle)
        (ih hk)
  | derefShrBorrow hv hread hPk hallow _ ih =>
      refine .derefShrBorrow hv hread hPk ?_ (ih hk)
      rcases hallow with himmut | ⟨β, heq, hle⟩
      · exact Or.inl himmut
      · exact Or.inr ⟨β, heq,
          BC.LftLe.addLive_of_ne hfresh (by
            simpa [Capa.NoLifetime, heq] using hk) hle⟩
  | enterDeadMutBorrow hv hallow _ ih =>
      exact .enterDeadMutBorrow hv hallow (ih hk)
  | enterDeadShrBorrow hv hallow _ ih =>
      exact .enterDeadShrBorrow hv hallow (ih hk)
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
  | base _ heq =>
      subst heq
      exact hv
  | derefBox heq _ _ ih =>
      subst heq
      exact ih hv
  | derefMutBorrow heq _ _ _ ih =>
      subst heq
      exact ih hv.2.2.2
  | derefMutBorrowDerefCapa heq _ _ _ _ ih =>
      subst heq
      exact ih hv.2.2.2
  | derefShrBorrow heq hread _ _ _ ih =>
      subst heq
      have hl := henv hread
      exact ih hl.2
  | enterDeadMutBorrow heq _ _ ih =>
      subst heq
      exact ih hv.2.2.2
  | enterDeadShrBorrow heq _ _ ih =>
      subst heq
      exact ih hv.2.2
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
      exact ih (henv hread).2.2.2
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
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.AllValidLifetimes] at hv
      have hv_i := Values.AllValidLifetimes.get hv.2.2 _ hi
      rw [hget] at hv_i
      exact ih hv_i

private theorem subtypeSequence.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : τ_f.WellFormed D Δ.toBC)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ (Γ.addLive α) Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.addLive hD hfresh hΑ hwf
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hf)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
          (hs τ (by simp))) h.1,
        ih ((BC.Subtype.wellFormed_iff hD h.1).mp hwf) (hs τ (by simp))
          (fun τ' hτ' => hs τ' (by simp [hτ'])) h.2⟩

/-- The last future type of a mutable loan is well-formed when the base and the
    sequence are. -/
private theorem BC.Value.WellFormed.latestFuture {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (latestFuture τ_f τs).WellFormed D Δ.toBC := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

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
     inside the motive: `Forgettable-SharedLoan` keeps `Α` while
     `Value.WellFormed` grows it. -/
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      (∀ β ∈ Α, β ≠ some α) →
      Value.AllValidLifetimes Γ v →
      (∃ Α_w : BC.LftSet, Value.WellFormed D Δ Γ Α_w v allowDead) →
      Forgettable D Δ (Γ.addLive α) Α inside v)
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
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case lit =>
    intro _ inside v lv hv _ _ _
    exact .lit hv
  case var =>
    intro _ inside inside' v v_inner name hv hconstraint hmono _ _ _
    exact .var hv hconstraint hmono
  case tuple =>
    intro _ inside v vs hv hcomponents ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    exact .tuple rfl (fun i hi =>
      ih i hi hΑ (Values.AllValidLifetimes.get hal i hi)
        ⟨Α_w, Values.WellFormed.get hwf i hi⟩)
  case adt =>
    intro _ inside v T n? m cns αs τs vs
      hv hlenα hlenτ hidx hm hlenvs hclause hfields ih hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.AllValidLifetimes] at hal
    simp only [Value.WellFormed] at hwf
    have hall : BC.Value.AllValidLifetimes Γ (.adt T αs τs) :=
      ⟨hal.1, BC.Values.AllValidLifetimes.of_forall hal.2.1⟩
    exact .adt rfl hlenα hlenτ hidx hm hlenvs
      (fun hc => BC.Forgettable.addLive hD hfresh hΑ hwf.2.2
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) (hclause hc))
      (fun k hk =>
        ih k hk hΑ (Values.AllValidLifetimes.get hal.2.2 k hk)
          ⟨Α_w, Values.WellFormed.get hwf.2.1 k hk⟩)
  case mutBorrow =>
    intro _ inside v v_c ℓ β₀ β τ_p τ_c hv hto hsub
      hinner ih _ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hτ_c : BC.Value.AllValidLifetimes Γ τ_c :=
      toBC_allLive hal.2.2.2 hto
    have hwτ_c : BC.Value.WellFormed D Δ.toBC τ_c :=
      hto.toBC_eq ▸ Value.WellFormed.toBC hwf.2.2.1
    have hsub' := BC.Subtype.addLive hD
      (BC.LftCtx.fresh_kill hfresh) BC.LftSet.empty_ne hwτ_c
      (BC.Value.AllValidLifetimes.not_mem_lifetimes
        hfresh hτ_c)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes
        hfresh hal.2.2.1) hsub
    rw [← BC.LftCtx.addLive_kill
      (BC.LftLiveOpt.ne_fresh hfresh hal.2.1)] at hsub'
    exact .mutBorrow rfl hto hsub'
      (ih BC.LftSet.empty_ne hal.2.2.2 ⟨∅, hwf.2.2.1⟩)
  case deadMutBorrow =>
    intro _ inside v β τ_p τ_c v_inner hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    cases v_inner with
    | none =>
        simp only [Value.WellFormed] at hwf
        have hall : BC.Value.AllValidLifetimes Γ (.mutBorrow β τ_p τ_c) :=
          ⟨hal.1, hal.2.1, hal.2.2⟩
        have hwb : BC.Value.WellFormed D Δ.toBC (.mutBorrow β τ_p τ_c) :=
          BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hwf.1, hwf.2.2.1, hwf.2.2.2⟩
        exact .deadMutBorrow rfl
          (BC.Forgettable.addLive hD hfresh hΑ hwb
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hforget)
    | some w =>
        simp only [Value.WellFormed] at hwf
        have hall : BC.Value.AllValidLifetimes Γ (.mutBorrow β τ_p τ_c) :=
          ⟨hal.1, hal.2.1, hal.2.2.1⟩
        have hwb : BC.Value.WellFormed D Δ.toBC (.mutBorrow β τ_p τ_c) :=
          BC.Value.WellFormed.mutBorrow_iff.mpr
            ⟨hwf.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        exact .deadMutBorrow rfl
          (BC.Forgettable.addLive hD hfresh hΑ hwb
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hforget)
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
      (BC.Forgettable.addLive hD hfresh hΑ
        (BC.Value.WellFormed.mutLoan_iff.mpr
          (BC.Value.WellFormed.latestFuture hwf.2.2.2.1 hwf.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hforget)
  case cyclicMutLoan =>
    /- Mirrors `Forgettable-MutableLoan`; a cyclic loan's lifetime is optional,
       so the BC image is `mut_loan β (latest τ_f τs)` with `β : Option`. -/
    intro _ inside v vis ℓ β τ_f τs hv hforget hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    have hlatest : BC.Value.AllValidLifetimes Γ (latestFuture τ_f τs) :=
      BC.Value.AllValidLifetimes.latestFuture hal.2.1 hal.2.2
    have hall :
        BC.Value.AllValidLifetimes Γ (.mutLoan β (latestFuture τ_f τs)) :=
      ⟨hal.1, hlatest⟩
    exact .cyclicMutLoan rfl
      (BC.Forgettable.addLive hD hfresh hΑ
        (BC.Value.WellFormed.mutLoan_iff.mpr
          (BC.Value.WellFormed.latestFuture hwf.2.2.1 hwf.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hforget)
  case cyclicMutBorrow =>
    /- Both obligations are directly on the stored types, so no `ToBC` premise
       has to be transported. -/
    intro _ inside v v_c ℓ β τ_p τ_c hv hsub hforgetC hΑ hal hwf
    subst hv
    obtain ⟨Α_w, hwf⟩ := hwf
    simp only [Value.WellFormed] at hwf
    exact .cyclicMutBorrow rfl
      (BC.Subtype.addLive hD hfresh BC.LftSet.empty_ne hwf.2.2.2.2.2
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
        hsub)
      (BC.Forgettable.addLive hD hfresh hΑ hwf.2.2.2.2.2
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1) hforgetC)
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
      (BC.Forgettable.addLive hD hfresh hΑ
        (BC.Value.WellFormed.mutLoan_iff.mpr
          (BC.Value.WellFormed.latestFuture hwf.2.2.2.2.2.1
            hwf.2.2.2.2.2.2))
        (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall) hforget)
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
    have hne : β ≠ some α := BC.LftLiveOpt.ne_fresh hfresh hal.1
    refine .shrLoan rfl (fun hvis => ?_) (ih hΑ hal.2 ⟨_, hwf.2⟩)
    rcases hallow hvis with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (BC.LftDead.addLive_of_ne hfresh hne hdead))
    · exact Or.inr (Or.inr
        ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle⟩)
  case shrBorrow =>
    intro _ inside v ℓ P β₀ τ₀ β τ hv _ _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro _ inside v β τ v_inner hv _ _ _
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
    (hΑ : ∀ β ∈ Α, β ≠ some α)
    (hwf : Value.WellFormed D Δ Γ Α_w v allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (hτ : α ∉ τ.lifetimes)
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ (Γ.addLive α) Α v τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨τ_v, hto, BC.Subtype.addLive hD hfresh hΑ
    (hto.toBC_eq ▸ Value.WellFormed.toBC hwf)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh (toBC_allLive hal hto))
    hτ hsub⟩

/-- A fresh lifetime occurs in a BC mutable borrow type only if it occurs in its
    lifetime slot or in one of the two stored types. -/
private theorem BC.Value.not_mem_mutBorrow_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime} {τ_p τ_c : BC.Value}
    (hfresh : Γ.fresh α) (hβ : BC.LftLiveOpt Γ β)
    (hp : BC.Value.AllValidLifetimes Γ τ_p) (hc : BC.Value.AllValidLifetimes Γ τ_c) :
    α ∉ (BC.Value.mutBorrow β τ_p τ_c).lifetimes := by
  have hne : β ≠ some α := BC.LftLiveOpt.ne_fresh hfresh hβ
  have hp' := BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hp
  have hc' := BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hc
  cases β with
  | none => simpa [BC.Value.lifetimes] using ⟨hp', hc'⟩
  | some β =>
      have hβα : ¬ α = β := fun heq => hne (by rw [heq])
      simpa [BC.Value.lifetimes] using ⟨hβα, hp', hc'⟩

private theorem Value.WellFormed.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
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
        | lit => trivial
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozenInner, hwfτ⟩ := h
            obtain ⟨τ_v, hto, hsub⟩ := htype
            simp only [Value.AllValidLifetimes] at hal
            refine ⟨τ, hlookup,
              ih v Α _ (by simp_all; omega) hΑ hal hwfInner,
              ⟨τ_v, hto, ?_⟩,
              hfrozenInner.mono (by
                intro β hβ
                exact hβ),
              hwfτ.1,
              fun inside hinside =>
                Forgettable.addLive hD hfresh BC.LftSet.empty_ne hal hwfInner
                  (hwfτ.2 inside hinside)⟩
            exact BC.Subtype.addLive hD hfresh hΑ
              (hto.toBC_eq ▸ Value.WellFormed.toBC hwfInner)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                (toBC_allLive hal hto))
              (BC.Value.AllFrozen.not_mem_lifetimes hfresh
                (hfrozen hlookup))
              hsub
        | tuple vs =>
            exact Values.WellFormed.of_get (fun i hi =>
              ih vs[i] Α _ (by
                have hlt := Value.getElem_size_lt vs i hi
                omega) hΑ
                (Values.AllValidLifetimes.get hal i hi)
                (Values.WellFormed.get h i hi))
        | adt T n? cns αs τs vs =>
            simp only [Value.WellFormed] at h ⊢
            simp only [Value.AllValidLifetimes] at hal
            obtain ⟨⟨hlookup, hα, hτ, hmatch⟩, hvs, hwfA⟩ := h
            refine ⟨⟨hlookup, hα, hτ, ?_⟩,
              Values.WellFormed.of_get (fun i hi => ?_), hwfA⟩
            · obtain ⟨m, hmeq, hmlt, hrest⟩ := hmatch
              refine ⟨m, hmeq, hmlt, fun τf hτf => ?_⟩
              obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
              refine ⟨hlen, hcompat, fun hc k hk hk' => ?_⟩
              obtain ⟨τ_v, hto, hsubk⟩ := htype hc k hk hk'
              refine ⟨τ_v, hto, ?_⟩
              /- the value's arguments `ᾱ?`/`τ̄` keep `α` away, and
                 instantiation introduces no lifetime of its own, so `α`
                 does not occur in the declared field type either -/
              have hadtLive : α ∉ (BC.Value.adt T αs τs).lifetimes :=
                BC.Value.not_mem_adt_lifetimes_of_get
                  (fun β hβ => BC.LftLiveOpt.ne_fresh hfresh (hal.1 β hβ))
                  (fun i hi => BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                    (hal.2.1 τs[i] (List.getElem_mem hi)))
              exact BC.Subtype.addLive hD hfresh hΑ
                (hto.toBC_eq ▸
                  Value.WellFormed.toBC (Values.WellFormed.get hvs k hk))
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                  (toBC_allLive
                    (Values.AllValidLifetimes.get hal.2.2 k hk) hto))
                (BC.Value.not_mem_fieldTypes_lifetimes hτf hadtLive k hk')
                hsubk
            · refine ih vs[i] Α _ ?_ hΑ
                (Values.AllValidLifetimes.get hal.2.2 i hi)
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
        | mutBorrow ℓ α₀ β τ_p v =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) h.1,
              h.2.1,
              ih v ∅ _ (by simp_all; omega) BC.LftSet.empty_ne hal.2.2.2 h.2.2.1,
              h.2.2.2⟩
        | deadMutBorrow β τ_p τ_c inner =>
            cases inner with
            | none =>
                exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                  (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
                  h.2.2.1, h.2.2.2⟩
            | some v =>
                exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                    (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
                  HasType.addLive hD hfresh hΑ h.2.2.2.2.1 hal.2.2.2
                    (BC.Value.not_mem_mutBorrow_lifetimes hfresh hal.1
                      hal.2.1 hal.2.2.1)
                    h.2.2.1,
                  Forgettable.addLive hD hfresh hΑ hal.2.2.2 h.2.2.2.2.1
                    h.2.2.2.1,
                  ih v Α _ (by simp_all; omega) hΑ hal.2.2.2 h.2.2.2.2.1,
                  h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ β τ_f τs =>
            exact ⟨fun hvis => BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) (h.1 hvis),
              subtypeSequence.addLive hD hfresh hΑ h.2.2.1 hal.2.1
                hal.2.2 h.2.1,
              h.2.2.1, h.2.2.2⟩
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            exact ⟨h.1, BC.LftDead.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              HasType.addLive hD hfresh BC.LftSet.empty_ne h.2.2.2.1 hal.2.2.2
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.2.1)
                h.2.2.1,
              ih v ∅ _ (by simp_all; omega) BC.LftSet.empty_ne hal.2.2.2 h.2.2.2.1,
              h.2.2.2.2.1, h.2.2.2.2.2⟩
        | virtualMutLoan α₀ β v τ_f τs =>
            have hty := h.2.2.1
            obtain ⟨τ_v, hto, hsub⟩ := hty
            have hτ_v := toBC_allLive hal.2.2.1 hto
            have hsub' := BC.Subtype.addLive hD
              (BC.LftCtx.fresh_kill hfresh) hΑ
              (hto.toBC_eq ▸ Value.WellFormed.toBC h.1)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes
                hfresh hτ_v)
              (BC.Value.AllValidLifetimes.not_mem_lifetimes
                hfresh hal.2.2.2.1) hsub
            rw [← BC.LftCtx.addLive_kill
              (BC.LftLiveOpt.ne_fresh hfresh hal.1)] at hsub'
            exact ⟨ih v Α _ (by simp_all; omega) hΑ hal.2.2.1 h.1,
              BC.LftLe.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              ⟨τ_v, hto, hsub'⟩,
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
            have hne : β ≠ some α := BC.LftLiveOpt.ne_fresh hfresh hal.1
            have hsz : sizeOf v < n := by simp_all; omega
            cases vis with
            | true =>
                refine ⟨fun hvis => absurd hvis (by simp), ?_⟩
                refine ih v (insert β Α) _ hsz ?_ hal.2 h.2
                intro δ hδ
                rcases Finset.mem_insert.mp hδ with rfl | hδ'
                · exact hne
                · exact hΑ δ hδ'
            | false =>
                refine ⟨fun _ => ?_, ih v Α _ hsz hΑ hal.2 h.2⟩
                rcases h.1 rfl with hdead | ⟨γ, hγ, hle, hnd⟩
                · exact Or.inl ⟨hdead.1,
                    BC.LftDead.addLive_of_ne hfresh hne hdead.2⟩
                · exact Or.inr ⟨γ, hγ, BC.LftLe.addLive_of_ne hfresh hne hle,
                    fun hd => hnd ((BC.Ctx.Le.addLive_rev α).lftDead hd)⟩
        | shrBorrow ℓ P α₀ τ₀ β τ =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.2.1) h.1,
              BC.SharedSubtype.addLive hfresh
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
                  hal.2.2.2) h.2.1,
              h.2.2.1, h.2.2.2⟩
        | deadShrBorrow β τ inner =>
            cases inner with
            | none =>
                exact ⟨BC.LftDead.addLive_of_ne hfresh
                  (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1, h.2⟩
            | some v =>
                exact ⟨BC.LftDead.addLive_of_ne hfresh
                    (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
                  h.2.1,
                  Forgettable.addLive hD hfresh hΑ hal.2.2 h.2.2.2.1 h.2.2.1,
                  ih v Α _ (by simp_all; omega) hΑ hal.2.2 h.2.2.2.1,
                  h.2.2.2.2⟩
        | box v =>
            exact ih v Α _ (by simp_all; omega) hΑ hal h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ⟨Forgettable.addLive hD hfresh hΑ hal h.2.2.1 h.1,
                  h.2.1, ih v Α _ (by simp_all; omega) hΑ hal h.2.2.1,
                  h.2.2.2⟩
  exact key (sizeOf v + 1) v Α allowDead (Nat.lt_succ_self _) hΑ hal h

/-- **Dropping a mutable loan on the source of a shared subtyping.**

`SharedSubtype-MutableLoan-Right` makes `τ ≤ˢ mut_loan α τ` derivable, so this is
morally an instance of transitivity. It is proved instead by recursion on the
target, because `SharedSubtype.trans` needs the source to be well formed and the
callers below only carry lifetime validity. Only
`SharedSubtype-MutableLoan-Right` and `-SharedLoan-Right` recurse, and both strip
a constructor off the target. -/
private theorem BC.SharedSubtype.mutLoan_source_inv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Option Lifetime} {τ τ' : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α τ) τ') :
    BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  have key : ∀ n {Γ' : BC.LftCtx} {v₀ w : BC.Value},
      BC.SharedSubtype D Δ.toBC Γ' v₀ w → sizeOf w < n →
      ∀ {β : Option Lifetime} {σ : BC.Value}, v₀ = .mutLoan β σ →
        BC.SharedSubtype D Δ.toBC Γ' σ w := by
    intro n
    induction n with
    | zero => intro _ _ _ _ hsz; omega
    | succ n ih =>
        intro Γ' v₀ w hs hsz β σ hv
        cases hs with
        | refl he =>
            subst he
            subst hv
            exact .mutLoanRight rfl rfl (.refl rfl)
        | mutLoan hv₀ hv₁ _ hinner =>
            subst hv₀
            subst hv₁
            injection hv with _ hτ
            subst hτ
            exact .mutLoanRight rfl rfl
              (hinner.mono (BC.Ctx.Le.kill_self Γ' _))
        | mutLoanDeadLeft hv₀ hv₁ _ hinner =>
            subst hv₀
            subst hv₁
            injection hv with _ hτ
            subst hτ
            exact hinner
        | bot hv₀ hv₁ hc =>
            subst hv₀
            subst hv₁
            exact .bot rfl rfl (BC.Compat.mutLoan_left (hv ▸ hc))
        | mutBorrowDeadRight hv₁ hdead hc =>
            exact .mutBorrowDeadRight hv₁ hdead
              (BC.Compat.mutLoan_left (hv ▸ hc))
        | shrBorrowDeadRight hv₁ hdead hc =>
            exact .shrBorrowDeadRight hv₁ hdead
              (BC.Compat.mutLoan_left (hv ▸ hc))
        | mutLoanRight hv₀ hv₁ hinner =>
            subst hv₀
            subst hv₁
            refine .mutLoanRight rfl rfl (ih hinner ?_ hv)
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight hv₀ hv₁ hinner =>
            subst hv₀
            subst hv₁
            refine .shrLoanRight rfl rfl (ih hinner ?_ hv)
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow hv₀ => subst hv₀; simp at hv
        | shrBorrow hv₀ => subst hv₀; simp at hv
        | shrLoan hv₀ => subst hv₀; simp at hv
        | box hv₀ => subst hv₀; simp at hv
        | tuple hv₀ => subst hv₀; simp at hv
        | shrLoanLeft hv₀ => subst hv₀; simp at hv
        | adt hv₀ => subst hv₀; simp at hv
        | cons hv₀ => subst hv₀; simp at hv
        | consAdt hv₀ => subst hv₀; simp at hv
        | adtStruct hv₀ => subst hv₀; simp at hv
  exact key (sizeOf τ' + 1) h (Nat.lt_succ_self _) rfl

private theorem SharedSubtypeVT.addLiveAux {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {α : Lifetime} {v : Value} {τ : BC.Value}
    (hfreshΓ : Γ.fresh α) (hfreshΓ' : Γ'.fresh α)
    (hv : Value.AllValidLifetimes Γ' v)
    (hτ : BC.Value.AllValidLifetimes Γ' τ)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ := by
  induction h generalizing Γ' with
  | lit heq hty => exact .lit heq hty
  | var heq hty hcontains => exact .var heq hty hcontains
  | tuple heq hty hlen hcomponents ih =>
      subst heq
      subst hty
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi hfreshΓ hfreshΓ'
          (Values.AllValidLifetimes.get hv i hi)
          (BC.Values.AllValidLifetimes.get hτ i (by omega)))
  | mutBorrow heq hty hle hc _ ih =>
      subst heq
      subst hty
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        hc (ih hfreshΓ hfreshΓ' hv.2.2.2 hτ.2.2)
  | adt heq hty hcompat hidx hm hfield hlen hfields ih =>
      subst heq
      subst hty
      simp only [Value.AllValidLifetimes] at hv
      /- `SharedSubtype-Adt`'s header premise is a context-free `BC.Compat`,
         so it needs no transport to the extended context. Each declared
         field type is live because the target's own arguments are. -/
      refine .adt rfl rfl hcompat hidx hm hfield hlen (fun k hk hk' => ?_)
      exact ih k hk hk' hfreshΓ hfreshΓ'
        (Values.AllValidLifetimes.get hv.2.2 k hk)
        (BC.TypeDecl.fieldTypes_allLive hτ.1 hτ.2 _
          (by rw [hfield]; exact List.getElem_mem hk'))
  | cons heq hty hcompat hlen hfields ih =>
      subst heq
      subst hty
      simp only [Value.AllValidLifetimes] at hv
      /- likewise for `SharedSubtype-Cons`: its header premise is the same
         context-free `BC.Compat`. -/
      exact .cons rfl rfl hcompat hlen (fun k hk =>
        ih k hk hfreshΓ hfreshΓ'
          (Values.AllValidLifetimes.get hv.2.2 k hk)
          (BC.Values.AllValidLifetimes.get hτ.2.2 k (by omega)))
  | deadMutBorrow heq hty hle hc hshared =>
      subst heq
      subst hty
      rename_i β γ τ_p τ'_p τ_c τ'_c v_inner
      have hτ_c : BC.Value.AllValidLifetimes Γ' τ_c := by
        cases v_inner with
        | none => exact hv.2.2
        | some w => exact hv.2.2.1
      exact .deadMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        hc (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_c)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.2)
          hshared)
  | cyclicMutBorrow heq hty hle hc hshared =>
      subst heq
      subst hty
      exact .cyclicMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        hc (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2.2)
          hshared)
  | cyclicMutLoan heq hmem hshared =>
      /- `SharedSubtype-CyclicMutableLoan` carries no lower bound on the view's
         lifetime, so — unlike `SharedSubtype-MutableLoan` — the view can simply
         be re-anchored at `∅`, which is dead in every context. -/
      subst heq
      refine .cyclicMutLoan rfl hmem
        (.mutLoanDeadLeft rfl rfl BC.LftDead.empty
          (BC.SharedSubtype.addLive hfreshΓ
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' ?_)
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
            (BC.SharedSubtype.mutLoan_source_inv hshared)))
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hv.2.1
      · exact hv.2.2 _ hmem'
  | deadMutBorrowSkip heq _ ih =>
      subst heq
      exact .deadMutBorrowSkip rfl
        (ih hfreshΓ hfreshΓ' hv.2.2.2 hτ)
  | shrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2)
          hshared)
  | deadShrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      rename_i β γ τ_b τ' v_inner
      have hτ_b : BC.Value.AllValidLifetimes Γ' τ_b := by
        cases v_inner with
        | none => exact hv.2
        | some w => exact hv.2.1
      exact .deadShrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ_b)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ.2)
          hshared)
  | deadShrBorrowSkip heq _ ih =>
      subst heq
      exact .deadShrBorrowSkip rfl
        (ih hfreshΓ hfreshΓ' hv.2.2 hτ)
  | mutLoan heq hle hmem hshared =>
      subst heq
      rename_i ℓ α₀ β γ τ_f τ_view τs
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.1
        · exact hv.2.2.2 τ_view hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftLiveOpt.ne_fresh hfreshΓ' hv.1
      by_cases hγ : γ = some α
      · obtain ⟨δ, hδ, hdead, hle'⟩ :=
          BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe
            (hγ ▸ hle)
        have hinner :=
          BC.SharedSubtype.mutLoan_source_inv (hγ ▸ hshared)
        have hinner' := BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hinner
        exact .mutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .mutLoan rfl
          (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hfreshΓ hsource
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
            hshared)
  | virtualMutLoan heq hle hmem hshared =>
      subst heq
      rename_i α₀ β γ v_inner τ_f τ_view τs
      have hview : BC.Value.AllValidLifetimes Γ' τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hv.2.2.2.1
        · exact hv.2.2.2.2 τ_view hmem
      have hsourceNe : (some α₀ : Option Lifetime) ≠ some α :=
        BC.LftLiveOpt.ne_fresh hfreshΓ' hv.1
      by_cases hγ : γ = some α
      · obtain ⟨δ, hδ, hdead, hle'⟩ :=
          BC.LftLe.addLive_to_fresh hfreshΓ hsourceNe
            (hγ ▸ hle)
        have hinner :=
          BC.SharedSubtype.mutLoan_source_inv (hγ ▸ hshared)
        have hinner' := BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview)
          (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ) hinner
        exact .virtualMutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hview]
        exact .virtualMutLoan rfl
          (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hfreshΓ hsource
            (BC.Value.AllValidLifetimes.not_mem_lifetimes hfreshΓ' hτ)
            hshared)
  | fakeMutLoan heq hty hle _ ih =>
      subst heq
      subst hty
      exact .fakeMutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hv.1) hle)
        (ih hfreshΓ hfreshΓ' hv.2 hτ.2)
  | virtualMutLoanSkip heq _ ih =>
      subst heq
      exact .virtualMutLoanSkip rfl
        (ih hfreshΓ hfreshΓ' hv.2.2.1 hτ)
  | fakeMutLoanSkip heq _ ih =>
      subst heq
      exact .fakeMutLoanSkip rfl
        (ih hfreshΓ hfreshΓ' hv.2 hτ)
  | shrLoan heq hty _ ih =>
      subst heq
      subst hty
      exact .shrLoan rfl rfl
        (ih hfreshΓ hfreshΓ' hv.2 hτ.2)
  | box heq hty _ ih =>
      subst heq
      subst hty
      exact .box rfl rfl (ih hfreshΓ hfreshΓ' hv hτ)
  | botBot heq hty hc => exact .botBot heq hty hc
  | botEnter heq _ ih =>
      subst heq
      exact .botEnter rfl (ih hfreshΓ hfreshΓ' hv hτ)
  | bot hty hc => exact .bot hty hc
  | shrLoanLeft heq _ ih =>
      subst heq
      exact .shrLoanLeft rfl
        (ih hfreshΓ hfreshΓ' hv.2 hτ)
  | mutLoanRight hty _ ih =>
      subst hty
      have hinner := ih (BC.LftCtx.fresh_kill hfreshΓ)
        hfreshΓ' hv hτ.2
      rw [← BC.LftCtx.addLive_kill
        (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1)] at hinner
      exact .mutLoanRight rfl hinner
  | shrLoanRight hty _ ih =>
      subst hty
      exact .shrLoanRight rfl
        (ih hfreshΓ hfreshΓ' hv hτ.2)
  | mutBorrowDeadRight hty hdead hc =>
      subst hty
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hdead) hc
  | shrBorrowDeadRight hty hdead hc =>
      subst hty
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hdead) hc
private theorem SharedSubtypeVT.addLive {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Lifetime} {v : Value} {τ : BC.Value}
    (hfresh : Γ.fresh α)
    (hv : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllValidLifetimes Γ τ)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ :=
  SharedSubtypeVT.addLiveAux hfresh hfresh hv hτ h

private theorem relatedMutb.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Value}
    (hD : D.WellFormed) (hfresh : Γ.fresh α)
    (hwp : τ_p.WellFormed D Δ.toBC)
    (hf : BC.Value.AllValidLifetimes Γ τ_f)
    (hp : BC.Value.AllValidLifetimes Γ τ_p)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (Γ.addLive α) α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, BC.Subtype.addLive hD hfresh BC.LftSet.empty_ne hwp
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hp)
    (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hf) h.2⟩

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
    refine ⟨hc.1, hc.2.1, ?_⟩
    apply BC.LftLe.addLive_of_ne hfresh
    · intro heq
      injection heq with heq
      subst heq
      exact hfresh.2.1 hc.1
    · exact hc.2.2
  · intro β hβ
    exact BC.LftDead.mem hβ

private theorem Env.WellFormedAndLive.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ (Γ.addLive α) Ω := by
  refine
    { lftWf := h.lftWf.addLive hfresh
      declsWf := h.declsWf
      tyVarsConcrete := h.tyVarsConcrete
      tyVarsFrozen := fun hlookup =>
        BC.Value.AllFrozen.addLive (h.tyVarsFrozen hlookup)
      tyVarsCopy := h.tyVarsCopy
      tyVarsMove := h.tyVarsMove
      tyVarsForget := by
        intro name inside hconstraint
        obtain ⟨τ, hlookup, hforget⟩ :=
          h.tyVarsForget hconstraint
        exact ⟨τ, hlookup,
          hforget.mono (BC.Ctx.Le.frozenOnly_addLive hfresh)⟩
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact Value.WellFormed.addLive h.declsWf hfresh h.tyVarsFrozen
      BC.LftSet.empty_ne (h.allLive p hp)
      (h.bindingsWf p hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow,
      relatedMutb.addLive h.declsWf hfresh hwfb.2.2.2
        hall.2.2.1 halb.2.2.1 hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hborrow
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan,
      relatedMutb.addLive h.declsWf hfresh hwfb.2.2.2
        hall.2.2.1 halb.2.2.1 hrel⟩
  · intro π_l vis ℓ α_l τ_f τs hloan
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨μ, hto, hsub⟩ := htype
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    refine ⟨π_b, β, τ_p, τ_c, v_c, hborrow, μ, hto, ?_⟩
    exact BC.Subtype.addLive h.declsWf hfresh BC.LftSet.empty_ne
      (hto.toBC_eq ▸ Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive halb.2.2.2 hto))
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall.2.1)
      hsub
  · intro π_b ℓ β τ_p τ_c v_c hborrow
    obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, htype⟩ := h.cmbToCml hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    obtain ⟨μ, hto, hsub⟩ := htype
    obtain ⟨_, hwfb⟩ := h.toWellFormed.wellFormed_read hborrow
    refine ⟨π_l, vis, α_l, τ_f, τs, hloan, μ, hto, ?_⟩
    exact BC.Subtype.addLive h.declsWf hfresh BC.LftSet.empty_ne
      (hto.toBC_eq ▸ Value.WellFormed.toBC hwfb.2.2.2.1)
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh
        (toBC_allLive halb.2.2.2 hto))
      (BC.Value.AllValidLifetimes.not_mem_lifetimes hfresh hall.2.1)
      hsub
  · intro π_b ℓ P α₀ τ₀ β τ hborrow
    obtain ⟨π_l, π', vis, γ, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_read hborrow
    have hall := h.allLive_read hloan
    have hv' := PlaceEval.allValidLifetimes
      (fun hread => h.allLive_read hread) hall.2 hpe
    have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
      BC.LftLiveOpt.ne_fresh hfresh halb.1
    exact ⟨π_l, π', vis, γ, v_l, v', hloan,
      BC.LftLe.addLive_of_ne hfresh hα₀ hle,
      PlaceEval.addLive hfresh (by
        change α₀ ≠ α
        intro heq
        subst α₀
        exact hfresh.1 halb.1) hpe,
      SharedSubtypeVT.addLive hfresh hv' halb.2.1 hsub⟩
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
    Env.OuterFramesFrozen.mono (fun _ hα => hα) h.core.outerFrozen⟩,
    h.closedCycles⟩

end BorrowCheck.LLBCA

end
