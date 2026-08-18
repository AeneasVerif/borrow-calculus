import BorrowCheck.LLBCA.Reorganization
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
import BorrowCheck.BC.Proofs.SubstDecl

namespace BorrowCheck.LLBCA

theorem BC.LftLe.addLive_aux {Γ : BC.LftCtx}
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

theorem BC.LftLe.addLive_of_ne {Γ : BC.LftCtx}
    {α : Lifetime} {β γ : Option Lifetime} (hfresh : Γ.fresh α)
    (hβ : β ≠ some α) (h : BC.LftLe Γ β γ) :
    BC.LftLe (Γ.addLive α) β γ :=
  (BC.LftLe.addLive_aux hfresh h).1 hβ

theorem BC.LftLe.addLive_to_fresh {Γ : BC.LftCtx}
    {α : Lifetime} {β : Option Lifetime} (hfresh : Γ.fresh α)
    (hβ : β ≠ some α) (h : BC.LftLe Γ β (some α)) :
    ∃ δ, δ ≠ some α ∧ BC.LftDead (Γ.addLive α) δ ∧
      BC.LftLe (Γ.addLive α) β δ :=
  (BC.LftLe.addLive_aux hfresh h).2 rfl hβ

theorem BC.LftDead.addLive_of_ne {Γ : BC.LftCtx}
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

theorem BC.LftCtx.fresh_kill {Γ : BC.LftCtx}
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

theorem BC.LftCtx.addLive_kill {Γ : BC.LftCtx}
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

theorem optionalLifetimeSet_not_mem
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
private theorem BC.Values.AllLive.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, BCValueAllLive Γ τ) :
    BC.Values.AllLive Γ τs := by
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

theorem BC.LftComp.addLive_of_ne {Γ : BC.LftCtx}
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

theorem BC.SharedSubtype.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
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

/-- Structural induction on the derivation, for the same reason as
    `BC.substLifetimesBoth`: the `Cons-Adt`/`Adt-Struct` field premises compare
    against the instantiated declared field types, whose size comes from `𝒟`.
    The recursor is applied positionally because `Subtype` and `Forgettable`
    share constructor names. -/
private theorem BC.addLiveBoth {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.Subtype D Δ.toBC Γ τ₀ τ₁) :
    BC.Subtype D Δ.toBC (Γ.addLive α) τ₀ τ₁ := by
  refine BC.Subtype.rec
    (motive_1 := fun Γ τ₀ τ₁ _ => ∀ {α : Lifetime}, Γ.fresh α →
      α ∉ τ₀.lifetimes → α ∉ τ₁.lifetimes →
      BC.Subtype D Δ.toBC (Γ.addLive α) τ₀ τ₁)
    (motive_2 := fun Γ p τ₀ τ₁ _ => ∀ {α : Lifetime}, Γ.fresh α →
      α ∉ τ₀.lifetimes → α ∉ τ₁.lifetimes →
      BC.SubtypeV D Δ.toBC (Γ.addLive α) p τ₀ τ₁)
    (motive_3 := fun Γ inside τ _ => ∀ {α : Lifetime}, Γ.fresh α →
      α ∉ τ.lifetimes → BC.Forgettable D Δ.toBC (Γ.addLive α) inside τ)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fmutBorrowEndable ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fadt ?fcons ?fstruct ?fbot h hfresh h₀ h₁
  case refl =>
      intros
      rename_i heq α hfresh h₀ h₁
      exact .refl heq
  case mutBorrow =>
      intros
      rename_i he₀ he₁ hle _ _ ihp ihc α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₀ h₁
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1.1) hle)
        (ihp hfresh h₁.1.2 h₀.1.2)
        (ihc hfresh h₀.2 h₁.2)
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hle hss α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₀ h₁
      exact .shrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hle)
        (BC.SharedSubtype.addLive hfresh h₀.2 h₁.2 hss)
  case mutLoan =>
      intros
      rename_i he₀ he₁ hle _ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₀ h₁
      exact .mutLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hle)
        (ih hfresh h₀.2 h₁.2)
  case shrLoan =>
      intros
      rename_i he₀ he₁ hle _ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₀ h₁
      exact .shrLoan rfl rfl
        (BC.LftLe.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hle)
        (ih hfresh h₀.2 h₁.2)
  case box =>
      intros
      rename_i he₀ he₁ _ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes] at h₀ h₁
      exact .box rfl rfl (ih hfresh h₀ h₁)
  case tuple =>
      intros
      rename_i he₀ he₁ hlen _ ih α hfresh h₀ h₁
      subst_vars
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi hfresh
          (BC.Value.not_mem_lifetimes_get h₀ i hi)
          (BC.Value.not_mem_lifetimes_get h₁ i (by omega)))
  case bot =>
      intros
      rename_i he₀ he₁ _ hc ih α hfresh h₀ h₁
      subst_vars
      exact .bot rfl rfl (ih hfresh h₀) hc
  case mutBorrowDeadRight =>
      intros
      rename_i he₁ hdead _ hc₀ hc₁ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₁
      exact .mutBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1.1) hdead)
        (ih hfresh h₀) hc₀ hc₁
  case shrBorrowDeadRight =>
      intros
      rename_i he₁ hdead _ hc ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₁
      exact .shrBorrowDeadRight rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₁.1) hdead)
        (ih hfresh h₀) hc
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead _ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₀
      exact .mutLoanDeadLeft rfl rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hdead)
        (ih hfresh h₀.2 h₁)
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead _ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₀
      exact .shrLoanDeadLeft rfl rfl
        (BC.LftDead.addLive_of_ne hfresh
          (optionalLifetimeSet_not_mem h₀.1) hdead)
        (ih hfresh h₀.2 h₁)
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ _ _ ihinner ihforget α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₁
      have hinner' := ihinner (BC.LftCtx.fresh_kill hfresh) h₀ h₁.2
      rw [← BC.LftCtx.addLive_kill
        (optionalLifetimeSet_not_mem h₁.1)] at hinner'
      exact .mutLoanRight rfl rfl hinner' (ihforget hfresh h₀)
  case mutLoanSame =>
      intros
      rename_i he₀ he₁ _ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₁
      exact .mutLoanSame rfl rfl (ih hfresh h₀ h₁.2)
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih α hfresh h₀ h₁
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at h₁
      exact .shrLoanRight rfl rfl (ih hfresh h₀ h₁.2)
  case adt =>
      intros
      rename_i _ _ _ _ he₀ he₁ hlenα hlft hlenτ _ ih α hfresh h₀ h₁
      subst_vars
      obtain ⟨hα₀, hτ₀⟩ := BC.Value.not_mem_adt_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁⟩ := BC.Value.not_mem_adt_lifetimes_get h₁
      refine .adt rfl rfl hlenα (fun i hi => ?_)
        hlenτ (fun j hj => ?_)
      · exact BC.LftComp.addLive_of_ne hfresh
          (hα₀ _ (List.getElem_mem hi))
          (hα₁ _ (List.getElem_mem (by omega)))
          (hlft i hi)
      · exact ih j hj (α := α) hfresh (hτ₀ j hj) (hτ₁ j (by omega))
  case cons =>
      intros
      rename_i he₀ he₁ _ hlenυ _ ihadt ihυ α hfresh h₀ h₁
      subst_vars
      obtain ⟨hα₀, hτ₀, hυ₀⟩ := BC.Value.not_mem_cons_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁, hυ₁⟩ := BC.Value.not_mem_cons_lifetimes_get h₁
      exact .cons rfl rfl
        (ihadt hfresh
          (BC.Value.not_mem_adt_lifetimes_of_get hα₀ hτ₀)
          (BC.Value.not_mem_adt_lifetimes_of_get hα₁ hτ₁))
        hlenυ
        (fun k hk => ihυ k hk hfresh (hυ₀ k hk) (hυ₁ k (by omega)))
  case consAdt =>
      intros
      rename_i he₀ he₁ _ hn hfields hlenυ _ ihadt ihυ α hfresh h₀ h₁
      subst he₀; subst he₁
      obtain ⟨hα₀, hτ₀, hυ₀⟩ := BC.Value.not_mem_cons_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁⟩ := BC.Value.not_mem_adt_lifetimes_get h₁
      have hτf := BC.Value.not_mem_fieldTypes_lifetimes hfields h₁
      exact .consAdt rfl rfl
        (ihadt hfresh
          (BC.Value.not_mem_adt_lifetimes_of_get hα₀ hτ₀) h₁) hn
        hfields hlenυ
        (fun k hk => ihυ k hk hfresh (hυ₀ k hk) (hτf k (by omega)))
  case adtStruct =>
      intros
      rename_i T _ _ _ _ _ _ he₀ he₁ hone _ hfields hlenυ _ ihadt ihυ
        α hfresh h₀ h₁
      subst he₀; subst he₁
      obtain ⟨hα₀, hτ₀⟩ := BC.Value.not_mem_adt_lifetimes_get h₀
      obtain ⟨hα₁, hτ₁, hυ₁⟩ := BC.Value.not_mem_cons_lifetimes_get h₁
      have hadtTarget := BC.Value.not_mem_adt_lifetimes_of_get (T := T) hα₁ hτ₁
      have hτf := BC.Value.not_mem_fieldTypes_lifetimes hfields h₀
      exact .adtStruct rfl rfl hone
        (ihadt hfresh h₀ hadtTarget)
        hfields hlenυ
        (fun k hk => ihυ k hk hfresh (hτf k hk) (hυ₁ k (by omega)))
  case covariant =>
      intros
      rename_i ih α hfresh h₀ h₁
      exact .covariant (ih hfresh h₀ h₁)
  case contravariant =>
      intros
      rename_i ih α hfresh h₀ h₁
      exact .contravariant (ih hfresh h₁ h₀)
  case invariant =>
      intros
      rename_i ih ih' α hfresh h₀ h₁
      exact .invariant (ih hfresh h₀ h₁) (ih' hfresh h₁ h₀)
  case fvar =>
      intros
      rename_i heq hconstraint hmono _ _ _
      exact .var heq hconstraint hmono
  case fbox =>
      intros
      rename_i heq _ ih α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes] at hτ
      exact .box rfl (ih hfresh hτ)
  case ftuple =>
      intros
      rename_i heq _ ih α hfresh hτ
      subst_vars
      exact .tuple rfl (fun i hi =>
        ih i hi hfresh (BC.Value.not_mem_lifetimes_get hτ i hi))
  case flit =>
      intros
      rename_i heq α hfresh hτ
      exact .lit heq
  case fmutBorrow =>
      intros
      rename_i heq _ _ ihsub ihinner α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      have hsub' := ihsub (BC.LftCtx.fresh_kill hfresh) hτ.2 hτ.1.2
      rw [← BC.LftCtx.addLive_kill
        (optionalLifetimeSet_not_mem hτ.1.1)] at hsub'
      exact .mutBorrow rfl hsub' (ihinner hfresh hτ.2)
  case fmutBorrowEndable =>
      intros
      rename_i heq _ ih α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      exact .mutBorrowEndable rfl (ih hfresh hτ.2 hτ.1.2)
  case fshrBorrow =>
      intros
      rename_i heq α hfresh hτ
      exact .shrBorrow heq
  case fmutLoan =>
      intros
      rename_i heq _ hallow ih α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      exact .mutLoan rfl (ih hfresh hτ.2)
        (hallow.imp_right
          (BC.LftDead.addLive_of_ne hfresh
            (optionalLifetimeSet_not_mem hτ.1)))
  case fshrLoan =>
      intros
      rename_i heq _ hallow ih α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      exact .shrLoan rfl (ih hfresh hτ.2)
        (hallow.imp_right
          (BC.LftDead.addLive_of_ne hfresh
            (optionalLifetimeSet_not_mem hτ.1)))
  case fadt =>
      intros
      rename_i heq hlenα hlenτ hforget hCinside hlft _ ih α hfresh hτ
      subst_vars
      obtain ⟨hα, hτs⟩ := BC.Value.not_mem_adt_lifetimes_get hτ
      exact .adt rfl hlenα hlenτ hforget hCinside
        (BC.AdtLftForgettable.addLive hfresh hα hlft)
        (fun j hj inside_j hC => ih j hj inside_j hC hfresh (hτs j hj))
  case fcons =>
      intros
      rename_i heq hlenα hlenτ hn hlenυ _ ih α hfresh hτ
      subst_vars
      obtain ⟨hα, hτs, hυs⟩ := BC.Value.not_mem_cons_lifetimes_get hτ
      exact .cons rfl hlenα hlenτ hn hlenυ
        (fun k hk => ih k hk hfresh (hυs k hk))
  case fstruct =>
      intros
      rename_i heq hlenα hlenτ hone hfields _ ih α hfresh hτ
      subst heq
      exact .struct rfl hlenα hlenτ hone hfields (fun k hk =>
        ih k hk hfresh
          (BC.Value.not_mem_fieldTypes_lifetimes hfields hτ k hk))
  case fbot =>
      intros
      rename_i heq α hfresh hτ
      exact .bot heq

theorem BC.Subtype.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {τ₀ τ₁ : BC.Value}
    (hfresh : Γ.fresh α)
    (h₀ : α ∉ τ₀.lifetimes) (h₁ : α ∉ τ₁.lifetimes)
    (h : BC.Subtype D Δ.toBC Γ τ₀ τ₁) :
    BC.Subtype D Δ.toBC (Γ.addLive α) τ₀ τ₁ :=
  BC.addLiveBoth hfresh h₀ h₁ h

theorem BC.Forgettable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {inside : Bool}
    {τ : BC.Value}
    (hfresh : Γ.fresh α) (hτ : α ∉ τ.lifetimes)
    (h : BC.Forgettable D Δ.toBC Γ inside τ) :
    BC.Forgettable D Δ.toBC (Γ.addLive α) inside τ := by
  refine BC.Forgettable.rec
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ inside τ _ => ∀ {α : Lifetime}, Γ.fresh α →
      α ∉ τ.lifetimes → BC.Forgettable D Δ.toBC (Γ.addLive α) inside τ)
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fmutBorrowEndable ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fadt ?fcons ?fstruct ?fbot h hfresh hτ
  case refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot
  | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
  | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight
  | adt | cons | consAdt | adtStruct
  | covariant | contravariant | invariant => intros; trivial
  case fvar =>
      intros
      rename_i heq hconstraint hmono _ _ _
      exact .var heq hconstraint hmono
  case fbox =>
      intros
      rename_i heq _ ih α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes] at hτ
      exact .box rfl (ih hfresh hτ)
  case ftuple =>
      intros
      rename_i heq _ ih α hfresh hτ
      subst_vars
      exact .tuple rfl (fun i hi =>
        ih i hi hfresh (BC.Value.not_mem_lifetimes_get hτ i hi))
  case flit =>
      intros
      rename_i heq α hfresh hτ
      exact .lit heq
  case fmutBorrow =>
      intros
      rename_i heq hsub _ _ ihinner α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      have hsub' := BC.Subtype.addLive (BC.LftCtx.fresh_kill hfresh)
        hτ.2 hτ.1.2 hsub
      rw [← BC.LftCtx.addLive_kill
        (optionalLifetimeSet_not_mem hτ.1.1)] at hsub'
      exact .mutBorrow rfl hsub' (ihinner hfresh hτ.2)
  case fmutBorrowEndable =>
      intros
      rename_i heq hsub _ α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      exact .mutBorrowEndable rfl
        (BC.Subtype.addLive hfresh hτ.2 hτ.1.2 hsub)
  case fshrBorrow =>
      intros
      rename_i heq α hfresh hτ
      exact .shrBorrow heq
  case fmutLoan =>
      intros
      rename_i heq _ hallow ih α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      exact .mutLoan rfl (ih hfresh hτ.2)
        (hallow.imp_right
          (BC.LftDead.addLive_of_ne hfresh
            (optionalLifetimeSet_not_mem hτ.1)))
  case fshrLoan =>
      intros
      rename_i heq _ hallow ih α hfresh hτ
      subst_vars
      simp only [BC.Value.lifetimes, Finset.mem_union, not_or] at hτ
      exact .shrLoan rfl (ih hfresh hτ.2)
        (hallow.imp_right
          (BC.LftDead.addLive_of_ne hfresh
            (optionalLifetimeSet_not_mem hτ.1)))
  case fadt =>
      intros
      rename_i heq hlenα hlenτ hforget hCinside hlft _ ih α hfresh hτ
      subst_vars
      obtain ⟨hα, hτs⟩ := BC.Value.not_mem_adt_lifetimes_get hτ
      exact .adt rfl hlenα hlenτ hforget hCinside
        (BC.AdtLftForgettable.addLive hfresh hα hlft)
        (fun j hj inside_j hC => ih j hj inside_j hC hfresh (hτs j hj))
  case fcons =>
      intros
      rename_i heq hlenα hlenτ hn hlenυ _ ih α hfresh hτ
      subst_vars
      obtain ⟨hα, hτs, hυs⟩ := BC.Value.not_mem_cons_lifetimes_get hτ
      exact .cons rfl hlenα hlenτ hn hlenυ
        (fun k hk => ih k hk hfresh (hυs k hk))
  case fstruct =>
      intros
      rename_i heq hlenα hlenτ hone hfields _ ih α hfresh hτ
      subst heq
      exact .struct rfl hlenα hlenτ hone hfields (fun k hk =>
        ih k hk hfresh
          (BC.Value.not_mem_fieldTypes_lifetimes hfields hτ k hk))
  case fbot =>
      intros
      rename_i heq α hfresh hτ
      exact .bot heq


private theorem BC.Values.AllLive.get {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllLive Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllLive Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem BC.Values.AllLive.of_get {Γ : BC.LftCtx}
    {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length),
      BC.Value.AllLive Γ τs[i]) :
    BC.Values.AllLive Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

theorem BC.Value.AllLive.not_mem_lifetimes {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (hfresh : Γ.fresh α) (hall : BC.Value.AllLive Γ τ) :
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
          omega) (BC.Values.AllLive.get hall i hi) rfl)
    | adt T αs τs =>
      simp only [BC.Value.AllLive] at hall
      refine BC.Value.not_mem_adt_lifetimes_of_get (fun β hβ => ?_)
        (fun i hi => ih (sizeOf τs[i]) (by
          have hlt := BC.Value.getElem_size_lt τs i hi
          simp only [BC.Value.adt.sizeOf_spec] at hsize
          simp only [BC.Value.tuple.sizeOf_spec] at hlt
          omega) (BC.Values.AllLive.get hall.2 i hi) rfl)
      cases β with
      | none => simp
      | some β =>
          intro heq
          have hlive := hall.1 (some β) hβ
          injection heq with heq
          exact hfresh.1 (heq ▸ hlive)
    | cons T n αs τs υs =>
      simp only [BC.Value.AllLive] at hall
      refine BC.Value.not_mem_cons_lifetimes_of_get (fun β hβ => ?_)
        (fun i hi => ih (sizeOf τs[i]) (by
          have hlt := BC.Value.getElem_size_lt τs i hi
          simp only [BC.Value.cons.sizeOf_spec] at hsize
          simp only [BC.Value.tuple.sizeOf_spec] at hlt
          omega) (BC.Values.AllLive.get hall.2.1 i hi) rfl)
        (fun k hk => ih (sizeOf υs[k]) (by
          have hlt := BC.Value.getElem_size_lt υs k hk
          simp only [BC.Value.cons.sizeOf_spec] at hsize
          simp only [BC.Value.tuple.sizeOf_spec] at hlt
          omega) (BC.Values.AllLive.get hall.2.2 k hk) rfl)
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

theorem BC.Value.AllLive.addLive {Γ : BC.LftCtx}
    {α : Lifetime} {τ : BC.Value}
    (hall : BC.Value.AllLive Γ τ) :
    BC.Value.AllLive (Γ.addLive α) τ := by
  induction hsize : sizeOf τ using Nat.strong_induction_on
      generalizing τ with
  | h n ih =>
    cases τ with
    | lit => trivial
    | var => trivial
    | tuple τs =>
      exact BC.Values.AllLive.of_get (fun i hi =>
        ih (sizeOf τs[i]) (by
          have hlt := BC.Value.getElem_size_lt τs i hi
          omega) (BC.Values.AllLive.get hall i hi) rfl)
    | adt T αs τs =>
      refine ⟨fun β hβ => ?_, BC.Values.AllLive.of_get (fun i hi => ?_)⟩
      · cases β with
        | none => trivial
        | some β => exact Set.mem_insert_of_mem α (hall.1 _ hβ)
      · refine ih (sizeOf τs[i]) ?_ (BC.Values.AllLive.get hall.2 i hi) rfl
        have hlt := BC.Values.getElem_sizeOf_lt τs i hi
        simp only [BC.Value.adt.sizeOf_spec] at hsize
        omega
    | cons T n αs τs υs =>
      refine ⟨fun β hβ => ?_, BC.Values.AllLive.of_get (fun i hi => ?_),
        BC.Values.AllLive.of_get (fun i hi => ?_)⟩
      · cases β with
        | none => trivial
        | some β => exact Set.mem_insert_of_mem α (hall.1 _ hβ)
      · refine ih (sizeOf τs[i]) ?_ (BC.Values.AllLive.get hall.2.1 i hi) rfl
        have hlt := BC.Values.getElem_sizeOf_lt τs i hi
        simp only [BC.Value.cons.sizeOf_spec] at hsize
        omega
      · refine ih (sizeOf υs[i]) ?_ (BC.Values.AllLive.get hall.2.2 i hi) rfl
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

theorem BC.Value.AllFrozen.not_mem_lifetimes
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

theorem BC.Value.AllFrozen.addLive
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

theorem BC.LftLe.addLive_fresh_left {Γ : BC.LftCtx}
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

theorem LftCtxWellFormed.addLive {Γ : BC.LftCtx}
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

theorem BC.LftLive.addLive {Γ : BC.LftCtx}
    {α β : Lifetime} (h : BC.LftLive Γ β) :
    BC.LftLive (Γ.addLive α) β :=
  Set.mem_insert_of_mem α h

theorem BC.LftLiveOpt.ne_fresh {Γ : BC.LftCtx}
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
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      Value.WellFormed D Δ Γ vs[i]) :
    Values.WellFormed D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i)
          (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

theorem Value.AllValidLifetimes.addLive {Γ : BC.LftCtx}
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
        | adt T n? cns αs τs βs τs' vs =>
            have hopt : ∀ β : Option Lifetime,
                BC.LftLiveOpt Γ β → BC.LftLiveOpt (Γ.addLive α) β := by
              intro β hβ
              cases β with
              | none => trivial
              | some β => exact BC.LftLive.addLive hβ
            refine ⟨fun β hβ => hopt β (h.1 β hβ),
              fun τ hτ => BC.Value.AllLive.addLive (h.2.1 τ hτ),
              fun β hβ => hopt β (h.2.2.1 β hβ),
              fun τ hτ => BC.Value.AllLive.addLive (h.2.2.2.1 τ hτ),
              Values.AllValidLifetimes.of_get (fun i hi => ?_)⟩
            refine ih vs[i] ?_ (Values.AllValidLifetimes.get h.2.2.2.2 i hi)
            have hlt := Values.getElem_sizeOf_lt vs i hi
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
        | mutLoan ℓ α₀ β τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              BC.Value.AllLive.addLive h.2.2.1,
              fun τ hτ => BC.Value.AllLive.addLive
                (h.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ β τ_p v =>
            refine ⟨BC.LftLive.addLive h.1, ?_,
              BC.Value.AllLive.addLive h.2.2.1,
              ih v (by simp_all; omega) h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.1
        | deadMutBorrow β τ_p τ_c inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2.1,
                  BC.Value.AllLive.addLive h.2.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
            | some v =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2.1,
                  BC.Value.AllLive.addLive h.2.2.1,
                  ih v (by simp_all; omega) h.2.2.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
        | virtualMutLoan α₀ β v τ_f τs =>
            exact ⟨BC.LftLive.addLive h.1,
              BC.LftLive.addLive h.2.1,
              ih v (by simp_all; omega) h.2.2.1,
              BC.Value.AllLive.addLive h.2.2.2.1,
              fun τ hτ => BC.Value.AllLive.addLive
                (h.2.2.2.2 τ hτ)⟩
        | fakeMutLoan β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | shrLoan ℓ β v =>
            refine ⟨?_, ih v (by simp_all; omega) h.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.1
        | shrBorrow ℓ P α₀ τ₀ β τ =>
            refine ⟨BC.LftLive.addLive h.1,
              BC.Value.AllLive.addLive h.2.1, ?_,
              BC.Value.AllLive.addLive h.2.2.2⟩
            cases β with
            | none => trivial
            | some β => exact BC.LftLive.addLive h.2.2.1
        | deadShrBorrow β τ inner =>
            cases inner with
            | none =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2⟩
                cases β with
                | none => trivial
                | some β => exact BC.LftLive.addLive h.1
            | some v =>
                refine ⟨?_, BC.Value.AllLive.addLive h.2.1,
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

theorem PlaceEval.addLive {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} {π π' : BC.Path} {v v' : Value}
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
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hk)
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom hv (ih hk)
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup hP (ih hk)

  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup hP (ih hk)

theorem PlaceEval.allValidLifetimes
    {Γ : BC.LftCtx} {Ω : Env} {π π' : BC.Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (henv : ∀ {ρ : BC.Path} {w : Value},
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
      have hv_i := Values.AllValidLifetimes.get hv.2.2.2.2 _ hi
      rw [hget] at hv_i
      exact ih hv_i

theorem subtypeSequence.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hfresh : Γ.fresh α)
    (hf : BC.Value.AllLive Γ τ_f)
    (hs : ∀ τ ∈ τs, BC.Value.AllLive Γ τ)
    (h : subtypeSequence D Δ Γ τ_f τs) :
    subtypeSequence D Δ (Γ.addLive α) τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.addLive hfresh
        (BC.Value.AllLive.not_mem_lifetimes hfresh hf)
        (BC.Value.AllLive.not_mem_lifetimes hfresh
          (hs τ (by simp))) h.1,
        ih (hs τ (by simp))
          (fun τ' hτ' => hs τ' (by simp [hτ'])) h.2⟩

theorem Forgettable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {inside : Bool}
    {v : Value}
    (hfresh : Γ.fresh α)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Forgettable D Δ Γ inside v) :
    Forgettable D Δ (Γ.addLive α) inside v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun inside v _ =>
      Value.AllValidLifetimes Γ v →
      Forgettable D Δ (Γ.addLive α) inside v)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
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
    intro inside v lv hv _
    exact .lit hv
  case var =>
    intro inside inside' v v_inner name hv hconstraint hmono _
    exact .var hv hconstraint hmono
  case tuple =>
    intro inside v vs hv hcomponents ih hal
    subst hv
    exact .tuple rfl (fun i hi =>
      ih i hi (Values.AllValidLifetimes.get hal i hi))
  case adt =>
    intro inside v T n? m cns αs βs τs τs' vs
      hv hlenβ hlenτ' hidx hm hlenvs hclause hfields ih hal
    subst hv
    simp only [Value.AllValidLifetimes] at hal
    have hall : BC.Value.AllLive Γ (.adt T βs τs') :=
      ⟨hal.2.2.1, BC.Values.AllLive.of_forall hal.2.2.2.1⟩
    exact .adt rfl hlenβ hlenτ' hidx hm hlenvs
      (fun hc => BC.Forgettable.addLive hfresh
        (BC.Value.AllLive.not_mem_lifetimes hfresh hall) (hclause hc))
      (fun k hk =>
        ih k hk (Values.AllValidLifetimes.get hal.2.2.2.2 k hk))
  case mutBorrow =>
    intro inside v v_c ℓ β₀ β τ_p τ_c hv hto hsub
      hinner ih hal
    subst hv
    have hτ_c : BC.Value.AllLive Γ τ_c :=
      toBC_allLive hal.2.2.2 hto
    have hsub' := BC.Subtype.addLive
      (BC.LftCtx.fresh_kill hfresh)
      (BC.Value.AllLive.not_mem_lifetimes
        hfresh hτ_c)
      (BC.Value.AllLive.not_mem_lifetimes
        hfresh hal.2.2.1) hsub
    rw [← BC.LftCtx.addLive_kill
      (BC.LftLiveOpt.ne_fresh hfresh hal.2.1)] at hsub'
    exact .mutBorrow rfl hto hsub' (ih hal.2.2.2)
  case mutBorrowEndable =>
    intro inside v v_c ℓ β₀ β τ_p τ_c hv hto hsub hal
    subst hv
    have hτ_c : BC.Value.AllLive Γ τ_c :=
      toBC_allLive hal.2.2.2 hto
    have hsub' := BC.Subtype.addLive hfresh
      (BC.Value.AllLive.not_mem_lifetimes hfresh hτ_c)
      (BC.Value.AllLive.not_mem_lifetimes
        hfresh hal.2.2.1) hsub
    exact .mutBorrowEndable rfl hto hsub'
  case deadMutBorrow =>
    intro inside v β τ_p τ_c v_inner hv hforget hal
    subst hv
    cases v_inner with
    | none =>
        have hall : BC.Value.AllLive Γ (.mutBorrow β τ_p τ_c) :=
          ⟨hal.1, hal.2.1, hal.2.2⟩
        exact .deadMutBorrow rfl
          (BC.Forgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
    | some w =>
        have hall : BC.Value.AllLive Γ (.mutBorrow β τ_p τ_c) :=
          ⟨hal.1, hal.2.1, hal.2.2.1⟩
        exact .deadMutBorrow rfl
          (BC.Forgettable.addLive hfresh
            (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
  case mutLoan =>
    intro inside v ℓ β₀ β τ_f τs hv hforget hal
    subst hv
    have hlatest : BC.Value.AllLive Γ (latestFuture τ_f τs) :=
      BC.Value.AllLive.latestFuture hal.2.2.1 hal.2.2.2
    have hall :
        BC.Value.AllLive Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      ⟨hal.2.1, hlatest⟩
    exact .mutLoan rfl
      (BC.Forgettable.addLive hfresh
        (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
  case virtualMutLoan =>
    intro inside v v_inner β₀ β τ_f τs hv hforget
      hinner ih hal
    subst hv
    have hlatest : BC.Value.AllLive Γ (latestFuture τ_f τs) :=
      BC.Value.AllLive.latestFuture hal.2.2.2.1 hal.2.2.2.2
    have hall :
        BC.Value.AllLive Γ
          (.mutLoan (some β) (latestFuture τ_f τs)) :=
      ⟨hal.2.1, hlatest⟩
    exact .virtualMutLoan rfl
      (BC.Forgettable.addLive hfresh
        (BC.Value.AllLive.not_mem_lifetimes hfresh hall) hforget)
      (ih hal.2.2.1)
  case fakeMutLoan =>
    intro inside v v_inner β hv hallow hinner ih hal
    subst hv
    exact .fakeMutLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih hal.2)
  case shrLoan =>
    intro inside v v_inner ℓ β hv hallow hinner ih hal
    subst hv
    exact .shrLoan rfl
      (hallow.imp_right (BC.LftDead.addLive_of_ne hfresh
        (BC.LftLiveOpt.ne_fresh hfresh hal.1)))
      (ih hal.2)
  case shrBorrow =>
    intro inside v ℓ P β₀ τ₀ β τ hv _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intro inside v β τ v_inner hv _
    exact .deadShrBorrow hv
  case box =>
    intro inside v v_inner hv hinner ih hal
    subst hv
    exact .box rfl (ih hal)
  case bot =>
    intro inside v v_inner τ hv _
    exact .bot hv
  case a => exact hal

theorem Value.WellFormed.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Lifetime} {v : Value}
    (hfresh : Γ.fresh α)
    (hfrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Value.WellFormed D Δ Γ v) :
    Value.WellFormed D Δ (Γ.addLive α) v := by
  have key : ∀ n (v : Value), sizeOf v < n →
      Value.AllValidLifetimes Γ v →
      Value.WellFormed D Δ Γ v →
      Value.WellFormed D Δ (Γ.addLive α) v := by
    intro n
    induction n with
    | zero =>
        intro v hsize
        omega
    | succ n ih =>
        intro v hsize hal h
        cases v with
        | lit => trivial
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozenInner, hwfτ⟩ := h
            obtain ⟨τ_v, hto, hsub⟩ := htype
            simp only [Value.AllValidLifetimes] at hal
            refine ⟨τ, hlookup,
              ih v (by simp_all; omega) hal hwfInner,
              ⟨τ_v, hto, ?_⟩,
              hfrozenInner.mono (by
                intro β hβ
                exact hβ),
              hwfτ.1,
              fun inside hinside =>
                Forgettable.addLive hfresh hal (hwfτ.2 inside hinside)⟩
            exact BC.Subtype.addLive hfresh
              (BC.Value.AllLive.not_mem_lifetimes hfresh
                (toBC_allLive hal hto))
              (BC.Value.AllFrozen.not_mem_lifetimes hfresh
                (hfrozen hlookup))
              hsub
        | tuple vs =>
            exact Values.WellFormed.of_get (fun i hi =>
              ih vs[i] (by
                have hlt := Value.getElem_size_lt vs i hi
                omega)
                (Values.AllValidLifetimes.get hal i hi)
                (Values.WellFormed.get h i hi))
        | adt T n? cns αs τs βs τs' vs =>
            simp only [Value.WellFormed] at h ⊢
            simp only [Value.AllValidLifetimes] at hal
            obtain ⟨⟨hlookup, hβ, hτ', hsub, hmatch⟩, hvs, hwfA, hwfA'⟩ := h
            refine ⟨⟨hlookup, hβ, hτ', ?_, ?_⟩,
              Values.WellFormed.of_get (fun i hi => ?_), hwfA, hwfA'⟩
            · refine BC.Subtype.addLive hfresh
                (BC.Value.not_mem_adt_lifetimes_of_get
                  (fun β hβ => BC.LftLiveOpt.ne_fresh hfresh (hal.1 β hβ))
                  (fun i hi => BC.Value.AllLive.not_mem_lifetimes hfresh
                    (hal.2.1 τs[i] (List.getElem_mem hi))))
                (BC.Value.not_mem_adt_lifetimes_of_get
                  (fun β hβ =>
                    BC.LftLiveOpt.ne_fresh hfresh (hal.2.2.1 β hβ))
                  (fun i hi => BC.Value.AllLive.not_mem_lifetimes hfresh
                    (hal.2.2.2.1 τs'[i] (List.getElem_mem hi))))
                hsub
            · obtain ⟨m, hmeq, hmlt, hrest⟩ := hmatch
              refine ⟨m, hmeq, hmlt, fun τf hτf => ?_⟩
              obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
              refine ⟨hlen, hcompat, fun hc k hk hk' => ?_⟩
              obtain ⟨τ_v, hto, hsubk⟩ := htype hc k hk hk'
              refine ⟨τ_v, hto, ?_⟩
              -- the shared view keeps `α` away from `β̄?` and `τ̄'`, and
              -- instantiation introduces no lifetime of its own, so `α`
              -- does not occur in the declared field type either
              have hadtLive : α ∉ (BC.Value.adt T βs τs').lifetimes :=
                BC.Value.not_mem_adt_lifetimes_of_get
                  (fun β hβ =>
                    BC.LftLiveOpt.ne_fresh hfresh (hal.2.2.1 β hβ))
                  (fun i hi => BC.Value.AllLive.not_mem_lifetimes hfresh
                    (hal.2.2.2.1 τs'[i] (List.getElem_mem hi)))
              exact BC.Subtype.addLive hfresh
                (BC.Value.AllLive.not_mem_lifetimes hfresh
                  (toBC_allLive
                    (Values.AllValidLifetimes.get hal.2.2.2.2 k hk) hto))
                (BC.Value.not_mem_fieldTypes_lifetimes hτf hadtLive k hk')
                hsubk
            · refine ih vs[i] ?_
                (Values.AllValidLifetimes.get hal.2.2.2.2 i hi)
                (Values.WellFormed.get hvs i hi)
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
        | mutLoan ℓ α₀ β τ_f τs =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.1,
              subtypeSequence.addLive hfresh hal.2.2.1
                hal.2.2.2 h.2.1,
              h.2.2.1, h.2.2.2⟩
        | mutBorrow ℓ α₀ β τ_p v =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.1) h.1,
              h.2.1,
              ih v (by simp_all; omega) hal.2.2.2 h.2.2.1,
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
                  h.2.2.1,
                  Forgettable.addLive hfresh hal.2.2.2 h.2.2.2.1,
                  ih v (by simp_all; omega) hal.2.2.2 h.2.2.2.2.1,
                  h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ β v τ_f τs =>
            have hty := h.2.2.1
            obtain ⟨τ_v, hto, hsub⟩ := hty
            have hτ_v := toBC_allLive hal.2.2.1 hto
            have hsub' := BC.Subtype.addLive
              (BC.LftCtx.fresh_kill hfresh)
              (BC.Value.AllLive.not_mem_lifetimes
                hfresh hτ_v)
              (BC.Value.AllLive.not_mem_lifetimes
                hfresh hal.2.2.2.1) hsub
            rw [← BC.LftCtx.addLive_kill
              (BC.LftLiveOpt.ne_fresh hfresh hal.1)] at hsub'
            exact ⟨ih v (by simp_all; omega) hal.2.2.1 h.1,
              BC.LftLe.addLive_of_ne hfresh
                (BC.LftLiveOpt.ne_fresh hfresh hal.1) h.2.1,
              ⟨τ_v, hto, hsub'⟩,
              subtypeSequence.addLive hfresh hal.2.2.2.1
                hal.2.2.2.2 h.2.2.2.1,
              Forgettable.addLive hfresh hal.2.2.1 h.2.2.2.2.1,
              h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        | fakeMutLoan β v =>
            exact ih v (by simp_all; omega) hal.2 h
        | shrLoan ℓ β v =>
            exact ih v (by simp_all; omega) hal.2 h
        | shrBorrow ℓ P α₀ τ₀ β τ =>
            exact ⟨BC.LftLe.addLive_of_ne hfresh
              (BC.LftLiveOpt.ne_fresh hfresh hal.2.2.1) h.1,
              BC.SharedSubtype.addLive hfresh
                (BC.Value.AllLive.not_mem_lifetimes hfresh hal.2.1)
                (BC.Value.AllLive.not_mem_lifetimes hfresh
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
                  Forgettable.addLive hfresh hal.2.2 h.2.2.1,
                  ih v (by simp_all; omega) hal.2.2 h.2.2.2.1,
                  h.2.2.2.2⟩
        | box v =>
            exact ih v (by simp_all; omega) hal h
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v =>
                exact ⟨Forgettable.addLive hfresh hal h.1,
                  h.2.1, ih v (by simp_all; omega) hal h.2.2.1,
                  h.2.2.2⟩
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) hal h

/-- **Dropping a mutable loan on the source of a shared subtyping.**

`SharedSubtype-MutableLoan-Right` makes `τ ≤ˢ mut_loan α τ` derivable, so this is
morally an instance of transitivity.  It is proved instead by recursion on the
target, because `SharedSubtype.trans` needs the source to be well formed and the
callers below only carry lifetime validity.  Only
`SharedSubtype-MutableLoan-Right` and `-SharedLoan-Right` recurse, and both strip
a constructor off the target. -/
theorem BC.SharedSubtype.mutLoan_source_inv {Δ : TyVarCtx}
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
    (hτ : BC.Value.AllLive Γ' τ)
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
          (BC.Values.AllLive.get hτ i (by omega)))
  | mutBorrow heq hty hle hc _ ih =>
      subst heq
      subst hty
      exact .mutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        hc (ih hfreshΓ hfreshΓ' hv.2.2.2 hτ.2.2)
  | adt heq hty hshared =>
      subst heq
      subst hty
      rename_i T n? cns αs βs τs τs' αs' τs'' vs
      simp only [Value.AllValidLifetimes] at hv
      obtain ⟨hα', hτ'⟩ := BC.Value.not_mem_adt_lifetimes_get
        (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ)
      refine .adt rfl rfl (BC.SharedSubtype.addLive hfreshΓ ?_ ?_ hshared)
      · exact BC.Value.not_mem_adt_lifetimes_of_get
          (fun β hβ => BC.LftLiveOpt.ne_fresh hfreshΓ' (hv.1 β hβ))
          (fun i hi => BC.Value.AllLive.not_mem_lifetimes hfreshΓ'
            (hv.2.1 τs[i] (List.getElem_mem hi)))
      · exact BC.Value.not_mem_adt_lifetimes_of_get hα' hτ'
  | cons heq hty hshared hlen hfields ih =>
      subst heq
      subst hty
      rename_i T n_c cns αs βs τs τs' αs' τs'' vs μs
      simp only [Value.AllValidLifetimes] at hv
      obtain ⟨hα', hτ', hμ⟩ := BC.Value.not_mem_cons_lifetimes_get
        (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ)
      refine .cons rfl rfl (BC.SharedSubtype.addLive hfreshΓ ?_ ?_ hshared)
        hlen (fun k hk => ?_)
      · exact BC.Value.not_mem_adt_lifetimes_of_get
          (fun β hβ => BC.LftLiveOpt.ne_fresh hfreshΓ' (hv.1 β hβ))
          (fun i hi => BC.Value.AllLive.not_mem_lifetimes hfreshΓ'
            (hv.2.1 τs[i] (List.getElem_mem hi)))
      · exact BC.Value.not_mem_adt_lifetimes_of_get hα' hτ'
      · exact ih k hk hfreshΓ hfreshΓ'
          (Values.AllValidLifetimes.get hv.2.2.2.2 k hk)
          (BC.Values.AllLive.get hτ.2.2 k (by omega))
  | deadMutBorrow heq hty hle hc hshared =>
      subst heq
      subst hty
      rename_i β γ τ_p τ'_p τ_c τ'_c v_inner
      have hτ_c : BC.Value.AllLive Γ' τ_c := by
        cases v_inner with
        | none => exact hv.2.2
        | some w => exact hv.2.2.1
      exact .deadMutBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        hc (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ_c)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ.2.2)
          hshared)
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
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hv.2.1)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ.2)
          hshared)
  | deadShrBorrow heq hty hle hshared =>
      subst heq
      subst hty
      rename_i β γ τ_b τ' v_inner
      have hτ_b : BC.Value.AllLive Γ' τ_b := by
        cases v_inner with
        | none => exact hv.2
        | some w => exact hv.2.1
      exact .deadShrBorrow rfl rfl
        (BC.LftLe.addLive_of_ne hfreshΓ
          (BC.LftLiveOpt.ne_fresh hfreshΓ' hτ.1) hle)
        (BC.SharedSubtype.addLive hfreshΓ
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ_b)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ.2)
          hshared)
  | deadShrBorrowSkip heq _ ih =>
      subst heq
      exact .deadShrBorrowSkip rfl
        (ih hfreshΓ hfreshΓ' hv.2.2 hτ)
  | mutLoan heq hle hmem hshared =>
      subst heq
      rename_i ℓ α₀ β γ τ_f τ_view τs
      have hview : BC.Value.AllLive Γ' τ_view := by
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
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hview)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ) hinner
        exact .mutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hview]
        exact .mutLoan rfl
          (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hfreshΓ hsource
            (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ)
            hshared)
  | virtualMutLoan heq hle hmem hshared =>
      subst heq
      rename_i α₀ β γ v_inner τ_f τ_view τs
      have hview : BC.Value.AllLive Γ' τ_view := by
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
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hview)
          (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ) hinner
        exact .virtualMutLoan rfl hle' hmem
          (.mutLoanDeadLeft rfl rfl hdead hinner')
      · have hsource :
            α ∉ (BC.Value.mutLoan γ τ_view).lifetimes := by
          simp [BC.Value.lifetimes, hγ,
            BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hview]
        exact .virtualMutLoan rfl
          (BC.LftLe.addLive_of_ne hfreshΓ hsourceNe hle) hmem
          (BC.SharedSubtype.addLive hfreshΓ hsource
            (BC.Value.AllLive.not_mem_lifetimes hfreshΓ' hτ)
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
theorem SharedSubtypeVT.addLive {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Lifetime} {v : Value} {τ : BC.Value}
    (hfresh : Γ.fresh α)
    (hv : Value.AllValidLifetimes Γ v)
    (hτ : BC.Value.AllLive Γ τ)
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ (Γ.addLive α) v τ :=
  SharedSubtypeVT.addLiveAux hfresh hfresh hv hτ h

theorem relatedMutb.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Value}
    (hfresh : Γ.fresh α)
    (hf : BC.Value.AllLive Γ τ_f)
    (hp : BC.Value.AllLive Γ τ_p)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ (Γ.addLive α) α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, BC.Subtype.addLive hfresh
    (BC.Value.AllLive.not_mem_lifetimes hfresh hp)
    (BC.Value.AllLive.not_mem_lifetimes hfresh hf) h.2⟩

theorem Env.AnonDroppable.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {α : Lifetime} (hfresh : Γ.fresh α)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ (Γ.addLive α) Ω := by
  intro b v hmem hb
  exact Forgettable.addLive hfresh (hwf.allLive (b, v) hmem)
    (h hmem hb)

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

theorem Env.WellFormedAndLive.addLive {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
      mlUnique := h.mlUnique
      mbUnique := h.mbUnique
      slUnique := h.slUnique
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact Value.WellFormed.addLive hfresh h.tyVarsFrozen
      (h.allLive p hp)
      (h.bindingsWf p hp)
  · intro π_l ℓ α_l₀ α_l τ_f τs hloan
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel⟩ := h.mlToMb hloan
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj,
      relatedMutb.addLive hfresh hall.2.2.1 halb.2.2.1 hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hborrow
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel⟩ := h.mbToMl hborrow
    have hall := h.allLive_read hloan
    have halb := h.allLive_read hborrow
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj,
      relatedMutb.addLive hfresh hall.2.2.1 halb.2.2.1 hrel⟩
  · intro π_b ℓ P α₀ τ₀ β τ hborrow
    obtain ⟨π_l, π', γ, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hborrow
    have halb := h.allLive_read hborrow
    have hall := h.allLive_read hloan
    have hv' := PlaceEval.allValidLifetimes
      (fun hread => h.allLive_read hread) hall.2 hpe
    have hα₀ : (some α₀ : Option Lifetime) ≠ some α :=
      BC.LftLiveOpt.ne_fresh hfresh halb.1
    exact ⟨π_l, π', γ, v_l, v', hloan,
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
  ⟨⟨Env.WellFormedAndLive.addLive hfresh h.1.1,
    Env.AnonDroppable.addLive hfresh h.1.1 h.1.2⟩, h.2⟩

end BorrowCheck.LLBCA
