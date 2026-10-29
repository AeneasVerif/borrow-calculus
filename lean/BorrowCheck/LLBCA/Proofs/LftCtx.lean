module

public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.FreshBelowExtend

@[expose] public section

/-!
# LLBC^α lifetime contexts

Elementary facts relating an LLBC^α lifetime context `Γ` to its lifetime context
`Γ.toLftCtx` (in which the hidden lifetimes are ordinary live lifetimes) and to the
context `toBC(Γ)` that BC sees.
-/

namespace BorrowCheck.LLBCA

/-- The lifetime context of `kill(Γ, α^?)` is the BC `kill` of the lifetime context
    of `Γ`. -/
@[simp] theorem LftCtx.kill_toLftCtx (Γ : LftCtx) (α : Option BC.Lifetime) :
    (Γ.kill α).toLftCtx = Γ.toLftCtx.kill α := by
  cases α with
  | none => rfl
  | some a => rfl

/-- The lifetime context of `kill(Γ, Α)` is the BC `kill` of the lifetime context of
    `Γ`. -/
@[simp] theorem LftCtx.killSet_toLftCtx (Γ : LftCtx) (Α : Finset BC.Lifetime) :
    (Γ.killSet Α).toLftCtx = Γ.toLftCtx.killSet Α := rfl

/-- Killing a lifetime preserves weakening of the lifetime contexts. -/
theorem LftCtx.ctxLe_kill {Γ Γ' : LftCtx} (h : BC.Ctx.Le Γ Γ') (α : Option BC.Lifetime) :
    BC.Ctx.Le (Γ.kill α) (Γ'.kill α) := by
  rw [LftCtx.kill_toLftCtx, LftCtx.kill_toLftCtx]
  exact h.kill α

/-- Without hidden lifetimes, BC sees the lifetime context itself. -/
theorem LftCtx.toBC_eq_of_hidden_empty {Γ : LftCtx} (h : Γ.hidden = ∅) :
    Γ.toBC = Γ.toLftCtx := by
  apply BC.LftCtx.ext
  · simp [LftCtx.toBC, h]
  · rfl
  · simp [LftCtx.toBC, h]

/-- A lifetime live in `toBC(Γ)` is live in `Γ`. -/
theorem LftCtx.live_of_toBC_live {Γ : LftCtx} {α : BC.Lifetime}
    (h : BC.LftLive Γ.toBC α) : BC.LftLive Γ α :=
  (Finset.mem_sdiff.mp h).1

/-- A lifetime live in `toBC(Γ)` is not hidden. -/
theorem LftCtx.not_hidden_of_toBC_live {Γ : LftCtx} {α : BC.Lifetime}
    (h : BC.LftLive Γ.toBC α) : α ∉ Γ.hidden :=
  (Finset.mem_sdiff.mp h).2

/-- The lifetimes of an LLBC^α lifetime context are those of its lifetime context. -/
theorem LftCtx.lifetimes_eq (Γ : LftCtx) : Γ.lifetimes = Γ.toLftCtx.lifetimes := rfl

/-- A lifetime of an LLBC^α lifetime context is a live lifetime. -/
theorem LftCtx.mem_lifetimes_iff_live {Γ : LftCtx} {x : BC.Lifetime} :
    x ∈ Γ.lifetimes ↔ x ∈ Γ.live :=
  BC.LftCtx.mem_lifetimes_iff_live Γ.toLftCtx

/-- The hidden lifetimes are closed upwards: a lifetime outliving a hidden one is
    hidden. -/
theorem LftCtx.hidden_of_le {Γ : LftCtx} {η : BC.Lifetime} {b : Option BC.Lifetime}
    (hη : η ∈ Γ.hidden) (hle : BC.LftLe Γ (some η) b) : ∃ β, b = some β ∧ β ∈ Γ.hidden := by
  have key : ∀ {a b : Option BC.Lifetime}, BC.LftLe Γ a b →
      ∀ η, a = some η → η ∈ Γ.hidden → ∃ β, b = some β ∧ β ∈ Γ.hidden := by
    intro a b h
    induction h with
    | refl heq =>
        intro η ha hη
        exact ⟨η, heq ▸ ha, hη⟩
    | assum hc =>
        intro η ha hη
        cases ha
        exact ⟨_, rfl, Γ.hiddenConstraints _ hc hη⟩
    | trans _ _ ih₁ ih₂ =>
        intro η ha hη
        obtain ⟨β, hb, hβ⟩ := ih₁ η ha hη
        exact ih₂ β hb hβ
    | deadLe hd =>
        intro η ha hη
        subst ha
        cases hd with
        | mem hn => exact absurd (Γ.hiddenLive hη) hn
  exact key hle η rfl hη

/-- Killing lifetimes none of which is hidden keeps every hidden lifetime. -/
theorem LftCtx.hidden_subset_killSet {Γ : LftCtx} {Α : Finset BC.Lifetime}
    (hhid : Α ∩ Γ.hidden = ∅) : Γ.hidden ⊆ (Γ.killSet Α).hidden := by
  intro η hη
  have hlive : η ∈ (Γ.toLftCtx.killSet Α).live := by
    simp only [BC.LftCtx.killSet, Finset.mem_filter]
    refine ⟨Γ.hiddenLive hη, ?_⟩
    rintro ⟨α, hα, hle⟩
    obtain ⟨β, hb, hβ⟩ := LftCtx.hidden_of_le hη hle
    rw [← Option.some.inj hb] at hβ
    have hmem : α ∈ Α ∩ Γ.hidden := Finset.mem_inter.mpr ⟨hα, hβ⟩
    rw [hhid] at hmem
    exact Finset.notMem_empty _ hmem
  exact Finset.mem_inter.mpr ⟨hη, hlive⟩

/-- A BC lifetime context seen as an LLBC^α lifetime context without hidden
    lifetimes (proof-side helper). -/
def LftCtx.ofBC (Γ : BC.LftCtx) : LftCtx where
  toLftCtx := Γ
  hidden := ∅
  hiddenLive := Finset.empty_subset _
  hiddenFrozen := Finset.empty_inter _
  hiddenConstraints := fun _ _ h => absurd h (Finset.notMem_empty _)

@[simp] theorem LftCtx.ofBC_toLftCtx (Γ : BC.LftCtx) : (LftCtx.ofBC Γ).toLftCtx = Γ := rfl

/-- An ordering of `Γ` from a live lifetime which is not hidden, towards a lifetime which is
    not hidden, holds in `toBC(Γ)`: the hidden lifetimes are sinks
    (`LftCtx.hiddenConstraints`), so no such derivation visits them. -/
theorem LftLe.toBC_of_not_hidden {Γ : LftCtx} {x : BC.Lifetime} {q : Option BC.Lifetime}
    (h : BC.LftLe Γ (some x) q) (hx : BC.LftLive Γ x) (hxh : x ∉ Γ.hidden)
    (hq : ∀ z, q = some z → z ∉ Γ.hidden) : BC.LftLe Γ.toBC (some x) q := by
  have key : ∀ {p q : Option BC.Lifetime}, BC.LftLe Γ p q → ∀ x, p = some x →
      BC.LftLive Γ x → x ∉ Γ.hidden → (∀ z, q = some z → z ∉ Γ.hidden) →
      BC.LftLe Γ.toBC p q := by
    intro p q h
    induction h with
    | refl he =>
        intro _ _ _ _ _
        exact .refl he
    | assum hc =>
        rename_i b
        intro x hx _ hxh hq
        cases hx
        exact .assum (Finset.mem_filter.mpr ⟨hc, hxh, hq b rfl⟩)
    | trans h₁ h₂ ih₁ ih₂ =>
        intro x hx hl hxh hq
        subst hx
        obtain ⟨y, rfl, hy⟩ := h₁.live_right x rfl hl
        have hyh : y ∉ Γ.hidden := by
          intro hyh
          obtain ⟨β, hβq, hβ⟩ := LftCtx.hidden_of_le hyh h₂
          exact hq β hβq hβ
        exact .trans (ih₁ x rfl hl hxh (fun z hz => by cases hz; exact hyh))
          (ih₂ y rfl hy hyh hq)
    | deadLe hd =>
        intro x hx hl _ _
        subst hx
        cases hd with
        | mem hn => exact absurd hl hn
  exact key h x rfl hx hxh hq

/-- `toBC` is monotone for the inclusion of LLBCα lifetime contexts (which keeps the hidden
    lifetimes): the live non-hidden lifetimes and the frozen ones are kept, a dead lifetime
    stays dead (it is below `∅`), and an ordering between non-hidden lifetimes never visits a
    hidden one (`LftLe.toBC_of_not_hidden`). -/
theorem LftCtx.toBC_le {Γ Γ' : LftCtx} (h : Γ.Le Γ') : Γ.toBC.Le Γ'.toBC := by
  obtain ⟨⟨hlive, hfrozen, hle⟩, hhid⟩ := h
  refine ⟨fun α hα => ?_, fun α hα => hfrozen α hα, fun a b hab => ?_⟩
  · obtain ⟨hl, hh⟩ := Finset.mem_sdiff.mp hα
    refine Finset.mem_sdiff.mpr ⟨hlive α hl, ?_⟩
    rw [← hhid]
    exact hh
  · induction hab with
    | refl he => exact .refl he
    | assum hc =>
        obtain ⟨hc, hs, hl⟩ := Finset.mem_filter.mp hc
        refine LftLe.toBC_of_not_hidden (hle _ _ (.assum hc)) (hlive _ (Γ.liveValid _ hc).1)
          (by rw [← hhid]; exact hs) (fun z hz => ?_)
        cases hz
        rw [← hhid]
        exact hl
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        refine .deadLe ?_
        cases hd with
        | empty => exact .empty
        | @mem x hn =>
            by_cases hxh : x ∈ Γ.hidden
            · refine .mem (fun hl' => (Finset.mem_sdiff.mp hl').2 ?_)
              rw [← hhid]
              exact hxh
            · have hnl : x ∉ Γ.live := fun hl => hn (Finset.mem_sdiff.mpr ⟨hl, hxh⟩)
              have h₀ : BC.LftLe Γ' (some x) none := hle _ _ (.deadLe (.mem hnl))
              cases (BC.LftDead.empty).leDead h₀ with
              | mem hn' => exact .mem (fun hl' => hn' (Finset.mem_sdiff.mp hl').1)

/-- An ordering of `toBC(Γ)` from a lifetime which is not hidden holds in `Γ`. -/
theorem LftLe.of_toBC_not_hidden {Γ : LftCtx} {β : BC.Lifetime} {α : Option BC.Lifetime}
    (hβ : β ∉ Γ.hidden) (h : BC.LftLe Γ.toBC (some β) α) : BC.LftLe Γ (some β) α := by
  have key : ∀ {x z : Option BC.Lifetime}, BC.LftLe Γ.toBC x z → ¬ BC.LftDead Γ.toBC x →
      BC.LftLe Γ x z := by
    intro x z h hx
    induction h with
    | refl he => exact .refl he
    | assum hc => exact .assum (Finset.mem_filter.mp hc).1
    | trans h₁ _ ih₁ ih₂ =>
        exact .trans (ih₁ hx) (ih₂ (fun hd => hx (hd.leDead h₁)))
    | deadLe hd => exact absurd hd hx
  by_cases hl : β ∈ Γ.live
  · refine key h (fun hd => ?_)
    cases hd with
    | mem hn => exact hn (Finset.mem_sdiff.mpr ⟨hl, hβ⟩)
  · exact .deadLe (.mem hl)

/-- Killing `Α ∖ hidden(Γ)` in `Γ` is killing `Α` in `toBC(Γ)`: a visible lifetime is below a
    member of `Α` in `toBC(Γ)` exactly when it is below a visible one in `Γ` (an ordering
    between visible lifetimes never visits a hidden one), and no hidden lifetime is below a
    visible one (`LftCtx.hidden_of_le`), so the hidden lifetimes stay live and hidden. -/
theorem LftCtx.toBC_killSet_sdiff_hidden (Γ : LftCtx) (Alpha : Finset BC.Lifetime) :
    (Γ.killSet (Alpha \ Γ.hidden)).toBC = Γ.toBC.killSet Alpha := by
  classical
  -- a visible live lifetime is below a member of `Α` in `toBC(Γ)` iff below a visible one in `Γ`
  have hvis : ∀ β, BC.LftLive Γ β → β ∉ Γ.hidden →
      ((∃ α ∈ Alpha, BC.LftLe Γ.toBC (some β) (some α)) ↔
        ∃ α ∈ Alpha \ Γ.hidden, BC.LftLe Γ (some β) (some α)) := by
    intro β hl hh
    constructor
    · rintro ⟨α, hα, hle⟩
      have hαh : α ∉ Γ.hidden := by
        intro hαh
        have hd : BC.LftDead Γ.toBC (some α) :=
          .mem (fun hl' => (Finset.mem_sdiff.mp hl').2 hαh)
        cases hd.leDead hle with
        | mem hn => exact hn (Finset.mem_sdiff.mpr ⟨hl, hh⟩)
      exact ⟨α, Finset.mem_sdiff.mpr ⟨hα, hαh⟩, LftLe.of_toBC_not_hidden hh hle⟩
    · rintro ⟨α, hα, hle⟩
      obtain ⟨hα, hαh⟩ := Finset.mem_sdiff.mp hα
      exact ⟨α, hα, LftLe.toBC_of_not_hidden hle hl hh (fun z hz => by cases hz; exact hαh)⟩
  -- a hidden lifetime is never below a visible member of `Α ∖ hidden(Γ)`
  have hhid : ∀ η, η ∈ Γ.hidden → ¬ ∃ α ∈ Alpha \ Γ.hidden, BC.LftLe Γ (some η) (some α) := by
    rintro η hη ⟨α, hα, hle⟩
    obtain ⟨β, hβ, hβh⟩ := LftCtx.hidden_of_le hη hle
    cases hβ
    exact (Finset.mem_sdiff.mp hα).2 hβh
  have mlive : ∀ (C : BC.LftCtx) (A : Finset BC.Lifetime) β, β ∈ (C.killSet A).live ↔
      β ∈ C.live ∧ ¬∃ α ∈ A, BC.LftLe C (some β) (some α) := fun _ _ _ => Finset.mem_filter
  have mfrozen : ∀ (C : BC.LftCtx) (A : Finset BC.Lifetime) β, β ∈ (C.killSet A).frozen ↔
      β ∈ C.frozen ∧ ¬∃ α ∈ A, BC.LftLe C (some β) (some α) := fun _ _ _ => Finset.mem_filter
  have mcons : ∀ (C : BC.LftCtx) (A : Finset BC.Lifetime) c, c ∈ (C.killSet A).constraints ↔
      c ∈ C.constraints ∧ ¬∃ γ ∈ A, BC.LftLe C (some c.shorter) (some γ) ∨
        BC.LftLe C (some c.longer) (some γ) := fun _ _ _ => Finset.mem_filter
  have tlive : ∀ (Δ : LftCtx) β, β ∈ Δ.toBC.live ↔ β ∈ Δ.live ∧ β ∉ Δ.hidden :=
    fun _ _ => Finset.mem_sdiff
  have tcons : ∀ (Δ : LftCtx) c, c ∈ Δ.toBC.constraints ↔
      c ∈ Δ.constraints ∧ c.shorter ∉ Δ.hidden ∧ c.longer ∉ Δ.hidden :=
    fun _ _ => Finset.mem_filter
  have kctx : (Γ.killSet (Alpha \ Γ.hidden)).toLftCtx = Γ.toLftCtx.killSet (Alpha \ Γ.hidden) :=
    rfl
  have khid : (Γ.killSet (Alpha \ Γ.hidden)).hidden =
      Γ.hidden ∩ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).live := rfl
  apply BC.LftCtx.ext
  · ext β
    rw [tlive, mlive, tlive, khid, Finset.mem_inter]
    change β ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).live ∧ _ ↔ _
    rw [mlive]
    constructor
    · rintro ⟨⟨hl, hk⟩, hnh⟩
      have hh : β ∉ Γ.hidden := fun hh => hnh ⟨hh, hl, hk⟩
      exact ⟨⟨hl, hh⟩, fun hex => hk ((hvis β hl hh).mp hex)⟩
    · rintro ⟨⟨hl, hh⟩, hk⟩
      exact ⟨⟨hl, fun hex => hk ((hvis β hl hh).mpr hex)⟩, fun hh' => hh hh'.1⟩
  · ext β
    have hfl : β ∈ Γ.frozen → BC.LftLive Γ β := fun hf => Γ.frozenLive hf
    have hfh : β ∈ Γ.frozen → β ∉ Γ.hidden := fun hf hh => by
      have hm : β ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hh, hf⟩
      rw [Γ.hiddenFrozen] at hm
      exact Finset.notMem_empty β hm
    change β ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).frozen ↔ β ∈ (Γ.toBC.killSet Alpha).frozen
    rw [mfrozen, mfrozen]
    constructor
    · rintro ⟨hf, hk⟩
      exact ⟨hf, fun hex => hk ((hvis β (hfl hf) (hfh hf)).mp hex)⟩
    · rintro ⟨hf, hk⟩
      exact ⟨hf, fun hex => hk ((hvis β (hfl hf) (hfh hf)).mpr hex)⟩
  · ext c
    rw [tcons, mcons, tcons, khid, Finset.mem_inter, Finset.mem_inter]
    change (c ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).constraints ∧ _) ↔ _
    rw [mcons, mlive, mlive]
    constructor
    · rintro ⟨⟨hc, hk⟩, hs, hl⟩
      have hsl := (Γ.liveValid c hc).1
      have hll := (Γ.liveValid c hc).2
      have hsh : c.shorter ∉ Γ.hidden := fun hh => hs ⟨hh, hsl, hhid _ hh⟩
      have hlh : c.longer ∉ Γ.hidden := fun hh => hl ⟨hh, hll, hhid _ hh⟩
      refine ⟨⟨hc, hsh, hlh⟩, fun ⟨γ, hγ, hor⟩ => hk ?_⟩
      rcases hor with hle | hle
      · obtain ⟨α, hα, hle'⟩ := (hvis _ hsl hsh).mp ⟨γ, hγ, hle⟩
        exact ⟨α, hα, Or.inl hle'⟩
      · obtain ⟨α, hα, hle'⟩ := (hvis _ hll hlh).mp ⟨γ, hγ, hle⟩
        exact ⟨α, hα, Or.inr hle'⟩
    · rintro ⟨⟨hc, hsh, hlh⟩, hk⟩
      have hsl := (Γ.liveValid c hc).1
      have hll := (Γ.liveValid c hc).2
      refine ⟨⟨hc, fun ⟨γ, hγ, hor⟩ => hk ?_⟩, fun hh => hsh hh.1, fun hh => hlh hh.1⟩
      rcases hor with hle | hle
      · obtain ⟨α, hα, hle'⟩ := (hvis _ hsl hsh).mpr ⟨γ, hγ, hle⟩
        exact ⟨α, hα, Or.inl hle'⟩
      · obtain ⟨α, hα, hle'⟩ := (hvis _ hll hlh).mpr ⟨γ, hγ, hle⟩
        exact ⟨α, hα, Or.inr hle'⟩

/-! ### Reading BC judgements of `toBC(Γ)` in `Γ`

A BC judgement of `toBC(Γ)` whose types mention no hidden lifetime outside their layout
annotations holds in the lifetime context of `Γ`: the two contexts have the same
constraints between non-hidden lifetimes, and a non-hidden lifetime dead in `toBC(Γ)`
is dead in `Γ` (`BC.Subtype.keep` with the non-hidden lifetimes of `toBC(Γ)` and of the
types; the hidden lifetimes met inside the derivation are renamed away). -/

/-- The non-hidden lifetimes of `toBC(Γ)` and of `S`. -/
private def toBCKeep (Γ : LftCtx) (S : Finset BC.Lifetime) : Finset BC.Lifetime :=
  (Γ.live \ Γ.hidden) ∪ (S \ Γ.hidden)

private theorem toBCKeep_live (Γ : LftCtx) (S : Finset BC.Lifetime) :
    Γ.toBC.live ⊆ toBCKeep Γ S :=
  Finset.subset_union_left

private theorem toBCKeep_constraints (Γ : LftCtx) :
    ∀ c ∈ Γ.toBC.constraints, c ∈ Γ.toLftCtx.constraints :=
  fun _ hc => (Finset.mem_filter.mp hc).1

private theorem toBCKeep_dead (Γ : LftCtx) (S : Finset BC.Lifetime) :
    ∀ x ∈ toBCKeep Γ S, x ∉ Γ.toBC.live → x ∉ Γ.toLftCtx.live := by
  intro x hx hnot hlive
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hnot hx
  · exact hnot (Finset.mem_sdiff.mpr ⟨hlive, (Finset.mem_sdiff.mp hx).2⟩)

private theorem toBCKeep_mem {Γ : LftCtx} {S : Finset BC.Lifetime} {x : BC.Lifetime}
    (hS : x ∈ S) (hx : x ∉ Γ.hidden) : x ∈ toBCKeep Γ S :=
  Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hS, hx⟩)

/-- Subtyping in `toBC(Γ)` between types mentioning no hidden lifetime (outside their
    layout annotations) is subtyping in `Γ`. -/
theorem LftCtx.subtype_of_toBC {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {τ₀ τ₁ : BC.Value}
    (h₀ : ∀ x ∈ τ₀.lifetimes, x ∉ Γ.hidden) (h₁ : ∀ x ∈ τ₁.lifetimes, x ∉ Γ.hidden)
    (hw₀ : τ₀.WellFormedL D Δ) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BC.Subtype D Δ Γ.toBC ∅ τ₀ τ₁) : BC.Subtype D Δ Γ ∅ τ₀ τ₁ :=
  BC.Subtype.keep (F := toBCKeep Γ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD
    (toBCKeep_live Γ _) (toBCKeep_constraints Γ) (toBCKeep_dead Γ _)
    (fun _ hβ => absurd hβ (Finset.notMem_empty _))
    (fun x hx => toBCKeep_mem (Finset.mem_union_left _ hx) (h₀ x hx))
    (fun x hx => toBCKeep_mem (Finset.mem_union_right _ hx) (h₁ x hx)) hw₀ hc₀ hc₁ h

/-- Shared subtyping in `toBC(Γ)` between types mentioning no hidden lifetime (outside
    their layout annotations) is shared subtyping in `Γ`. -/
theorem LftCtx.sharedSubtype_of_toBC {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {τ₀ τ₁ : BC.Value}
    (h₀ : ∀ x ∈ τ₀.lifetimes, x ∉ Γ.hidden) (h₁ : ∀ x ∈ τ₁.lifetimes, x ∉ Γ.hidden)
    (hw₀ : τ₀.WellFormedL D Δ) (hc₀ : τ₀.Closed) (hc₁ : τ₁.Closed)
    (h : BC.SharedSubtype D Δ Γ.toBC τ₀ τ₁) : BC.SharedSubtype D Δ Γ τ₀ τ₁ :=
  BC.SharedSubtype.keep (F := toBCKeep Γ (τ₀.lifetimes ∪ τ₁.lifetimes)) hD
    (toBCKeep_live Γ _) (toBCKeep_constraints Γ) (toBCKeep_dead Γ _)
    (fun x hx => toBCKeep_mem (Finset.mem_union_left _ hx) (h₀ x hx))
    (fun x hx => toBCKeep_mem (Finset.mem_union_right _ hx) (h₁ x hx)) hw₀ hc₀ hc₁ h

/-- Forgettability in `toBC(Γ)` of a type mentioning no hidden lifetime (outside its
    layout annotations) is forgettability in `Γ`. -/
theorem LftCtx.forgettable_of_toBC {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {inside : Bool} {τ : BC.Value}
    (hτ : ∀ x ∈ τ.lifetimes, x ∉ Γ.hidden)
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (h : BC.Forgettable D Δ Γ.toBC ∅ inside τ) : BC.Forgettable D Δ Γ ∅ inside τ :=
  BC.Forgettable.keep (F := toBCKeep Γ τ.lifetimes) hD
    (toBCKeep_live Γ _) (toBCKeep_constraints Γ) (toBCKeep_dead Γ _)
    (fun _ hβ => absurd hβ (Finset.notMem_empty _))
    (fun x hx => toBCKeep_mem hx (hτ x hx)) hw hc h

/-- The lifetimes of a type with valid lifetimes in `toBC(Γ)` are not hidden. -/
theorem LftCtx.not_hidden_of_toBC_allValid {Γ : LftCtx} {τ : BC.Value}
    (h : τ.AllValidLifetimes Γ.toBC) : ∀ x ∈ τ.lifetimes, x ∉ Γ.hidden :=
  fun _ hx => (Finset.mem_sdiff.mp (BC.Value.AllValidLifetimes.live_of_mem τ h hx)).2

/-- Killing a dead lifetime leaves an LLBC^α lifetime context unchanged. -/
theorem LftCtx.kill_eq_of_dead {Γ : LftCtx} {α : Option BC.Lifetime}
    (h : BC.LftDead Γ α) : Γ.kill α = Γ := by
  cases α with
  | none => rfl
  | some a =>
      have hk : Γ.toLftCtx.killSet {a} = Γ.toLftCtx := BC.LftCtx.kill_eq_of_dead h
      obtain ⟨Γ₀, hid, hl, hf, hc⟩ := Γ
      simp only [LftCtx.kill, LftCtx.killSet] at hk ⊢
      congr 1
      · rw [hk]
        exact Finset.inter_eq_left.mpr hl

end BorrowCheck.LLBCA

end
