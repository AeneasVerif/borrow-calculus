/-
  BorrowCheck.BC.Proofs.Ghost.Collapse — the collapse map of a pointer call with
  a ghost lifetime, and the transports of the BC `Eval-Call` premises on the type
  arguments to their collapse instances (obstacle N4 of `reports/ghost-phase0.md`).

  At a pointer call with ghost `γ`, machine context `Θ` (`Γ₀`, or `Γ₁ = freeze(Γ₀)`)
  and typing context `Φ = Θ♭`, the planned rules `Eval-CallPtr-Body-Return` /
  `-Stop` (R1) instantiate each type parameter with the *collapse* of the stored
  type argument: every lifetime dead in `Φ` (`∅` included) is replaced by `γ`,
  `collapse_{Φ,γ}(τ) = {∅ ↦ γ}(end_Φ(τ))` (`Value.collapse_eq_endDead`). It is a
  proof-only definition here (`Value.collapse`); R1 will introduce it in the rules.

  The abstract requirements on `(Θ, Φ, γ)` are collected in `CollapseCtx`: `Φ` is
  weaker than `Θ`, `γ` is live in `Θ`, dead in `Φ`, and below every lifetime live
  in `Φ`. Under them:

  * `CollapseCtx.lftLe`: the collapse keeps every ordering of `Θ` (in particular
    the constraints of the callee, as `Eval-Call` checks them);
  * `CollapseCtx.liveNonempty`: every collapsed lifetime is live in `Θ`, so
    `Value.AllLiveLifetimes.collapse` (`Eval-Call`: `Γ ⊢ live(τ_j)`) and
    `Value.CallableAt.collapse` (`Eval-Call`: the callable clause; the source is
    the LLBCα callability "with `∅` live");
  * `Value.WellFormed.collapse`, `Value.CallFrag.isMoveable_mapNoLayout`
    (`Eval-Call`: `wf(τ_j)`, the move clause; lifetime-insensitive);
  * `Value.CallableAt.collapse_equiv`: in the typing context `Φ` the collapse is a
    dead move (WP2), so the collapse instance and the type argument are subtypes
    of each other there (argument typing `has_type(Γ₀♭, …)`).

  The forget clause is transported in `LLBCA/Proofs/Ghost/CollapseForget.lean`,
  from the γ-clause of the function-pointer invariant.
-/
module

public import BorrowCheck.BC.Proofs.Ghost.DeadRename
public import BorrowCheck.BC.Proofs.Ghost.GhostCtx
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.LftMapTransport

@[expose] public section

namespace BorrowCheck.BC

open Classical

/-! ### The collapse map -/

/-- The collapse map of a pointer call with ghost `γ` in the typing context `Φ`:
    every lifetime dead in `Φ` (`∅` included) is sent to `γ`. Proof-only (R1). -/
noncomputable def collapseLft (Φ : LftCtx) (γ : Lifetime) (a : Option Lifetime) :
    Option Lifetime :=
  if LftDead Φ a then some γ else a

/-- `collapse_{Φ,γ}(τ)`: the type `τ` in which every lifetime dead in `Φ` (`∅`
    included) is replaced by `γ`, outside the layout annotations (as
    `Value.endDeadLifetimes`). Proof-only (R1). -/
noncomputable def Value.collapse (Φ : LftCtx) (γ : Lifetime) (τ : Value) : Value :=
  τ.mapOptLifetimesNoLayout (collapseLft Φ γ)

theorem collapseLft_of_dead {Φ : LftCtx} {γ : Lifetime} {a : Option Lifetime}
    (h : LftDead Φ a) : collapseLft Φ γ a = some γ := by
  simp [collapseLft, h]

theorem collapseLft_of_not_dead {Φ : LftCtx} {γ : Lifetime} {a : Option Lifetime}
    (h : ¬ LftDead Φ a) : collapseLft Φ γ a = a := by
  simp [collapseLft, h]

@[simp] theorem collapseLft_none (Φ : LftCtx) (γ : Lifetime) : collapseLft Φ γ none = some γ :=
  collapseLft_of_dead .empty

/-- The collapse is the planned R1 form `{∅ ↦ γ}(end_Φ(τ))`. -/
theorem Value.collapse_eq_endDead (Φ : LftCtx) (γ : Lifetime) (τ : Value) :
    τ.collapse Φ γ =
      (τ.endDeadLifetimes Φ).mapOptLifetimesNoLayout (fun a => some (a.getD γ)) := by
  unfold Value.collapse Value.endDeadLifetimes
  rw [Value.mapOptLifetimesNoLayout_comp]
  congr 1
  funext a
  by_cases ha : LftDead Φ a
  · simp [collapseLft, ha]
  · rcases a with _ | x
    · exact absurd .empty ha
    · simp [collapseLft, ha]

/-! ### Requirements on the call contexts -/

/-- The requirements on the machine context `Θ`, the typing context `Φ` and the
    ghost `γ` of a pointer call under which the collapse transports hold.
    Proof-only. Instance: `CollapseCtx.freshBelow` (`LLBCA/Proofs/Ghost/GhostFresh.lean`),
    `Θ = Γ_γ`, `Φ = kill(Γ_γ, G ∪ {γ})`. -/
structure CollapseCtx (Θ Φ : LftCtx) (γ : Lifetime) : Prop where
  /-- the typing context is weaker than the machine context -/
  le : Ctx.Le Θ Φ
  /-- the ghost is live in the machine context -/
  live : LftLive Θ γ
  /-- …and dead in the typing context -/
  dead : LftDead Φ (some γ)
  /-- the ghost is below every lifetime live in the typing context -/
  below : ∀ x, LftLive Φ x → LftLe Θ (some γ) (some x)

namespace CollapseCtx

variable {Θ Φ : LftCtx} {γ : Lifetime}

/-- The typing context of a machine context `Θ` with ghost set `G ∋ γ`, `γ` live in
    `Θ` and below every lifetime live in `kill(Θ, G)`. -/
theorem of_killSet {G : Finset Lifetime} (hγG : γ ∈ G) (hγ : LftLive Θ γ)
    (hbelow : ∀ x, LftLive (Θ.killSet G) x → LftLe Θ (some γ) (some x)) :
    CollapseCtx Θ (Θ.killSet G) γ :=
  ⟨Ctx.Le.killSet_self Θ G, hγ, LftDead.killSet_mem Θ hγG, hbelow⟩

/-- A lifetime not dead in the typing context is live in the machine context. -/
theorem live_of_not_dead (hc : CollapseCtx Θ Φ γ) {x : Lifetime}
    (hx : ¬ LftDead Φ (some x)) : LftLive Θ x := by
  by_contra hn
  exact hx (hc.le.2 x hn)

/-- **Every collapsed lifetime is live in the machine context.** -/
theorem liveNonempty (hc : CollapseCtx Θ Φ γ) (a : Option Lifetime) :
    LftLiveNonempty Θ (collapseLft Φ γ a) := by
  by_cases ha : LftDead Φ a
  · rw [collapseLft_of_dead ha]; exact hc.live
  · rw [collapseLft_of_not_dead ha]
    rcases a with _ | x
    · exact absurd .empty ha
    · exact hc.live_of_not_dead ha

/-- **The collapse keeps every ordering of the machine context** (`killSet` is
    downward closed: below a collapsed lifetime, everything is collapsed; a
    non-collapsed lifetime is live in `Φ`, so `γ` is below it). In particular the
    collapsed instantiation satisfies the constraints of the callee in `Θ`, as
    `Eval-Call` requires (`f_d.lifetimeConstraints`). -/
theorem lftLe (hc : CollapseCtx Θ Φ γ) {a b : Option Lifetime} (h : LftLe Θ a b) :
    LftLe Θ (collapseLft Φ γ a) (collapseLft Φ γ b) := by
  by_cases hb : LftDead Φ b
  · have ha : LftDead Φ a := hb.leDead (hc.le.lftLe h)
    rw [collapseLft_of_dead ha, collapseLft_of_dead hb]
    exact .refl rfl
  · rw [collapseLft_of_not_dead hb]
    rcases b with _ | y
    · exact absurd .empty hb
    have hyΦ : LftLive Φ y := by by_contra hn; exact hb (.mem hn)
    by_cases ha : LftDead Φ a
    · rw [collapseLft_of_dead ha]
      exact hc.below y hyΦ
    · rw [collapseLft_of_not_dead ha]
      exact h

/-- The collapse sends every lifetime to a lifetime `γ` or live in `Φ`. -/
theorem collapse_cases (Φ : LftCtx) (γ : Lifetime) (a : Option Lifetime) :
    collapseLft Φ γ a = some γ ∨ ∃ x, collapseLft Φ γ a = some x ∧ LftLive Φ x := by
  by_cases ha : LftDead Φ a
  · exact .inl (collapseLft_of_dead ha)
  · rw [collapseLft_of_not_dead ha]
    rcases a with _ | x
    · exact absurd .empty ha
    · exact .inr ⟨x, rfl, by by_contra hn; exact ha (.mem hn)⟩

/-- A weakening of the machine context keeping its live lifetimes and the
    typing context keeps the requirements (`Γ₁ = freeze(Γ₀)`). -/
theorem mono (hc : CollapseCtx Θ Φ γ) {Θ' : LftCtx} (hle : Ctx.Le Θ Θ')
    (hle' : Ctx.Le Θ' Φ) (hlive : ∀ x, LftLive Θ x → LftLive Θ' x) :
    CollapseCtx Θ' Φ γ :=
  ⟨hle', hlive γ hc.live, hc.dead, fun x hx => hle.lftLe (hc.below x hx)⟩

/-- The requirements hold in the frozen machine context `Γ₁ = freeze(Γ₀)`. -/
theorem freeze (hc : CollapseCtx Θ Φ γ) : CollapseCtx Θ.freeze Φ γ :=
  hc.mono (Ctx.Le.freeze Θ) ((Ctx.Le.of_freeze Θ).trans hc.le) (fun _ hx => hx)

/-- The constraints of a callee, satisfied by an instantiation `αs` in `Θ`, are
    satisfied by its collapse. -/
theorem satisfiesList (hc : CollapseCtx Θ Φ γ) {C : List LftOptConstraint}
    (h : Θ.SatisfiesList C) :
    Θ.SatisfiesList (C.map fun c => ⟨collapseLft Φ γ c.shorter, collapseLft Φ γ c.longer⟩) := by
  intro c hc'
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
  exact hc.lftLe (h c₀ hc₀)

end CollapseCtx

/-! ### Liveness: `all_live` and callability -/

private theorem liveNonempty_fixOn_addLives {Ξ Θ : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Ξ a → LftLiveNonempty Θ (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftLiveOpt (Ξ.addLives βs) a →
      LftLiveNonempty (Θ.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  have hadd : ∀ {b : Option Lifetime}, LftLiveNonempty Θ b →
      LftLiveNonempty (Θ.addLives βs) b := by
    intro b hb
    rcases b with _ | b
    · exact hb.elim
    · exact LftLive.addLives_iff.mpr (Or.inl hb)
  rcases a with _ | b
  · exact hadd (hg none trivial)
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, if_true, LftLiveNonempty]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftLive Ξ b := (LftLive.addLives_iff.mp ha).resolve_right hb
      exact hadd (hg (some b) ha')

private theorem liveNonemptyV_mapFree {Ξ Θ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Ξ a → LftLiveNonempty Θ (g a))
    {α : Option LftVar} (h : LftLiveOptV Ξ α) : LftLiveNonemptyV Θ (LftVar.mapFree g α) := by
  obtain ⟨a, rfl, h⟩ := h
  exact ⟨g a, LftVar.mapFree_ofOpt g a, hg a h⟩

private theorem LftVarConstraint.AllValid.mapFree_live {Ξ Θ : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Ξ a → LftLiveNonempty Θ (g a))
    {C : List LftVarConstraint} (h : LftVarConstraint.AllValid Ξ C) :
    LftVarConstraint.AllLive Θ (LftVarConstraint.mapFree g C) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨α, β, rfl, hα, hβ⟩ := h c₀ hc₀
  refine ⟨g α, g β, ?_, hg α hα, hg β hβ⟩
  simp only [LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]

/-- **Valid lifetimes become live along a map sending valid lifetimes to live
    ones** (outside the layout annotations, which `all_live` does not inspect). -/
theorem Value.AllValidLifetimes.toAllLive_mapNoLayout {Ξ Θ : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Ξ a → LftLiveNonempty Θ (g a)) :
    ∀ (τ : Value), τ.AllValidLifetimes Ξ →
      (τ.mapOptLifetimesNoLayout g).AllLiveLifetimes Θ := by
  suffices h : ∀ (τ : Value) (Ξ Θ : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveOpt Ξ a → LftLiveNonempty Θ (g a)) →
      τ.AllValidLifetimes Ξ → (τ.mapOptLifetimesNoLayout g).AllLiveLifetimes Θ from
    fun τ => h τ Ξ Θ g hg
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_lit]
  case var => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_var]
  case symbolic => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_symbolic]
  case bot => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_bot]
  case tuple =>
    intro τs ih Ξ Θ g hg h
    rw [Value.AllValidLifetimes_tuple] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ Ξ Θ g hg (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Ξ Θ g hg h
    rw [Value.AllValidLifetimes_mutBorrow] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_mutBorrow]
    exact ⟨liveNonemptyV_mapFree hg h.1, ihp Ξ Θ g hg h.2.1, ihc Ξ Θ g hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Ξ Θ g hg h
    rw [Value.AllValidLifetimes_shrBorrow] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_shrBorrow]
    exact ⟨liveNonemptyV_mapFree hg h.1, ih Ξ Θ g hg h.2⟩
  case mutLoan =>
    intro α τ ih Ξ Θ g hg h
    rw [Value.AllValidLifetimes_mutLoan] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_mutLoan]
    exact ⟨liveNonemptyV_mapFree hg h.1, ih Ξ Θ g hg h.2⟩
  case shrLoan =>
    intro α τ ih Ξ Θ g hg h
    rw [Value.AllValidLifetimes_shrLoan] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_shrLoan]
    exact ⟨liveNonemptyV_mapFree hg h.1, ih Ξ Θ g hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Ξ Θ g hg h
    rw [Value.AllValidLifetimes_resLoan] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_resLoan]
    exact ⟨liveNonemptyV_mapFree hg h.1, liveNonemptyV_mapFree hg h.2.1,
      ihp Ξ Θ g hg h.2.2.1, ihc Ξ Θ g hg h.2.2.2.1, ihf Ξ Θ g hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Ξ Θ g hg h
    rw [Value.AllValidLifetimes_resBorrow] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_resBorrow]
    exact ⟨liveNonemptyV_mapFree hg h.1, liveNonemptyV_mapFree hg h.2.1,
      ihp Ξ Θ g hg h.2.2.1, ihf Ξ Θ g hg h.2.2.2⟩
  case box =>
    intro τ ih Ξ Θ g hg h
    rw [Value.AllValidLifetimes_box] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_box]
    exact ih Ξ Θ g hg h
  case adt =>
    intro T αs τs ih Ξ Θ g hg h
    rw [Value.AllValidLifetimes_adt] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_adt]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact liveNonemptyV_mapFree hg (h.1 α hα)
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Ξ Θ g hg (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Ξ Θ g hg h
    rw [Value.AllValidLifetimes_cons] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ Ξ Θ g hg (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Ξ Θ g hg h
    rw [Value.AllValidLifetimes_ifThenElse] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_ifThenElse]
    exact ⟨ih₀ Ξ Θ g hg h.1, ih₁ Ξ Θ g hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Ξ Θ g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Ξ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Θ.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes)) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hfr' := hfr.mono
      (Y := Θ.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes)
      Finset.subset_union_right
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := liveNonempty_fixOn_addLives hg βs
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimesNoLayout (Lifetime.fixOn βs g)).AllLiveLifetimes
          (Θ.addLives βs) →
        ((v.mapOptLifetimesNoLayout g).openBody (βs.map some)).AllLiveLifetimes
          (Θ.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimesNoLayout_fixOn g (τ := v)
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody,
        ← Value.mapOptLifetimesNoLayout_openLft _ _ (Lifetime.fixOn_map βs g)]
      exact hval
    rw [Value.mapOptLifetimesNoLayout, Value.AllLiveLifetimes_fnPtr]
    refine ⟨βs, ?_, ?_, ?_, ?_⟩
    · rw [← Value.mapOptLifetimesNoLayout]
      exact hfr'
    · rw [← LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← LftVarConstraint.mapFree_openBody _ (Lifetime.fixOn_map βs g)]
      exact LftVarConstraint.AllValid.mapFree_live hg' hC
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact hcomp τ' (hlτs τ' hτ') ((ihop 0 (βs.map some)).1 τ' hτ' _ _ _ hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ _ hg' hτ)

/-- **Callability "with `∅` live" becomes callability along a map sending valid
    lifetimes to live ones** (the LLBCα callability of the stored type arguments,
    which reads `∅` as live, gives the BC callability of their instances). -/
theorem Value.CallableAt.toCallable_mapNoLayout {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) {Ξ Θ : LftCtx} {g : Option Lifetime → Option Lifetime},
      (∀ a : Option Lifetime, LftLiveOpt Ξ a → LftLiveNonempty Θ (g a)) →
      τ.CallableAt D Δ (live := LftLiveOpt) Ξ →
      (τ.mapOptLifetimesNoLayout g).Callable D Δ Θ := by
  have hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) :=
    fun ρ _ _ h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.mapOptLifetimesNoLayout]; exact .lit rfl
  case var =>
    intro a Ξ Θ g hg h
    cases h with
    | var he hv => cases he; simp only [Value.mapOptLifetimesNoLayout]; exact .var rfl hv
    | _ => cases ‹_ = _›
  case symbolic | bot | mutLoan | shrLoan | resLoan | resBorrow | ifThenElse =>
    intros
    rename_i h
    cases h with
    | lit he => cases he
    | var he => cases he
    | tuple he => cases he
    | mutBorrow he => cases he
    | shrBorrow he => cases he
    | box he => cases he
    | adt he => cases he
    | cons he => cases he
    | fnPtr he => cases he
  case tuple =>
    intro τs ih Ξ Θ g hg h
    cases h with
    | tuple he hall =>
        cases he
        simp only [Value.mapOptLifetimesNoLayout]
        refine .tuple rfl (fun i hi => ?_)
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem hi) hg (hall i hi)
    | _ => cases ‹_ = _›
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Ξ Θ g hg h
    cases h with
    | mutBorrow he hα hp hc =>
        cases he
        simp only [Value.mapOptLifetimesNoLayout, LftVar.monadLift_eq_ofOpt,
          LftVar.mapFree_ofOpt]
        rw [← LftVar.monadLift_eq_ofOpt]
        exact .mutBorrow rfl (hg _ hα) (ihp hg hp) (ihc hg hc)
    | _ => cases ‹_ = _›
  case shrBorrow =>
    intro α τ ih Ξ Θ g hg h
    cases h with
    | shrBorrow he hα hτ =>
        cases he
        simp only [Value.mapOptLifetimesNoLayout, LftVar.monadLift_eq_ofOpt,
          LftVar.mapFree_ofOpt]
        rw [← LftVar.monadLift_eq_ofOpt]
        exact .shrBorrow rfl (hg _ hα) (ih hg hτ)
    | _ => cases ‹_ = _›
  case box =>
    intro τ ih Ξ Θ g hg h
    cases h with
    | box he hτ => cases he; simp only [Value.mapOptLifetimesNoLayout]; exact .box rfl (ih hg hτ)
    | _ => cases ‹_ = _›
  case adt =>
    intro T αs τs ih Ξ Θ g hg h
    cases h with
    | @adt _ _ _ T_d αs₀ _ he hd hc hαs hτs =>
        injection he with hT hα hτ
        subst hT hα hτ
        simp only [Value.mapOptLifetimesNoLayout, List.map_map, Function.comp_def,
          LftVar.mapFree_ofOpt]
        refine .adt (αs := αs₀.map g) (τs := τs.map (Value.mapOptLifetimesNoLayout g))
          (by simp [List.map_map, Function.comp_def]) hd hc
          (fun i hi => ?_) (fun j hj => ?_)
        · simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact hg _ (hαs i hi)
        · simp only [List.length_map] at hj
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hj) hg (hτs j hj)
    | _ => cases ‹_ = _›
  case cons =>
    intro T n τs υs _ ihυ Ξ Θ g hg h
    cases h with
    | cons he hυs =>
        cases he
        simp only [Value.mapOptLifetimesNoLayout]
        refine .cons rfl (fun k hk => ?_)
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ihυ _ (List.getElem_mem hk) hg (hυs k hk)
    | _ => cases ‹_ = _›
  case fnPtr =>
    intro n C τs τ _ _ ihop Ξ Θ g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Ξ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Θ.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes)) n
    obtain ⟨hτs, hτ⟩ := Value.CallableAt.fnPtr_forall hl h
      (hfr.mono Finset.subset_union_left)
    have hfr' := hfr.mono
      (Y := Θ.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes)
      Finset.subset_union_right
    obtain ⟨-, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := liveNonempty_fixOn_addLives hg βs
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimesNoLayout (Lifetime.fixOn βs g)).Callable D Δ
          (Θ.addLives βs) →
        ((v.mapOptLifetimesNoLayout g).openBody (βs.map some)).Callable D Δ
          (Θ.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimesNoLayout_fixOn g (τ := v)
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody,
        ← Value.mapOptLifetimesNoLayout_openLft _ _ (Lifetime.fixOn_map βs g)]
      exact hval
    simp only [Value.mapOptLifetimesNoLayout]
    refine .fnPtr rfl (by simpa only [Value.mapOptLifetimesNoLayout] using hfr')
      (fun k hk => ?_) ?_
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      have hm := List.getElem_mem hk
      exact hcomp _ (hlτs _ hm) ((ihop 0 (βs.map some)).1 _ hm hg' (hτs _ hm))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 hg' hτ)

/-! ### The collapse transports -/

/-- **`all_live` of a collapse instance** (`Eval-Call`: `Γ ⊢ live(τ_j)`): a type
    argument with valid lifetimes in any context `Ξ` has all-live lifetimes once
    collapsed, in the machine context `Θ`. -/
theorem Value.AllLiveLifetimes.collapse {Θ Φ Ξ : LftCtx} {γ : Lifetime}
    (hc : CollapseCtx Θ Φ γ) {τ : Value} (h : τ.AllValidLifetimes Ξ) :
    (τ.collapse Φ γ).AllLiveLifetimes Θ :=
  Value.AllValidLifetimes.toAllLive_mapNoLayout (fun a _ => hc.liveNonempty a) τ h

/-- **Callability of a collapse instance** (`Eval-Call`: the callable clause): a type
    argument callable "with `∅` live" in any context `Ξ` (the (*) clause of the
    LLBCα function-pointer invariant) is callable once collapsed, in the machine
    context `Θ` — replacing `∅` and the dead lifetimes by the live `γ` only removes
    kill-on-open. -/
theorem Value.CallableAt.collapse {D : DeclCtx} {Δ : TyVarCtx} {Θ Φ Ξ : LftCtx}
    {γ : Lifetime} (hc : CollapseCtx Θ Φ γ) {τ : Value}
    (h : τ.CallableAt D Δ (live := LftLiveOpt) Ξ) :
    (τ.collapse Φ γ).Callable D Δ Θ :=
  Value.CallableAt.toCallable_mapNoLayout τ (fun a _ => hc.liveNonempty a) h

/-- **Well-formedness of a collapse instance** (`Eval-Call`: `wf(τ_j)`). -/
theorem Value.WellFormed.collapse {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Φ : LftCtx} {γ : Lifetime} {τ : Value} (hw : τ.WellFormed D Δ) :
    (τ.collapse Φ γ).WellFormed D Δ :=
  Value.wellFormed_mapOptLifetimesNoLayout hD _ hw

/-- Moveability of a type of the callable fragment does not depend on its
    lifetimes. -/
theorem Value.CallFrag.isMoveable_mapNoLayout {D : DeclCtx} {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) {τ : Value} (hf : τ.CallFrag D)
    (hm : τ.isMoveable D Δ) : (τ.mapOptLifetimesNoLayout g).isMoveable D Δ := by
  induction hf with
  | lit => simp only [Value.mapOptLifetimesNoLayout]; exact .lit rfl
  | var =>
      cases hm with
      | var he hv => cases he; simp only [Value.mapOptLifetimesNoLayout]; exact .var rfl hv
      | _ => cases ‹_ = _›
  | tuple _ ih =>
      cases hm with
      | tuple he hall =>
          cases he
          simp only [Value.mapOptLifetimesNoLayout]
          refine .tuple rfl fun i hi => ?_
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hi) (hall i hi)
      | _ => cases ‹_ = _›
  | box => simp only [Value.mapOptLifetimesNoLayout]; exact .box rfl
  | shrBorrow =>
      simp only [Value.mapOptLifetimesNoLayout, LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .shrBorrow rfl
  | mutBorrow =>
      simp only [Value.mapOptLifetimesNoLayout, LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutBorrow rfl
  | @adt T T_d αs τs hd _ ih =>
      cases hm with
      | @adt _ _ T_d' C αs₀ _ he hd' hmv hall =>
          injection he with hT hα hτ
          subst hT hτ
          simp only [Value.mapOptLifetimesNoLayout, List.map_map, Function.comp_def,
            LftVar.mapFree_ofOpt]
          refine .adt (αs := αs.map g) (τs := τs.map (Value.mapOptLifetimesNoLayout g))
            (by simp [List.map_map, Function.comp_def]) hd' hmv fun j hj hCj => ?_
          simp only [List.length_map] at hj
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hj) (hall j hj hCj)
      | _ => cases ‹_ = _›
  | cons _ ih =>
      cases hm with
      | cons he hall =>
          cases he
          simp only [Value.mapOptLifetimesNoLayout]
          refine .cons rfl fun k hk => ?_
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hk) (hall k hk)
      | _ => cases ‹_ = _›
  | fnPtr => simp only [Value.mapOptLifetimesNoLayout]; exact .fnPtr rfl

/-- **Moveability of a collapse instance** (`Eval-Call`: the move clause), for a
    callable well-formed type argument. -/
theorem Value.isMoveable.collapse {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ))
    {Ξ Φ : LftCtx} {γ : Lifetime} {τ : Value} (hcall : τ.CallableAt D Δ (live := live) Ξ)
    (hw : τ.WellFormed D Δ) (hm : τ.isMoveable D Δ) :
    (τ.collapse Φ γ).isMoveable D Δ :=
  (hcall.callFrag hD hl hw).isMoveable_mapNoLayout _ hm

/-- **In the typing context, a collapse instance is equivalent to the type
    argument** (the collapse is a dead move of `Φ`, WP2): the argument typing of
    the callee, read in `Γ₀♭`, is unchanged by the collapse. -/
theorem Value.CallableAt.collapse_equiv {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map ρ))
    {Ξ Φ : LftCtx} {γ : Lifetime} (hγ : LftDead Φ (some γ)) {τ : Value}
    (hcall : τ.CallableAt D Δ (live := live) Ξ) (hw : τ.WellFormed D Δ) :
    SubtypeEquiv D Δ Φ τ (τ.collapse Φ γ) :=
  Value.CallableAt.deadMove hD hl hcall hw (LftDeadMove.collapse hγ)

end BorrowCheck.BC

end
