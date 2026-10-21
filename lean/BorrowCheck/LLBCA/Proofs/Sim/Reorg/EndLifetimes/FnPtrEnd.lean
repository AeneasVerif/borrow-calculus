module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillRelEnding
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.EmptyInst
public import BorrowCheck.LLBCA.Proofs.Ghost.ProtectedEnd
public import BorrowCheck.BC.Proofs.LftDropBound

@[expose] public section

/-!
# Ending the lifetimes of a function pointer

Tools for `Value.WellFormed.fnPtr_endLifetimes` (`EndLifetimes/Finish.lean`):
the function-pointer clause of the well-formedness survives `EndValue-FnPtr`.

* Replacing the dead lifetimes by `∅` is an ending (`BC.Value.EndLifetimes.endDead`).
* A constraint endpoint that is dead in the context and not opened behaves as `∅`
  when extending a context (`BC.LftCtx.extend_congr_dead`): the constraints of
  the ended pinned type, opened, extend the context exactly as the original ones.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC

/-! ### Replacing the dead lifetimes by `∅` is an ending -/

private theorem killRels_map_self {Ξ : BC.LftCtx} {f : BC.Value → BC.Value} :
    ∀ {as : List BC.Value}, (∀ a ∈ as, BC.KillRel Ξ a (f a)) → BC.KillRels Ξ as (as.map f)
  | [], _ => trivial
  | a :: as, h => ⟨h a (by simp), killRels_map_self (fun b hb => h b (by simp [hb]))⟩

/-- `{β ↦ ∅ | Ξ ⊢ dead(β)}(τ)` is related to `τ` by `KillRel Ξ`. -/
theorem BC.KillRel.endDead (Ξ : BC.LftCtx) :
    ∀ τ : BC.Value, BC.KillRel Ξ τ (τ.endDeadLifetimes Ξ) := by
  intro τ
  show BC.KillRel Ξ τ (τ.mapOptLifetimesNoLayout Ξ.endLft)
  induction τ using BC.Value.induct with
  | lit l => simp only [BC.Value.mapOptLifetimesNoLayout, BC.KillRel]
  | var a => simp only [BC.Value.mapOptLifetimesNoLayout, BC.KillRel]
  | symbolic s l =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, rfl⟩
  | tuple τs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact killRels_map_self ih
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, ihp, ihc⟩
  | shrBorrow α t ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, ih⟩
  | mutLoan α t ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, ih⟩
  | shrLoan α t ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, ih⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, rfl, ihp, ihc, ihf⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, rfl, ihp, ihf⟩
  | box t ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ih
  | adt T αs τs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, rfl, killRels_map_self ih⟩
  | fnPtr n C τs t ihs ih =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, rfl, killRels_map_self ihs, ih⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, ih₀, ih₁⟩
  | bot t _ =>
      simp only [BC.Value.mapOptLifetimesNoLayout, BC.KillRel]
  | cons T n τs υs _ ihυ =>
      simp only [BC.Value.mapOptLifetimesNoLayout]
      exact ⟨rfl, rfl, rfl, killRels_map_self ihυ⟩

/-- **Replacing the dead lifetimes by `∅` is an ending** (`End`), for a well-formed
    type. -/
theorem BC.Value.EndLifetimes.endDead {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    (Ξ : BC.LftCtx) {τ : BC.Value} (hw : τ.WellFormed D Δ) :
    τ.EndLifetimes D Ξ (τ.endDeadLifetimes Ξ) :=
  FrozenForget.killRel_endLifetimes hD hw (BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ hw)
    (BC.KillRel.endDead Ξ τ)

/-- Making live lifetimes that do not occur in a type does not change which of its
    lifetimes are dead. -/
theorem BC.Value.endDead_addLives {Ξ : BC.LftCtx} {βs : List Lifetime} {τ : BC.Value}
    (hβ : ∀ β ∈ βs, β ∉ τ.allLifetimes) :
    τ.endDeadLifetimes (Ξ.addLives βs) = τ.endDeadLifetimes Ξ := by
  unfold BC.Value.endDeadLifetimes
  refine BC.Value.mapOptLifetimesNoLayout_congr (by simp [BC.LftDead.empty]) τ fun x hx => ?_
  have hxβ : x ∉ βs := fun h => hβ x h hx
  have hiff : BC.LftDead (Ξ.addLives βs) (some x) ↔ BC.LftDead Ξ (some x) := by
    rw [BC.LftDead.some_iff, BC.LftDead.some_iff, BC.LftLive.addLives_iff]
    exact ⟨fun h hl => h (Or.inl hl), fun h hl => hl.elim h fun hm => hxβ hm⟩
  by_cases hd : BC.LftDead Ξ (some x)
  · rw [if_pos (hiff.mpr hd), if_pos hd]
  · rw [if_neg (fun h => hd (hiff.mp h)), if_neg hd]

/-- Ending in a context whose dead lifetimes are dead in `Γ` keeps the orderings
    and the deadness of `Γ`. -/
theorem BC.EndCtx.of_live_sub {Γ Ξ : BC.LftCtx} (h : ∀ a, BC.LftLive Γ a → BC.LftLive Ξ a) :
    BC.EndCtx Γ Γ Ξ := by
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → BC.LftDead Γ α := by
    intro α hα
    cases hα with
    | mem hn => exact .mem fun hg => hn (h _ hg)
    | empty => exact .empty
  refine ⟨fun {α β} hle => ?_, fun {α} hα => ?_⟩
  · by_cases hα : BC.LftDead Ξ α
    · rw [show Ξ.endLft α = none from if_pos hα]
      exact .deadLe .empty
    · rw [show Ξ.endLft α = α from if_neg hα]
      by_cases hβ : BC.LftDead Ξ β
      · rw [show Ξ.endLft β = none from if_pos hβ]
        exact .deadLe ((hdead hβ).leDead hle)
      · rw [show Ξ.endLft β = β from if_neg hβ]
        exact hle
  · by_cases hd : BC.LftDead Ξ α
    · rw [show Ξ.endLft α = none from if_pos hd]
      exact .empty
    · rw [show Ξ.endLft α = α from if_neg hd]
      exact hα

/-! ### Dead constraint endpoints when extending a context -/

/-- Two constraint endpoints agree when extending `Γ` with `βs`: they are equal, or
    both are `∅` or neither live nor opened. -/
def EndpointAgree (Γ : BC.LftCtx) (βs : List Lifetime) (x y : Option Lifetime) : Prop :=
  x = y ∨ ((∀ a, x = some a → a ∉ Γ.live ∧ a ∉ βs) ∧ (∀ a, y = some a → a ∉ Γ.live ∧ a ∉ βs))

/-- Two lists of constraints whose endpoints agree pointwise. -/
def ConstraintsAgree (Γ : BC.LftCtx) (βs : List Lifetime) (C C' : List BC.LftOptConstraint) :
    Prop :=
  ∃ hlen : C.length = C'.length, ∀ i (hi : i < C.length),
    EndpointAgree Γ βs C[i].shorter (C'[i]'(hlen ▸ hi)).shorter ∧
      EndpointAgree Γ βs C[i].longer (C'[i]'(hlen ▸ hi)).longer

theorem ConstraintsAgree.symm {Γ : BC.LftCtx} {βs : List Lifetime}
    {C C' : List BC.LftOptConstraint} (h : ConstraintsAgree Γ βs C C') :
    ConstraintsAgree Γ βs C' C := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨hlen.symm, fun i hi => ?_⟩
  have := h i (hlen ▸ hi)
  refine ⟨?_, ?_⟩
  · rcases this.1 with he | ⟨h₁, h₂⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨h₂, h₁⟩
  · rcases this.2 with he | ⟨h₁, h₂⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨h₂, h₁⟩

/-- A live (or opened) endpoint agrees only with itself. -/
private theorem EndpointAgree.eq_of_live {Γ : BC.LftCtx} {βs : List Lifetime}
    {x y : Option Lifetime} {u : Lifetime} (h : EndpointAgree Γ βs x y) (hx : x = some u)
    (hu : u ∈ Γ.live ∨ u ∈ βs) : y = some u := by
  rcases h with rfl | ⟨h₁, -⟩
  · exact hx
  · obtain ⟨h₁, h₂⟩ := h₁ u hx
    rcases hu with hu | hu
    · exact (h₁ hu).elim
    · exact (h₂ hu).elim

private theorem EndpointAgree.dead_iff {Γ : BC.LftCtx} {βs : List Lifetime} {C : List BC.LftOptConstraint}
    {x y : Option Lifetime} (h : EndpointAgree Γ βs x y) :
    BC.LftDead (Γ.extendPre βs C) x → BC.LftDead (Γ.extendPre βs C) y := by
  intro hx
  rcases h with rfl | ⟨-, h₂⟩
  · exact hx
  · rcases y with _ | b
    · exact .empty
    · obtain ⟨hb₁, hb₂⟩ := h₂ b rfl
      exact .mem fun hm => by
        rcases BC.LftCtx.mem_extendPre_live.mp hm with hm | hm
        · exact hb₁ hm
        · exact hb₂ hm

private theorem ConstraintsAgree.exists {Γ : BC.LftCtx} {βs : List Lifetime}
    {C C' : List BC.LftOptConstraint} (h : ConstraintsAgree Γ βs C C') {c : BC.LftOptConstraint}
    (hc : c ∈ C) : ∃ c' ∈ C', EndpointAgree Γ βs c.shorter c'.shorter ∧
      EndpointAgree Γ βs c.longer c'.longer := by
  obtain ⟨hlen, h⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  exact ⟨_, List.getElem_mem _, h i hi⟩

private theorem LftCtx.extendPre_congr_dead {Γ : BC.LftCtx} {βs : List Lifetime}
    {C C' : List BC.LftOptConstraint} (h : ConstraintsAgree Γ βs C C') :
    Γ.extendPre βs C = Γ.extendPre βs C' := by
  have key : ∀ {C C' : List BC.LftOptConstraint}, ConstraintsAgree Γ βs C C' →
      ∀ u v, (⟨u, v⟩ : BC.LftConstraint) ∈ (Γ.extendPre βs C).constraints →
        (⟨u, v⟩ : BC.LftConstraint) ∈ (Γ.extendPre βs C').constraints := by
    intro C C' h u v huv
    rcases BC.LftCtx.mem_extendPre_constraints huv with hΓ | ⟨⟨c, hc, hu, hv⟩, hul, hvl⟩
    · exact Finset.mem_union_left _ hΓ
    · obtain ⟨c', hc', hs, hl⟩ := h.exists hc
      have hul' := BC.LftCtx.mem_extendPre_live.mp hul
      have hvl' := BC.LftCtx.mem_extendPre_live.mp hvl
      exact BC.LftCtx.mem_extendPre_constraints_of hc' (hs.eq_of_live hu hul')
        (hl.eq_of_live hv hvl') (BC.LftCtx.mem_extendPre_live.mpr hul')
        (BC.LftCtx.mem_extendPre_live.mpr hvl')
  refine BC.LftCtx.ext rfl rfl ?_
  ext ⟨u, v⟩
  exact ⟨key h u v, key h.symm u v⟩

/-- **Dead constraint endpoints behave as `∅` when extending a context.** -/
theorem BC.LftCtx.extend_congr_dead {Γ : BC.LftCtx} {βs : List Lifetime}
    {C C' : List BC.LftOptConstraint} (h : ConstraintsAgree Γ βs C C') :
    Γ.extend βs C = Γ.extend βs C' := by
  have hpre := LftCtx.extendPre_congr_dead h
  have key : ∀ {C C' : List BC.LftOptConstraint}, ConstraintsAgree Γ βs C C' →
      Γ.extendPre βs C = Γ.extendPre βs C' →
      ∀ x, x ∈ Γ.extendKilled βs C → x ∈ Γ.extendKilled βs C' := by
    intro C C' h hpre x hx
    obtain ⟨hxl, c, hc, hs, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨c', hc', hs', hl'⟩ := h.exists hc
    have hxl' := BC.LftCtx.mem_extendPre_live.mp hxl
    refine BC.LftCtx.mem_extendKilled.mpr ⟨hpre ▸ hxl, c', hc', hs'.eq_of_live hs hxl', ?_⟩
    rw [← hpre]
    exact hl'.dead_iff hd
  have hkill : Γ.extendKilled βs C = Γ.extendKilled βs C' := by
    ext x
    exact ⟨key h hpre x, key h.symm hpre.symm x⟩
  rw [BC.LftCtx.extend_eq_killSet, BC.LftCtx.extend_eq_killSet, hpre, hkill]

/-! ### Lifetime bookkeeping -/

/-- The free lifetime of an ended endpoint is a live lifetime of the endpoint. -/
theorem BC.LftVar.freeLifetimes_mapFree_endLft {Ξ : BC.LftCtx} {x : Lifetime}
    {y : Option BC.LftVar} (h : x ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree Ξ.endLft y)) :
    x ∈ BC.LftVar.freeLifetimes y ∧ BC.LftLive Ξ x := by
  rcases y with _ | (b | b)
  · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?, BC.LftVar.ofOpt] at h
  · by_cases hd : BC.LftDead Ξ (some b)
    · simp [BC.LftVar.mapFree, BC.LftCtx.endLft, hd, BC.LftVar.freeLifetimes,
        BC.LftVar.toFree?, BC.LftVar.ofOpt] at h
    · simp only [BC.LftVar.mapFree, BC.LftCtx.endLft, if_neg hd] at h
      simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?, BC.LftVar.ofOpt, Option.map_some,
        Option.toList_some, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at h ⊢
      subst h
      exact ⟨rfl, by simpa using hd⟩
  · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at h

/-- The lifetimes of ended constraints are live lifetimes of the constraints. -/
theorem BC.LftVarConstraint.lifetimes_mapFree_endLft {Ξ : BC.LftCtx} {x : Lifetime}
    {C : List BC.LftVarConstraint}
    (h : x ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.mapFree Ξ.endLft C)) :
    x ∈ BC.LftVarConstraint.lifetimes C ∧ BC.LftLive Ξ x := by
  obtain ⟨c, hc, hx⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rcases hx with hx | hx
  · obtain ⟨h₁, h₂⟩ := BC.LftVar.freeLifetimes_mapFree_endLft hx
    exact ⟨BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl h₁⟩, h₂⟩
  · obtain ⟨h₁, h₂⟩ := BC.LftVar.freeLifetimes_mapFree_endLft hx
    exact ⟨BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr h₁⟩, h₂⟩

/-- **The constraints of an ended function-pointer type** are the original ones
    with their dead free lifetimes replaced by `∅` (`End-FnPtr`). -/
theorem BC.Value.EndLifetimes.fnPtr_constraints {D : BC.DeclCtx} {Ξ : BC.LftCtx} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ out : BC.Value}
    (h : (BC.Value.fnPtr n C τs τ).EndLifetimes D Ξ out) :
    ∃ τs' τ', out = .fnPtr n (BC.LftVarConstraint.mapFree Ξ.endLft C) τs' τ' := by
  cases h with
  | fnPtr hsource hout hfr hΓ' hlen hlen' hends hτs' hend₀ hτ'₀ hcl hC' =>
      injection hsource with hn hC hτs hτ
      subst hn hC hτs hτ hΓ' hout hC'
      rename_i τ'₀ τ''₀ τs' τs'' βs
      refine ⟨τs', τ'₀, ?_⟩
      have hCβ : ∀ β ∈ βs, β ∉ BC.LftVarConstraint.lifetimes C := fun β hβ hm =>
        hfr.not_mem hβ (Finset.mem_union_right _
          (BC.Value.allLifetimes_fnPtr_components.1 β hm))
      have hβ' : ∀ β ∈ βs, β ∉ BC.LftVarConstraint.lifetimes
          (BC.LftVarConstraint.mapFree Ξ.endLft C) := fun β hβ hm =>
        hCβ β hβ (BC.LftVarConstraint.lifetimes_mapFree_endLft hm).1
      congr 1
      show BC.LftVarConstraint.closeBody βs
          ((BC.endConstraints (Ξ.addLives βs)
            (BC.LftVarConstraint.openFree (βs.map some) C)).map BC.LftOptConstraint.toVar) = _
      rw [← FrozenForget.endConstraints_openFree C hCβ hcl,
        BC.LftVarConstraint.closeBody_openBody hfr.2.1 hβ']
  | _ => simp only [reduceCtorEq] at *

/-- Ending the dead lifetimes of an argument in a context with more live lifetimes,
    then in the context, is ending them in the context. -/
theorem BC.LftCtx.endLft_endLft_addLives (K : BC.LftCtx) (βs : List Lifetime)
    (κ : Option Lifetime) : K.endLft ((K.addLives βs).endLft κ) = K.endLft κ := by
  by_cases hd : BC.LftDead (K.addLives βs) κ
  · rw [show (K.addLives βs).endLft κ = none from if_pos hd, BC.LftCtx.endLft_none]
    refine (if_pos ?_).symm
    cases hd with
    | mem hn => exact .mem fun hl => hn (BC.LftLive.addLives_iff.mpr (Or.inl hl))
    | empty => exact .empty
  · rw [show (K.addLives βs).endLft κ = κ from if_neg hd]

/-- Ending the dead lifetimes twice is ending them once. -/
theorem BC.Value.endDead_idem (K : BC.LftCtx) (τ : BC.Value) :
    (τ.endDeadLifetimes K).endDeadLifetimes K = τ.endDeadLifetimes K := by
  unfold BC.Value.endDeadLifetimes
  rw [BC.Value.mapOptLifetimesNoLayout_comp]
  congr 1
  funext α
  by_cases hd : BC.LftDead K α
  · simp only [Function.comp, if_pos hd, if_pos (BC.LftDead.empty (Γ := K))]
  · simp only [Function.comp, if_neg hd]

/-- Ending introduces no lifetime in a list of types. -/
theorem BC.Values.allLifetimes_map_endDead {K : BC.LftCtx} {τs : List BC.Value} {x : Lifetime}
    (h : x ∈ BC.Values.allLifetimes (τs.map (BC.Value.endDeadLifetimes K))) :
    x ∈ BC.Values.allLifetimes τs := by
  rcases BC.Values.mem_foldl_allLifetimes_iff.mp h with h | ⟨v, hv, hxv⟩
  · simp at h
  · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    by_contra hn
    exact not_mem_allLifetimes_endDead (fun h' => hn
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, h'⟩))) hxv

/-- The opened constraints and the opened ended constraints agree when extending a
    context in which the dead lifetimes of the constraints are neither live nor
    opened. -/
theorem constraintsAgree_openFree_endLft {B K : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftVarConstraint}
    (h : ∀ a ∈ BC.LftVarConstraint.lifetimes C, BC.LftDead K (some a) →
      a ∉ B.live ∧ a ∉ βs) :
    ConstraintsAgree B βs (BC.LftVarConstraint.openFree (βs.map some) C)
      (BC.LftVarConstraint.openFree (βs.map some) (BC.LftVarConstraint.mapFree K.endLft C)) := by
  have hend : ∀ y : Option BC.LftVar,
      (∀ a ∈ BC.LftVar.freeLifetimes y, BC.LftDead K (some a) → a ∉ B.live ∧ a ∉ βs) →
      EndpointAgree B βs (BC.LftVar.toFree? (y.bind (BC.LftVar.openLft 0 (βs.map some))))
        (BC.LftVar.toFree? ((BC.LftVar.mapFree K.endLft y).bind
          (BC.LftVar.openLft 0 (βs.map some)))) := by
    intro y hy
    rcases y with _ | (b | b)
    · left
      simp [BC.LftVar.mapFree, BC.LftVar.ofOpt]
    · by_cases hd : BC.LftDead K (some b)
      · right
        have hb := hy b (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hd
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · simp only [Option.bind_some, BC.LftVar.openLft, BC.LftVar.toFree?,
            Option.some.injEq] at ha
          subst ha
          exact hb
        · simp [BC.LftVar.mapFree, BC.LftCtx.endLft, hd, BC.LftVar.ofOpt, BC.LftVar.toFree?] at ha
      · left
        simp only [BC.LftVar.mapFree, BC.LftCtx.endLft, if_neg hd]
        rfl
    · left
      simp only [BC.LftVar.mapFree]
  refine ⟨by simp [BC.LftVarConstraint.openFree, BC.LftVarConstraint.openBody,
    BC.LftVarConstraint.openLft, BC.LftVarConstraint.mapFree], fun i hi => ?_⟩
  have hi' : i < C.length := by
    simpa [BC.LftVarConstraint.openFree, BC.LftVarConstraint.openBody,
      BC.LftVarConstraint.openLft] using hi
  simp only [BC.LftVarConstraint.openFree, BC.LftVarConstraint.openBody,
    BC.LftVarConstraint.openLft, BC.LftVarConstraint.mapFree, List.getElem_map,
    BC.LftVarConstraint.toFree]
  refine ⟨hend _ fun a ha => h a (BC.LftVarConstraint.mem_lifetimes_iff.mpr
      ⟨C[i], List.getElem_mem hi', Or.inl ha⟩),
    hend _ fun a ha => h a (BC.LftVarConstraint.mem_lifetimes_iff.mpr
      ⟨C[i], List.getElem_mem hi', Or.inr ha⟩)⟩

open Classical in
/-- The live lifetimes of an extension are live or opened. -/
theorem BC.LftCtx.live_extend_sub {Γ : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint} {a : Lifetime} (h : BC.LftLive (Γ.extend βs C) a) :
    BC.LftLive (Γ.addLives βs) a := by
  rw [BC.LftLive, BC.LftCtx.extend_eq_killSet] at h
  have h' := (Finset.mem_filter.mp h).1
  exact BC.LftLive.addLives_iff.mpr (BC.LftCtx.mem_extendPre_live.mp h')

/-- Renaming a context placing a fresh lifetime below the live ones, along a
    renaming fixing its live lifetimes. -/
theorem BC.LftCtx.substLifetimes_freshBelow {K : BC.LftCtx} {γ₀ γ : Lifetime}
    (ρ : Lifetime → Lifetime) (hρ : ρ γ₀ = γ) (hfix : ∀ a ∈ K.live, ρ a = a) :
    BC.LftCtx.substLifetimes ρ (K.freshBelow γ₀) = K.freshBelow γ := by
  have hfixF : ∀ a ∈ K.frozen, ρ a = a := fun a ha => hfix a (K.frozenLive ha)
  refine BC.LftCtx.ext ?_ ?_ ?_
  · change (insert γ₀ K.live).image ρ = insert γ K.live
    rw [Finset.image_insert, hρ, Finset.image_congr (g := id) (fun a ha => hfix a ha),
      Finset.image_id]
  · change K.frozen.image ρ = K.frozen
    rw [Finset.image_congr (g := id) (fun a ha => hfixF a ha), Finset.image_id]
  · change (K.constraints ∪ K.live.image (fun l => (⟨γ₀, l⟩ : BC.LftConstraint))).image
        (BC.LftConstraint.substLifetimes ρ) =
      K.constraints ∪ K.live.image (fun l => (⟨γ, l⟩ : BC.LftConstraint))
    rw [Finset.image_union, Finset.image_image]
    congr 1
    · rw [Finset.image_congr (g := id) (fun c hc => ?_), Finset.image_id]
      have := K.liveValid c hc
      simp only [BC.LftConstraint.substLifetimes, hfix _ this.1, hfix _ this.2, id]
    · refine Finset.image_congr fun l hl => ?_
      simp only [Function.comp, BC.LftConstraint.substLifetimes, hρ, hfix l hl]

/-- `Value.LftsSat` of a conjunction. -/
theorem lftsSat_and {P Q : Option BC.LftVar → Prop} :
    ∀ {τ : BC.Value}, τ.LftsSat P → τ.LftsSat Q → τ.LftsSat (fun α => P α ∧ Q α) := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => intro _ _; trivial
  | tuple τs ih =>
      intro h h'
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h h' ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ) (h' τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h h'
      exact ⟨⟨h.1, h'.1⟩, ihp h.2.1 h'.2.1, ihc h.2.2 h'.2.2⟩
  | shrBorrow α τ ih => intro h h'; exact ⟨⟨h.1, h'.1⟩, ih h.2 h'.2⟩
  | mutLoan α τ ih => intro h h'; exact ⟨⟨h.1, h'.1⟩, ih h.2 h'.2⟩
  | shrLoan α τ ih => intro h h'; exact ⟨⟨h.1, h'.1⟩, ih h.2 h'.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h h'
      exact ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ihp h.2.2.1 h'.2.2.1, ihf h.2.2.2 h'.2.2.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h h'
      exact ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ihp h.2.2.1 h'.2.2.1, ihc h.2.2.2.1 h'.2.2.2.1,
        ihf h.2.2.2.2 h'.2.2.2.2⟩
  | box τ ih => intro h h'; exact ih h h'
  | adt T αs τs ih =>
      intro h h'
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h h' ⊢
      exact ⟨fun α hα => ⟨h.1 α hα, h'.1 α hα⟩, fun τ hτ => ih τ hτ (h.2 τ hτ) (h'.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro h h'
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h h' ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ) (h' υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro h h'
      rw [BC.Value.LftsSat, BC.Values.lftsSat_iff] at h h' ⊢
      exact ⟨fun a ha => ⟨h.1 a ha, h'.1 a ha⟩, fun τ hτ => ihs τ hτ (h.2.1 τ hτ) (h'.2.1 τ hτ),
        ih h.2.2 h'.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h h'
      exact ⟨ih₀ h.1 h'.1, ih₁ h.2 h'.2⟩

/-- **`γ`-instances along a swap.** A `γ₀`-instance of a type in which neither `γ`
    nor `γ₀` occurs, renamed along the swap of `γ` and `γ₀`, is a `γ`-instance. -/
theorem EmptyInst.swap {γ γ₀ : Lifetime} {τ τ' : BC.Value} (hγ : γ ∉ τ.lifetimes)
    (hγ₀ : γ₀ ∉ τ.lifetimes) (h : EmptyInst γ₀ τ τ') :
    EmptyInst γ τ (τ'.substLifetimes (Equiv.swap γ γ₀)) := by
  let ρ : Lifetime → Lifetime := Equiv.swap γ γ₀
  have hρ₀ : ρ γ₀ = γ := Equiv.swap_apply_right γ γ₀
  have hρa : ∀ a, a ≠ γ → a ≠ γ₀ → ρ a = a := fun a h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hP := lftsSat_and ((BC.Value.lftsSat_ne_free_iff τ).mpr hγ)
    ((BC.Value.lftsSat_ne_free_iff τ).mpr hγ₀)
  have key := EmptyInst.mapOpt (γ₁ := γ₀) (γ := γ)
    (P := fun α => α ≠ some (.free γ) ∧ α ≠ some (.free γ₀))
    (g := fun α => α) (t := fun α => α) (m := Option.map ρ) ?hty ?hcon τ τ' hP h
  · rw [BC.Value.mapOptLifetimesNoLayout_id, BC.Value.mapOptLifetimes_id] at key
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact key
  case hty =>
    intro α hα
    rcases α with _ | (a | b)
    · simp [substEmptyLft, BC.LftVar.mapFree, BC.LftVar.ofOpt, BC.Lifetime.substEmpty, hρ₀]
    · have h₁ : a ≠ γ := fun he => hα.1 (by rw [he])
      have h₂ : a ≠ γ₀ := fun he => hα.2 (by rw [he])
      simp [substEmptyLft, BC.LftVar.mapFree, BC.LftVar.ofOpt, BC.Lifetime.substEmpty,
        hρa a h₁ h₂]
    · simp [substEmptyLft, BC.LftVar.mapFree]
  case hcon =>
    intro α e hα he
    rcases hα with rfl | ⟨a, rfl, hα⟩
    · rcases he with rfl | ⟨-, rfl⟩
      · left
        simp [BC.LftVar.mapFree, BC.LftVar.ofOpt]
      · right
        refine ⟨by simp [BC.LftVar.mapFree, BC.LftVar.ofOpt], ?_⟩
        simp [BC.LftVar.mapFree, BC.LftVar.ofOpt, hρ₀]
    · have h₁ : a ≠ γ := fun he => hα.1 (by rw [he])
      have h₂ : a ≠ γ₀ := fun he => hα.2 (by rw [he])
      rcases he with rfl | ⟨he, -⟩
      · left
        simp [BC.LftVar.mapFree, BC.LftVar.ofOpt, hρa a h₁ h₂]
      · cases he

/-! ### The signature condition after ending -/

/-- **The signature condition survives ending the lifetimes** (permissive mode):
    the instantiated signature is ended along (`FunDecl.sig_endLifetimes`), the
    bound lifetimes `β⃗` staying live, and shared subtyping is transported across
    the ending (`SharedSubtype.endLifetimesRec`); the instantiation of the
    callability condition is unchanged (ending twice is ending once). -/
theorem FnPtrSig.endDead {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {K Kg : BC.LftCtx}
    (hctx : BC.EndCtx Kg Kg K) {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn_0 τ'_fn_0 : BC.Value}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hw₀ : BC.Value.WellFormed D Δ.toBC τ_fn_0)
    (h : FnPtrSig D Δ K Kg true f_d τs τ_fn_0) (hend : BC.Value.EndLifetimes D K τ_fn_0 τ'_fn_0) :
    FnPtrSig D Δ K Kg true f_d (τs.map (BC.Value.endDeadLifetimes K)) τ'_fn_0 := by
  obtain ⟨n, C₀, τs_fn, τ', rfl, βs, κs, hfr, hlenκ, hsub, hcall⟩ := h
  obtain ⟨C', τe, τ'', rfl, -⟩ := hend.fnPtr_inv
  have hβ : BC.Fresh βs.length βs K.lifetimes :=
    (hfr.mono Finset.subset_union_left).1 ▸ hfr.mono Finset.subset_union_left
  have hτβ : ∀ β ∈ βs, ∀ τ ∈ τs, β ∉ τ.allLifetimes := fun β hβ τ hτ hm =>
    hfr.not_mem hβ (Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hτ hm))
  have hlτ' : f_d.binders.typeVars.length = τs.length := by
    simp [BC.FunDecl.binders, hlτ]
  have hwfsE : ∀ v ∈ τs.map (BC.Value.endDeadLifetimes K), BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs τ hτ)
  have hok : BC.SubstWfOk D f_d.binders Δ.toBC τs (τs.map (BC.Value.endDeadLifetimes K)) := by
    refine ⟨hD, hlτ', by simpa using hlτ', fun v hv => (hwfs v hv).toL,
      fun v hv => (hwfsE v hv).toL, ?_, fun v hv => (hwfs v hv).closed,
      fun v hv => (hwfsE v hv).closed⟩
    rw [List.map_map]
    exact List.map_congr_left fun τ hτ =>
      ((BC.Value.EndLifetimes.endDead hD K (hwfs τ hτ)).shape).symm
  have hends : ∀ j (hj : j < τs.length), BC.Value.EndLifetimes D (K.addLives βs) τs[j]
      ((τs.map (BC.Value.endDeadLifetimes K))[j]'(by simpa using hj)) := by
    intro j hj
    simp only [List.getElem_map]
    rw [← BC.Value.endDead_addLives (Ξ := K) (fun β hb => hτβ β hb _ (List.getElem_mem hj))]
    exact BC.Value.EndLifetimes.endDead hD _ (hwfs _ (List.getElem_mem hj))
  have hsigEnd := BC.FunDecl.sig_endLifetimes hD hf hβ (κs := κs) hok (by simp) hends
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs κs hlτ hwfs
  refine ⟨n, C', τe, τ'', rfl, βs, BC.endLftArgs (K.addLives βs) κs, hfr.mono ?_,
    by simp [BC.endLftArgs, hlenκ],
    BC.SharedSubtype.endLifetimesRec hD hctx hsub hwsig.toL hsigEnd hend
      hwsig.closed hw₀.closed, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (BC.Values.allLifetimes_map_endDead h)
  · simp only [if_true] at hcall ⊢
    have h₁ : (BC.endLftArgs (K.addLives βs) κs).map K.endLft = κs.map K.endLft := by
      simp only [BC.endLftArgs, List.map_map, Function.comp_def,
        BC.LftCtx.endLft_endLft_addLives]
    have h₂ : (τs.map (BC.Value.endDeadLifetimes K)).map (BC.Value.endDeadLifetimes K) =
        τs.map (BC.Value.endDeadLifetimes K) := by
      simp only [List.map_map, Function.comp_def, BC.Value.endDead_idem]
    rw [h₁, h₂]
    exact hcall

/-! ### The forget clause of a pin after ending (RC-21) -/

/-- `PinForgetCl.changeSig` for a signature whose constraints are the original ones with the
    lifetimes dead in `Ξ` ended, those being dead in the reading context `K`
    (`BC.LftCtx.extend_congr_dead`). -/
theorem PinForgetCl.endConstraints {D : BC.DeclCtx} {Δ : TyVarCtx} {K Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {n : Nat} {sig sig' : BC.Value} {us : List BC.Value}
    (hΞ : ∀ x, BC.LftDead Ξ (some x) → BC.LftDead K (some x))
    (hC : ∀ C₀ τs_s τ_s, sig = .fnPtr n C₀ τs_s τ_s →
      ∃ τs_s' τ_s', sig' = .fnPtr n (BC.LftVarConstraint.mapFree Ξ.endLft C₀) τs_s' τ_s')
    (h : PinForgetCl D Δ K f_d n sig us) : PinForgetCl D Δ K f_d n sig' us := by
  refine h.changeSig (fun C₀ τs_s τ_s hsig => ?_)
  obtain ⟨τs_s', τ_s', hsig'⟩ := hC _ _ _ hsig
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_s) (τ := τ_s)
  rw [← hsig] at hCv
  exact ⟨_, τs_s', τ_s', hsig', fun βs hβ => BC.LftCtx.extend_congr_dead
    (constraintsAgree_openFree_endLft
      (fun a ha hd => ⟨BC.LftDead.some_iff.mp (hΞ a hd), fun hb => (hβ a hb).1 (hCv a ha)⟩))⟩

/-! ### The pin after ending -/

/-- **Ending the dead lifetimes of a pinned function pointer** (`EndValue-FnPtr`; spec § 6 PS-6,
    § 7 `reinst_end`): the pin survives ending the dead lifetimes of the type arguments and of
    the pinned type. The re-instantiated type arguments `τ⃗'_j` are ended along: each occurrence
    of `end_K(τ⃗'_j)` re-instantiates the corresponding occurrence of `end_K(τ⃗_j)`
    (`Value.LftRel.mapNoLayout`, RC-9: the choice is per occurrence); the signature is ended as
    in `FnPtrSig.endDead` (`FunDecl.sig_endLifetimes`) and the `+K` derivation is transported by
    `sharedMixed_endTransportPol` at the concrete ending (`EndRelFix`, `EndQFix`). -/
theorem Pin.endDead {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {K : LftCtx}
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ τ' : BC.Value} {allowDead : Bool}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) (hwτ : BC.Value.WellFormed D Δ.toBC τ)
    (h : Pin D Δ K f τs τ allowDead) (hτ : BC.Value.EndLifetimes D K τ τ') :
    Pin D Δ K f (τs.map (BC.Value.endDeadLifetimes K)) τ' allowDead := by
  obtain ⟨f_d', n, C, τs_k, τ_o, βs, κs, τsθ, hf', rfl, hfr, hlenκ, hlen', hre, hsub, hcall,
    hcl⟩ := h
  obtain rfl : f_d = f_d' := Option.some.inj (hf.symm.trans hf')
  obtain ⟨C', τe, τ'', rfl, -⟩ := hτ.fnPtr_inv
  have hβ : BC.Fresh βs.length βs K.lifetimes :=
    (hfr.mono (Finset.subset_union_left.trans Finset.subset_union_left)).1 ▸
      hfr.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  have hwθ := ReinstDead.wellFormed_list hD hlen' hre hwfs
  have hlτθ : τsθ.length = f_d.typeVars.length := hlen'.trans hlτ
  have hτβ : ∀ β ∈ βs, ∀ τ ∈ τsθ, β ∉ τ.allLifetimes := by
    intro β hβm τ₁ hτ₁ hm
    obtain ⟨τ₀, hτ₀, hr⟩ := ReinstDead.mem hlen' hre hτ₁
    rcases BC.Value.LftRel.allLifetimes (P := fun a => a ∈ K.ghosts) (by
        rintro x x' a (rfl | ⟨-, hx'⟩) rfl
        · exact Or.inl rfl
        · right
          simpa using hx') hr hm with hm | hg
    · exact hfr.not_mem hβm (Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hτ₀ hm))
    · exact hfr.not_mem hβm (Finset.mem_union_left _ (by
        simp [BC.LftCtx.lifetimes, K.ghostsLive hg]))
  have hwfsE : ∀ v ∈ τsθ.map (BC.Value.endDeadLifetimes K), BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwθ τ hτ)
  have hlτ' : f_d.binders.typeVars.length = τsθ.length := by
    simp [BC.FunDecl.binders, hlτθ]
  have hok : BC.SubstWfOk D f_d.binders Δ.toBC τsθ (τsθ.map (BC.Value.endDeadLifetimes K)) := by
    refine ⟨hD, hlτ', by simpa using hlτ', fun v hv => (hwθ v hv).toL,
      fun v hv => (hwfsE v hv).toL, ?_, fun v hv => (hwθ v hv).closed,
      fun v hv => (hwfsE v hv).closed⟩
    rw [List.map_map]
    exact List.map_congr_left fun τ hτ =>
      ((BC.Value.EndLifetimes.endDead hD K (hwθ τ hτ)).shape).symm
  have hends : ∀ j (hj : j < τsθ.length), BC.Value.EndLifetimes D (K.addLives βs) τsθ[j]
      ((τsθ.map (BC.Value.endDeadLifetimes K))[j]'(by simpa using hj)) := by
    intro j hj
    simp only [List.getElem_map]
    rw [← BC.Value.endDead_addLives (Ξ := K) (fun β hb => hτβ β hb _ (List.getElem_mem hj))]
    exact BC.Value.EndLifetimes.endDead hD _ (hwθ _ (List.getElem_mem hj))
  have hsigEnd := BC.FunDecl.sig_endLifetimes hD hf hβ (κs := κs) hok (by simp) hends
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs κs hlτθ hwθ
  have hsub' : SharedSubtypeGhostPol D Δ K (.pm K)
      (f_d.sig βs (BC.endLftArgs (K.addLives βs) κs) (τsθ.map (BC.Value.endDeadLifetimes K)))
      (.fnPtr n C' τe τ'') :=
    BC.MixedEndAux.sharedMixed_endTransportPol hD (Polarity.endLft_fix K) (Polarity.endQ_fix K)
      (Polarity.endProt_fix hD Δ.toBC K) (ε := .pm K) (ε' := .pm K) ⟨rfl, rfl⟩ hsub
      hwsig.toL hwτ.toL hwsig.closed hwτ.closed (BC.EndCtx.refl _) (BC.MixedEndAux.EndLeaf.flat_self _ _)
      ⟨subset_refl _, subset_refl _⟩ hsigEnd hτ
  have hg : ∀ x x' : Option BC.Lifetime,
      (x' = x ∨ (¬ BC.LftLiveNonempty (K.toLftCtx.killSet K.ghosts) x ∧
        x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪ K.ghosts.image some)) →
      (K.toLftCtx.endLft x' = K.toLftCtx.endLft x ∨
        (¬ BC.LftLiveNonempty (K.toLftCtx.killSet K.ghosts) (K.toLftCtx.endLft x) ∧
          K.toLftCtx.endLft x' ∈ ({none} : Finset (Option BC.Lifetime)) ∪
            K.ghosts.image some)) := by
    rintro x x' (rfl | ⟨hx, hx'⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · by_cases hd : BC.LftDead K.toLftCtx x
        · rw [show K.toLftCtx.endLft x = none from if_pos hd]
          exact id
        · rw [show K.toLftCtx.endLft x = x from if_neg hd]
          exact hx
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with rfl | ⟨a, ha, rfl⟩
        · exact Or.inl (BC.LftCtx.endLft_none _)
        · refine Or.inr ⟨a, ha, ?_⟩
          refine (if_neg ?_).symm
          rw [BC.LftDead.some_iff, not_not]
          exact K.ghostsLive ha
  refine ⟨f_d, n, C', τe, τ'', βs, BC.endLftArgs (K.addLives βs) κs,
    τsθ.map (BC.Value.endDeadLifetimes K), hf, rfl, hfr.mono ?_,
    by simp [BC.endLftArgs, hlenκ], by simp [hlen'], ?_, hsub', ?_,
    (PinForgetCl.endDeadArgs (Γ := K.toLftCtx) (n := n) hD (fun _ h => h) hcl).endConstraints
      (fun _ h => h)
      (fun C₀ τs_s τ_s hsig => BC.Value.EndLifetimes.fnPtr_constraints (hsig ▸ hsigEnd))⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (BC.Values.allLifetimes_map_endDead h)
  · intro j hj
    simp only [List.getElem_map]
    have hj' : j < τs.length := by simpa using hj
    exact BC.Value.LftRel.mapNoLayout K.toLftCtx.endLft hg (fun _ _ h => h) (hre j hj')
  · cases allowDead with
    | true =>
        simp only [if_true] at hcall ⊢
        have h₁ : (BC.endLftArgs (K.addLives βs) κs).map K.endLft = κs.map K.endLft := by
          simp only [BC.endLftArgs, List.map_map, Function.comp_def,
            BC.LftCtx.endLft_endLft_addLives]
        have h₂ : (τsθ.map (BC.Value.endDeadLifetimes K)).map (BC.Value.endDeadLifetimes K) =
            τsθ.map (BC.Value.endDeadLifetimes K) := by
          simp only [List.map_map, Function.comp_def, BC.Value.endDead_idem]
        rw [h₁, h₂]
        exact hcall
    | false =>
        simp only [Bool.false_eq_true, if_false] at hcall ⊢
        -- `end_K` drops dead lifetimes only; a `κ` naming a binder `β ∈ β⃗` is kept, and is
        -- bound once the binders are closed (`FunDecl.sig_lftDrop_bound`).
        refine BC.Value.CallableAt.ofLftDrop _ (P := BC.LftLive K.toLftCtx) (fun _ ha => ha)
          hcall (BC.FunDecl.sig_lftDrop_bound (P' := fun a => BC.LftLive K.toLftCtx a ∨ a ∈ βs)
            f_d βs (fun a ha hn => ha.resolve_right hn) (by simp [BC.endLftArgs])
            (fun i hi hi' => ?_) (by simp) (fun i hi hi' => ?_))
        · simp only [BC.endLftArgs, List.getElem_map]
          by_cases hd : BC.LftDead (K.addLives βs) κs[i]
          · exact Or.inl (if_pos hd)
          · refine Or.inr ⟨if_neg hd, fun x hx => ?_⟩
            rw [show (K.addLives βs).endLft κs[i] = κs[i] from if_neg hd] at hx
            have hl : BC.LftLive (K.addLives βs) x := by_contra fun hn =>
              hd (hx ▸ BC.LftDead.some_iff.mpr hn)
            exact BC.LftLive.addLives_iff.mp hl
        · simp only [List.getElem_map]
          have hd := BC.Value.lftDrop_mapOptNoLayout (P := BC.LftLive K.toLftCtx)
            (g := fun α => α) (g' := fun α => if BC.LftDead K.toLftCtx α then none else α)
            (fun o => endLft_lftOptDrop K.toLftCtx o) τsθ[i]
          rw [BC.Value.mapOptLifetimesNoLayout_id] at hd
          exact hd.mono fun a ha => Or.inl ha

/-! ### The function-pointer clause after ending -/

/-- **Ending the lifetimes preserves the well-formedness of a function pointer**
    (`EndValue-FnPtr`): the type arguments' dead lifetimes become `∅`, the visible
    and pinned types are ended. The signature condition is transported by
    `FnPtrSig.endDead` (and `FnPtrSig.validArgs` in the strict mode); the
    instantiation of the (*) conditions is unchanged (ending twice is ending once,
    and in the strict mode the type arguments are valid); the forget clauses are
    transported by `Forgettable.endLifetimesCtx`, the ended constraints of the
    pinned type extending the context exactly as the original ones
    (`LftCtx.extend_congr_dead`); the `γ`-instances are obtained from those at a
    lifetime `γ₀` fresh for everything, renamed along the swap of `γ` and `γ₀`
    (`γ` may be a dead lifetime of the constraints, where the ended constraints
    have `∅`). -/
theorem Value.WellFormed.fnPtr_endDead {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {K : LLBCA.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Value}
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ K Α allowDead)
    (hτ : BC.Value.EndLifetimes D K τ_fn τ'_fn)
    (hτ₀ : BC.Value.EndLifetimes D K τ_fn_0 τ'_fn_0) :
    (Value.fnPtr f (τs.map (BC.Value.endDeadLifetimes K)) τ'_fn τ'_fn_0).WellFormed D Δ K Α
      allowDead := by
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hpin0, hpin, hwτ, hwfs, hsym, hvalid, hmove,
    hforget, hcall, hγ, hw₀, hshape⟩ := hwf
  subst heq
  obtain ⟨τe, τ'', rfl⟩ := BC.Value.EndLifetimes.fnPtr_constraints hτ₀
  have hS : (if allowDead then (τs.map (BC.Value.endDeadLifetimes K)).map
        (BC.Value.endDeadLifetimes K) else τs.map (BC.Value.endDeadLifetimes K)) =
      (if allowDead then τs.map (BC.Value.endDeadLifetimes K) else τs) := by
    cases allowDead with
    | false =>
        simp only [Bool.false_eq_true, if_false] at hvalid ⊢
        exact fnPtrArgs_endDead_self hvalid
    | true =>
        simp only [if_true, List.map_map, Function.comp_def, BC.Value.endDead_idem]
  have hwfsE : ∀ v ∈ τs.map (BC.Value.endDeadLifetimes K), BC.Value.WellFormed D Δ.toBC v := by
    intro v hv
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
    exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs τ hτ)
  have hmapGet : ∀ (j : Nat) (τ_j : BC.Value),
      (τs.map (BC.Value.endDeadLifetimes K))[j]? = some τ_j →
      ∃ τ₀ : BC.Value, τs[j]? = some τ₀ ∧ τ_j = τ₀.endDeadLifetimes K := by
    intro j τ_j hj
    rw [List.getElem?_map] at hj
    cases hτj : τs[j]? with
    | none => simp [hτj] at hj
    | some τ₀ =>
        simp only [hτj, Option.map_some, Option.some.injEq] at hj
        exact ⟨τ₀, rfl, hj.symm⟩
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_fn) (τ := τ')
  -- the pins
  have hpin0E : Pin D Δ K f (τs.map (BC.Value.endDeadLifetimes K))
      (.fnPtr n (BC.LftVarConstraint.mapFree K.endLft C₀) τe τ'') allowDead :=
    Pin.endDead hD hf hlτ hwfs hw₀ hpin0 hτ₀
  refine ⟨f_d, hf, by simpa using hlτ, n, BC.LftVarConstraint.mapFree K.endLft C₀, τe, τ'', rfl,
    hpin0E, Pin.endDead hD hf hlτ hwfs hwτ hpin hτ, hτ.wf_fwd hD hwτ, hwfsE, ?_, ?_, ?_, ?_, ?_, ?_,
    hτ₀.wf_fwd hD hw₀, ?_⟩
  · -- symbols
    intro τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    rw [BC.Value.endDeadLifetimes, BC.Value.symbols_mapOptLifetimesNoLayout]
    exact hsym τ₀ hτ₀
  · -- validity of the instantiation of the mode
    rw [hS]
    exact hvalid
  · -- move clauses
    intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀j, rfl⟩ := hmapGet j τ_j hj
    exact BC.Value.isMoveable.mapOptNoLayout (g := fun α => if BC.LftDead K α then none else α)
      (if_pos BC.LftDead.empty) τ₀ (hmove j τ₀ hτ₀j hm)
  · -- forget clauses
    intro j τ_j hj hc
    obtain ⟨τ₀, hτ₀j, rfl⟩ := hmapGet j τ_j hj
    have hτ₀mem : τ₀ ∈ τs := List.mem_of_getElem? hτ₀j
    obtain ⟨βs, hfr, hF⟩ := hforget j τ₀ hτ₀j hc
    obtain ⟨βs₁, hfr₁, hF₁⟩ := BC.Forgettable.extend_rechoose (D := D) (Δ := Δ.toBC)
      (X := (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ BC.Values.allLifetimes τs)
      (BC.Value.fnPtr n (BC.LftVarConstraint.mapFree K.endLft C₀) τe τ'').allLifetimes
      (fun x hx => Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes hτ₀mem hx))
      (fun x hx => Finset.mem_union_left _ (hCv x hx)) (by rwa [← Finset.union_assoc]) hF
    have hagree := constraintsAgree_openFree_endLft (B := K) (K := K) (βs := βs₁) (C := C₀)
      (fun a ha hd => ⟨fun hl => BC.LftDead.some_iff.mp hd hl, fun hβ => hfr₁.not_mem hβ
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (hCv a ha))))⟩)
    have hτβ : ∀ β ∈ βs₁, β ∉ τ₀.allLifetimes := fun β hβ hm => hfr₁.not_mem hβ
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (BC.Values.mem_foldl_allLifetimes hτ₀mem hm))))
    have hend : BC.Value.EndLifetimes D (K.addLives βs₁) τ₀ (τ₀.endDeadLifetimes K) := by
      rw [← BC.Value.endDead_addLives hτβ]
      exact BC.Value.EndLifetimes.endDead hD _ (hwfs τ₀ hτ₀mem)
    have hctx := BC.EndCtx.of_live_sub (Γ := K.extend βs₁
        (BC.LftVarConstraint.openFree (βs₁.map some) C₀)) (Ξ := K.addLives βs₁)
      (fun a ha => BC.LftCtx.live_extend_sub ha)
    have hF₂ := BC.Forgettable.endLifetimesCtx hD hctx hF₁ (hwfs τ₀ hτ₀mem) hend
    rw [BC.LftCtx.extend_congr_dead hagree] at hF₂
    refine ⟨βs₁, hfr₁.mono fun x hx => ?_, hF₂⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ hx
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (BC.Values.allLifetimes_map_endDead hx)))
  · -- callability of the instantiation of the mode
    rw [hS]
    exact hcall
  · -- the `γ`-instances
    rw [hS]
    intro γ hγK j τ_j hj
    have hτjS := List.mem_of_getElem? hj
    have hlive := BC.Value.lifetimes_allLive (hvalid τ_j hτjS)
    have hγK' : γ ∉ K.live := BC.LftCtx.fresh_iff.mp hγK
    obtain ⟨γs, hγs⟩ := BC.Fresh.exists (K.lifetimes ∪ (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪
      τ_j.allLifetimes ∪ {γ}) 1
    obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs.1
    have hγ₀X := hγs.not_mem (List.mem_singleton_self γ₀)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or,
      BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
    obtain ⟨⟨⟨hγ₀K, hγ₀C⟩, hγ₀τ⟩, hγ₀γ⟩ := hγ₀X
    have hwS : ∀ τ ∈ (if allowDead then τs.map (BC.Value.endDeadLifetimes K) else τs),
        BC.Value.WellFormed D Δ.toBC τ := by
      intro τ hτ
      cases allowDead with
      | false => exact hwfs τ (by simpa using hτ)
      | true =>
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (by simpa using hτ)
          exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs u hu)
    obtain ⟨βs₀, hfr₀, -, hmove₀, hforget₀⟩ := hγ γ₀ (BC.LftCtx.fresh_iff.mpr hγ₀K) j τ_j hj
    set v := Value.collapse (K.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀))
      γ₀ τ_j with hv
    obtain ⟨βs₁, hfr₁, hinst₁, hF₁⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC) (Γ := K)
      (γ := γ₀) (X := (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ v.allLifetimes)
      ((BC.Value.fnPtr n (BC.LftVarConstraint.mapFree K.endLft C₀) τe τ'').allLifetimes ∪
        {γ, γ₀} ∪ τ_j.allLifetimes)
      (fun x hx => (BC.LftCtx.mem_lifetimes_iff_live K).mpr (hlive x hx))
      (fun x hx => Finset.mem_union_right _ hx)
      (fun x hx => Finset.mem_union_left _ (hCv x hx)) (by rwa [← Finset.union_assoc]) hv.symm
      hforget₀
    have hβ₁ : ∀ β ∈ βs₁, β ≠ γ ∧ β ≠ γ₀ ∧ β ∉ K.live ∧
        β ∉ (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∧
        β ∉ (BC.Value.fnPtr n (BC.LftVarConstraint.mapFree K.endLft C₀) τe τ'').allLifetimes ∧
        β ∉ τ_j.allLifetimes := by
      intro β hβ
      have := hfr₁.not_mem hβ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or,
        BC.LftCtx.mem_lifetimes_iff_live] at this
      exact ⟨this.2.1.2.1, this.1.1.2, this.1.1.1, this.1.2.1, this.2.1.1, this.2.2⟩
    have hagree := constraintsAgree_openFree_endLft (B := K) (K := K) (βs := βs₁) (C := C₀)
      (fun a ha hd => ⟨fun hl => BC.LftDead.some_iff.mp hd hl,
        fun hβ => (hβ₁ a hβ).2.2.2.1 (hCv a ha)⟩)
    rw [BC.LftCtx.extend_congr_dead hagree] at hF₁ hinst₁
    set E := K.extend βs₁ (BC.LftVarConstraint.openFree (βs₁.map some)
      (BC.LftVarConstraint.mapFree K.endLft C₀)) with hE
    have hnotE : ∀ x, x ∉ K.live → (∀ β ∈ βs₁, β ≠ x) → x ∉ E.live := by
      intro x hxK hxβ hx
      rcases BC.LftLive.addLives_iff.mp (BC.LftCtx.live_extend_sub hx) with hx | hx
      · exact hxK hx
      · exact hxβ x hx rfl
    obtain ⟨hw', hm', hf'⟩ := collapse_swap_fresh hD (E := E) (γ := γ) (γ₀ := γ₀)
      (hnotE γ hγK' fun β hβ => (hβ₁ β hβ).1) (hnotE γ₀ hγ₀K fun β hβ => (hβ₁ β hβ).2.1)
      (hwS τ_j hτjS) (fun hq => hinst₁ ▸ hmove₀ hq) (fun hp => hinst₁ ▸ hF₁ hp)
    refine ⟨βs₁, ?_⟩
    dsimp only
    refine ⟨⟨hfr₁.1, hfr₁.2.1, ?_⟩, hw', hm', hf'⟩
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro hx hm
    obtain ⟨hxγ, -, hxK, -, hxτ', hxτ⟩ := hβ₁ x hx
    rcases Finset.mem_union.mp hm with hm | hm
    · rcases Finset.mem_union.mp hm with hm | hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · rw [BC.LftCtx.mem_lifetimes_iff_live] at hm
          exact hxK hm
        · exact hxγ (Finset.mem_singleton.mp hm)
      · exact hxτ' hm
    · rw [Value.collapse_eq_bc] at hm
      refine BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => ?_) τ_j hxτ hm
      unfold BC.collapseLft at ho
      split at ho
      · injection ho with ho
        exact absurd ho.symm hxγ
      · exact ho
  · -- the shape of the visible type
    obtain ⟨n₂, C₂, τs₂, τ₂, rfl⟩ := hshape
    obtain ⟨C₃, τe₃, τ₃, rfl, -⟩ := hτ.fnPtr_inv
    exact ⟨_, _, _, _, rfl⟩

end BorrowCheck.LLBCA

end
