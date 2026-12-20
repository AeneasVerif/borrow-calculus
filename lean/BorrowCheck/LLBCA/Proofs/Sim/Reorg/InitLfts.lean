module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext


/-!
# Initial lifetimes after a hide

At a hide of `γ⃗` (Reorg-Fold), no initial lifetime that BC sees in the current frame may be in
`γ⃗` (`hidden_pinned`). An initial lifetime sits at a visible node (`Value.ownInitLfts`); at a
live borrow or loan its well-formedness ties it to the current lifetime, which the node's BC view
shows, and the views avoid `γ⃗` after the hide. Only visible dead mutable borrows escape: they are
pinned first (`Env.DeadVisiblePinned`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- After policy P's pins for a hide of `γ⃗`: no visible dead mutable borrow of the current
    frame has its initial lifetime in `γ⃗`. -/
def Env.DeadVisiblePinned (γs : List Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (v_c : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → Ω.VisiblePath π →
    ¬ Ω.OutsideCurFrame π → α₀ ∉ γs

/-- Every visible dead mutable borrow of the current frame whose initial lifetime satisfies `A` is
    pinned (`Env.DeadVisiblePinned` for `A = (· ∈ γ⃗)`). -/
def Env.DeadVisiblePinnedP (A : Lifetime → Prop) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (v_c : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → Ω.VisiblePath π →
    ¬ Ω.OutsideCurFrame π → ¬ A α₀

/-- The initial lifetimes a node contributes to `init_lfts` itself (not through its children). -/
def Value.ownInitLfts : Value → Finset Lifetime
  | .mutBorrow _ α₀ _ _ _ _ => {α₀}
  | .mutLoan _ _ α₀ _ _ _ => {α₀}
  | .virtualMutLoan α₀ _ _ _ _ => {α₀}
  | .shrBorrow _ α₀ _ α _ => if α = none then ∅ else {α₀}
  | .resBorrow _ _ α₀ _ _ _ β₀ β _ _ => {α₀} ∪ (if β = none then ∅ else {β₀})
  | .cyclicResBorrow _ _ β₀ β _ _ _ _ => if β = none then ∅ else {β₀}
  | .resLoan _ _ α₀ _ _ _ _ β₀ _ _ _ => {α₀, β₀}
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => {β₀}
  | _ => ∅

/-- One level of `init_lfts`: an initial lifetime of a value is one of the node itself or one of
    a visible child. -/
theorem Value.mem_initLfts_cases {v : Value} {a : Lifetime} (h : a ∈ v.initLfts) :
    a ∈ v.ownInitLfts ∨ ∃ e c, v.visibleChildAt e = some c ∧ a ∈ c.initLfts := by
  cases v with
  | tuple vs =>
      right
      induction vs with
      | nil => simp [Value.initLfts, Values.initLfts] at h
      | cons u us ih =>
          simp only [Value.initLfts, Values.initLfts, Finset.mem_union] at h
          rcases h with h | h
          · exact ⟨.field 0, u, by simp [Value.visibleChildAt], h⟩
          · obtain ⟨e, c, hc, hac⟩ := ih (by simpa [Value.initLfts] using h)
            cases e with
            | field i =>
                refine ⟨.field (i + 1), c, ?_, hac⟩
                simpa [Value.visibleChildAt] using hc
            | _ => simp [Value.visibleChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | false => simp [Value.initLfts] at h
      | true =>
          right
          induction vs with
          | nil => simp [Value.initLfts, Values.initLfts] at h
          | cons u us ih =>
              simp only [Value.initLfts, Values.initLfts, Finset.mem_union] at h
              rcases h with h | h
              · exact ⟨.field 0, u, by simp [Value.visibleChildAt], h⟩
              · obtain ⟨e, c, hc, hac⟩ := ih (by simpa [Value.initLfts] using h)
                cases e with
                | field i =>
                    refine ⟨.field (i + 1), c, ?_, hac⟩
                    simpa [Value.visibleChildAt] using hc
                | _ => simp [Value.visibleChildAt] at hc
  | variants T n τs vs V =>
      by_cases hn : n < V.length
      · right
        simp only [Value.initLfts, hn, ↓reduceIte] at h
        obtain ⟨i, c, hc, hac⟩ : ∃ (i : Nat) (c : Value), vs[i]? = some c ∧ a ∈ c.initLfts := by
          induction vs with
          | nil => simp [Values.initLfts] at h
          | cons u us ih =>
              simp only [Values.initLfts, Finset.mem_union] at h
              rcases h with h | h
              · exact ⟨0, u, rfl, h⟩
              · obtain ⟨i, c, hc, hac⟩ := ih h
                exact ⟨i + 1, c, by simpa using hc, hac⟩
        exact ⟨.field i, c, by simp [Value.visibleChildAt, hn, hc], hac⟩
      · simp [Value.initLfts, hn] at h
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
      simp only [Value.initLfts, Finset.mem_union] at h
      rcases h with h | h
      · exact .inl (by simpa [Value.ownInitLfts] using h)
      · exact .inr ⟨.deref, v_c, by simp [Value.visibleChildAt], h⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      simp only [Value.initLfts, Finset.mem_union] at h
      rcases h with h | h
      · exact .inl (by simpa [Value.ownInitLfts] using h)
      · cases res with
        | false => simp at h
        | true => exact .inr ⟨.loan, v_c, by simp [Value.visibleChildAt], by simpa using h⟩
  | fakeMutLoan α v => exact .inr ⟨.loan, v, by simp [Value.visibleChildAt], h⟩
  | shrLoan vis ℓ α v => exact .inr ⟨.loan, v, by simp [Value.visibleChildAt], h⟩
  | box v => exact .inr ⟨.deref, v, by simp [Value.visibleChildAt], h⟩
  | ifThenElse s b v τ_i_0 τ =>
      exact .inr ⟨.ifThenElse, v, by simp [Value.visibleChildAt], h⟩
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      exact .inl (by revert h; simp [Value.ownInitLfts, Value.initLfts])

/-- **Decomposition of `init_lfts` along visible paths.** -/
theorem Value.mem_initLfts_visible {a : Lifetime} :
    ∀ (v : Value), a ∈ v.initLfts →
      ∃ P N, Read v P N ∧ v.VisibleAlong P ∧ a ∈ N.ownInitLfts := by
  intro v
  induction h : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
      intro ha
      rcases Value.mem_initLfts_cases ha with ho | ⟨e, c, hc, hac⟩
      · exact ⟨[], v, .base rfl rfl, Value.visibleAlong_nil v, ho⟩
      · have hlt : sizeOf c < n := h ▸ Value.sizeOf_childAt (Value.childAt_of_visibleChildAt hc)
        obtain ⟨P, N, hr, hvis, hN⟩ := ih _ hlt c rfl hac
        exact ⟨e :: P, N, Read.cons_iff.mpr ⟨c, Value.childAt_of_visibleChildAt hc, hr⟩,
          Value.visibleAlong_cons.mpr ⟨c, hc, hvis⟩, hN⟩

/-- A node contributes its own initial lifetimes to `init_lfts`. -/
theorem Value.ownInitLfts_subset_initLfts (N : Value) : N.ownInitLfts ⊆ N.initLfts := by
  intro a ha
  cases N with
  | mutBorrow => simpa [Value.ownInitLfts, Value.initLfts] using Or.inl ha
  | resBorrow => simpa [Value.ownInitLfts, Value.initLfts] using ha
  | resLoan =>
      simp only [Value.ownInitLfts] at ha
      simp only [Value.initLfts]
      exact Finset.mem_union_left _ ha
  | mutLoan | virtualMutLoan | shrBorrow | cyclicResBorrow | cyclicResLoan =>
      simpa [Value.ownInitLfts, Value.initLfts] using ha
  | _ => simp [Value.ownInitLfts] at ha

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {γs : List Lifetime}

private theorem not_dead_of_live {x : Lifetime} (hx : x ∈ Γ'.live) : ¬ BC.LftDead Γ' (some x) := by
  intro h
  cases h with
  | dead hdeq hn => cases hdeq; exact hn hx
  | emptyDead hdeq => cases hdeq

/-- A live lifetime `γ ∈ γ⃗` with no incoming non-reflexive constraints in `Γ'`: among live
    lifetimes, only `γ` itself lies below `γ`; and anything above `γ` is either `γ` itself or above
    some outgoing non-reflexive constraint `c ∈ HideCtx.upOut Γ' γs`. -/
theorem BC.LftCtx.bounds_of_noIn
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live)
    (hc : ∀ c ∈ Γ'.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset) :
    (∀ γ ∈ γs, ∀ x ∈ Γ'.live, BC.LftLe Γ' (some x) (some γ) → x = γ) ∧
      ∀ γ ∈ γs, ∀ b, BC.LftLe Γ' (some γ) b →
        b = some γ ∨
          ∃ y, b = some y ∧ ∃ c ∈ HideCtx.upOut Γ' γs, BC.LftLe Γ' (some c.longer) (some y) := by
  have first_step : ∀ {a b : Option Lifetime}, BC.LftLe Γ' a b →
      ∀ x y, a = some x → b = some y → x ∈ Γ'.live → x ≠ y →
      ∃ δ, (⟨x, δ⟩ : BC.LftConstraint) ∈ Γ'.constraints ∧ δ ≠ x ∧
        BC.LftLe Γ' (some δ) (some y) := by
    intro a b h
    induction h with
    | refl heq =>
        intro x y hx hy _ hne
        rw [hx, hy] at heq
        cases heq
        exact absurd rfl hne
    | @assum u v hm =>
        intro x y hx hy _ hne
        cases hx
        cases hy
        exact ⟨v, hm, Ne.symm hne, .reflOld rfl⟩
    | trans h₁ h₂ ih₁ ih₂ =>
        intro x y hx hy hxl hne
        obtain ⟨m, hm, _⟩ := h₁.live_right x hx hxl
        by_cases hxm : x = m
        · subst hxm
          exact ih₂ x y hm hy hxl hne
        · obtain ⟨δ, hδ, hδne, hδm⟩ := ih₁ x m hx hm hxl hxm
          exact ⟨δ, hδ, hδne, .trans hδm (hm ▸ hy ▸ h₂)⟩
    | deadLe hd =>
        intro x _ hx _ hxl _
        subst hx
        exact absurd hxl (BC.LftDead.not_live hd)
  refine ⟨fun γ hγ x hx h => ?_, fun γ hγ b h => ?_⟩
  · rcases BC.LftLe.eq_or_dead_of_le_noIn
        (fun c hc' hne he => hc c hc' hne (he ▸ List.mem_toFinset.mpr hγ)) h rfl with he | hd
    · exact Option.some.inj he
    · exact (not_dead_of_live hx hd).elim
  · obtain ⟨y, rfl, _⟩ := h.live_right γ rfl (hγl γ hγ)
    by_cases hγy : γ = y
    · subst hγy; exact .inl rfl
    · obtain ⟨δ, hδ, hδne, hδy⟩ := first_step h γ y rfl rfl (hγl γ hγ) hγy
      exact .inr ⟨y, rfl, ⟨γ, δ⟩,
        Finset.mem_filter.mpr ⟨hδ, List.mem_toFinset.mpr hγ, hδne⟩, hδy⟩

/-- **Predicate form of `Value.ownInitLfts_avoid`.** At a node whose well-formedness and validity
    hold in a context where every `γ ∈ γ⃗` is live, among live non-`H` lifetimes only `γ` itself lies
    below `γ`, and only `γ` or a lifetime satisfying `H` lies above `γ` (with `H` live and
    upward-closed), an initial lifetime of the node in `γ⃗` is shown by the node's BC view, unless
    the node is a dead mutable borrow. The view avoids `γ⃗` and `H`. -/
theorem Value.ownInitLfts_avoid_pred {H : Lifetime → Prop}
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live) (hHl : ∀ η, H η → η ∈ Γ'.live)
    (hle : ∀ γ ∈ γs, ∀ x ∈ Γ'.live, ¬ H x → BC.LftLe Γ' (some x) (some γ) → x = γ)
    (hge : ∀ γ ∈ γs, ∀ b, BC.LftLe Γ' (some γ) b → b = some γ ∨ ∃ η, H η ∧ b = some η)
    (hHup : ∀ η, H η → ∀ b, BC.LftLe Γ' (some η) b → ∃ η', H η' ∧ b = some η')
    {N : Value} {Α : BC.LftSet} {ad : Bool} (hwf : N.WellFormed D Δ Γ' Α ad)
    (hval : N.AllValidLifetimes Γ') (hview : ∀ b ∈ N.toBC.lifetimes, b ∉ γs ∧ ¬ H b)
    (hdead : ∀ ℓ α₀ τ_p_0 τ_p v, N = .mutBorrow ℓ α₀ none τ_p_0 τ_p v → α₀ ∉ γs)
    {a : Lifetime} (ha : a ∈ N.ownInitLfts) : a ∉ γs := by
  have hup : ∀ {γ b : Lifetime}, γ ∈ γs → BC.LftLe Γ' (some γ) (some b) →
      b ∉ γs ∧ ¬ H b → False := by
    intro γ b hγ h hb
    rcases hge γ hγ _ h with he | ⟨η, hη, he⟩
    · cases he
      exact hb.1 hγ
    · cases he
      exact hb.2 hη
  have hdeadc : ∀ {b : Lifetime}, BC.LftDead Γ' (some b) → b ∉ γs ∧ ¬ H b := fun hd =>
    ⟨fun h => not_dead_of_live (hγl _ h) hd, fun h => not_dead_of_live (hHl _ h) hd⟩
  intro hγ
  cases N with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      cases α with
      | none => exact hdead _ _ _ _ _ rfl hγ
      | some b =>
          obtain ⟨hlb, -⟩ := hwf
          have hb : b ∈ Γ'.live := BC.LftValid_some.mp hval.2.1
          have hvb := hview b (by simp [Value.toBC, BC.Ty.lifetimes])
          have := hle _ hγ _ hb hvb.2 hlb
          subst this
          exact hvb.1 hγ
  | mutLoan vis ℓ α₀ α τ_f τs =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hla, hvis, -⟩ := hwf
      cases vis with
      | true => exact hup hγ hla (hview α (by simp [Value.toBC, BC.Ty.lifetimes]))
      | false => exact hup hγ hla (hdeadc (hvis rfl))
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨-, hla, -⟩ := hwf
      exact hup hγ hla (hview α (by simp [Value.toBC, BC.Ty.lifetimes]))
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases α with
      | none => simp [Value.ownInitLfts] at ha
      | some b =>
          simp only [Value.ownInitLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          obtain ⟨hlb, -⟩ := hwf
          have hb : b ∈ Γ'.live := BC.LftValid_some.mp hval.2.2.1
          have hvb := hview b (by simp [Value.toBC, BC.Ty.lifetimes])
          have := hle _ hγ _ hb hvb.2 hlb
          subst this
          exact hvb.1 hγ
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      obtain ⟨hlα, hlβ, -, hres, -⟩ := hwf
      simp only [Value.ownInitLfts, Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with rfl | ha
      · cases res with
        | true => exact hup hγ hlα (hview α (by simp [Value.toBC, BC.Ty.lifetimes]))
        | false => exact hup hγ hlα (hdeadc (hres rfl))
      · cases β with
        | none => simp at ha
        | some b =>
            simp only [reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
            subst ha
            have hb : b ∈ Γ'.live := BC.LftValid_some.mp hval.2.2.2.1
            have hvb : b ∉ γs ∧ ¬ H b := by
              cases res with
              | true => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
              | false => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
            have := hle _ hγ _ hb hvb.2 hlβ
            subst this
            exact hvb.1 hγ
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      cases β with
      | none => simp [Value.ownInitLfts] at ha
      | some b =>
          simp only [Value.ownInitLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          obtain ⟨hlb, -⟩ := hwf
          have hb : b ∈ Γ'.live := BC.LftValid_some.mp hval.2.1
          have hvb := hview b (by simp [Value.toBC, BC.Ty.lifetimes])
          have := hle _ hγ _ hb hvb.2 hlb
          subst this
          exact hvb.1 hγ
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      obtain ⟨-, hlβ, hlαβ, -, -, -, -, -, hvis, -⟩ := hwf
      have hβ : ∀ b, β = some b → b ∉ γs ∧ ¬ H b := by
        intro b hb
        subst hb
        cases res with
        | true => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
        | false =>
            cases vis with
            | true => exact hview b (by simp [Value.toBC, BC.Ty.lifetimes])
            | false => exact hdeadc (hvis rfl)
      have hβ₀H : ¬ H β₀ := fun h => by
        obtain ⟨η, hη, he⟩ := hHup _ h _ hlβ
        exact (hβ η he).2 hη
      have hβ₀γ : β₀ ∉ γs := fun h => by
        rcases hge _ h _ hlβ with he | ⟨η, hη, he⟩
        · exact (hβ β₀ he).1 h
        · exact (hβ η he).2 hη
      simp only [Value.ownInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rcases hge _ hγ _ hlαβ with he | ⟨η, hη, he⟩
        · cases he
          exact hβ₀γ hγ
        · cases he
          exact hβ₀H hη
      · exact hβ₀γ hγ
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hlb, hvis, -⟩ := hwf
      cases vis with
      | true => exact hup hγ hlb (hview β (by simp [Value.toBC, BC.Ty.lifetimes]))
      | false => exact hup hγ hlb (hdeadc (hvis rfl))
  | _ => simp [Value.ownInitLfts] at ha

/-- **Node-level `hidden_pinned` for a hide.** At a node whose well-formedness and validity
    hold in a context where every `γ ∈ γ⃗` is live, only itself lies below it among the live
    lifetimes, and only itself or a lifetime of `H` lies above it (the lifetimes of `H` being
    live and only below lifetimes of `H`), an initial lifetime of the node in `γ⃗` is shown by the
    node's BC view, unless the node is a dead mutable borrow. The view avoids `γ⃗` and `H`. -/
theorem Value.ownInitLfts_avoid {H : List Lifetime}
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live) (hHl : ∀ η ∈ H, η ∈ Γ'.live)
    (hle : ∀ γ ∈ γs, ∀ x ∈ Γ'.live, BC.LftLe Γ' (some x) (some γ) → x = γ)
    (hge : ∀ γ ∈ γs, ∀ b, BC.LftLe Γ' (some γ) b → b = some γ ∨ ∃ η ∈ H, b = some η)
    (hHup : ∀ η ∈ H, ∀ b, BC.LftLe Γ' (some η) b → ∃ η' ∈ H, b = some η')
    {N : Value} {Α : BC.LftSet} {ad : Bool} (hwf : N.WellFormed D Δ Γ' Α ad)
    (hval : N.AllValidLifetimes Γ') (hview : ∀ b ∈ N.toBC.lifetimes, b ∉ γs ∧ b ∉ H)
    (hdead : ∀ ℓ α₀ τ_p_0 τ_p v, N = .mutBorrow ℓ α₀ none τ_p_0 τ_p v → α₀ ∉ γs)
    {a : Lifetime} (ha : a ∈ N.ownInitLfts) : a ∉ γs :=
  Value.ownInitLfts_avoid_pred (H := (· ∈ H)) hγl hHl (fun γ hγ x hx _ h => hle γ hγ x hx h)
    hge hHup hwf hval hview hdead ha

end

/-- **`hidden_pinned` for a hide of `γ⃗`, from the pins and the views.** In a well-formed
    environment `Ω` whose context `Γ'` has every `γ ∈ γ⃗` live with no incoming non-reflexive
    constraints, whose hidden lifetimes are those of `Ω₀` (unknown to `Γ'`) and `γ⃗`, whose context
    `Env.hctx Γ' Ω` derives nothing more than `Env.hctx Γ' Ω₀` (the hide adds no anchor pair),
    whose current-frame BC views avoid `γ⃗`, the hidden lifetimes of `Ω₀`, and everything above
    `Ω₀.upConstraints ∪ HideCtx.upOut Γ' γ⃗`, and whose visible dead mutable borrows of the current
    frame are pinned, no current-frame initial lifetime is in `γ⃗`. -/
theorem Env.initLfts_avoid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {Ω₀ Ω : Env}
    {γs : List Lifetime} (hwf : Env.WellFormedAndLive D Δ Γ' Ω)
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live)
    (hc : ∀ c ∈ Γ'.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset)
    (hX : ∀ x ∈ Ω₀.hidden, x ∉ Γ'.live) (hup₀ : Env.UpWf Γ' Ω₀)
    (hhid : ∀ x, x ∈ Ω.hidden ↔ x ∈ Ω₀.hidden ∨ x ∈ γs)
    (hle : BC.Ctx.Le (Env.hctx Γ' Ω) (Env.hctx Γ' Ω₀))
    (hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs ∧ a ∉ Ω₀.hidden)
    (hviews_up : ∀ x w, (BC.Binder.named x, w) ∈ Ω.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, ∀ c ∈ Ω₀.upConstraints ∪ HideCtx.upOut Γ' γs,
        ¬ BC.LftLe Γ' (some c.longer) (some a))
    (hdvp : Env.DeadVisiblePinned γs Ω) :
    ∀ x w, (BC.Binder.named x, w) ∈ Ω.curFrame.bindings → ∀ a ∈ w.initLfts, a ∉ γs := by
  intro x w hm a ha
  have hD := hwf.declsWf
  obtain ⟨hleΓ, hgeΓ⟩ := BC.LftCtx.bounds_of_noIn hγl hc
  have hlive : ∀ y, y ∈ (Env.hctx Γ' Ω).live ↔ y ∈ Γ'.live ∨ y ∈ Ω₀.hidden := by
    intro y
    rw [Env.hctx_live_mem_iff, hhid]
    constructor
    · rintro (h | h | h)
      · exact .inl h
      · exact .inr h
      · exact .inl (hγl y h)
    · rintro (h | h)
      · exact .inl h
      · exact .inr (.inl h)
  let H : Lifetime → Prop := fun y =>
    y ∈ Ω₀.hidden ∨
      ∃ c ∈ Ω₀.upConstraints ∪ HideCtx.upOut Γ' γs, BC.LftLe Γ' (some c.longer) (some y)
  have hc_live : ∀ c ∈ Ω₀.upConstraints ∪ HideCtx.upOut Γ' γs, c.longer ∈ Γ'.live := by
    intro c hcu
    rcases Finset.mem_union.mp hcu with hΩ | hU
    · exact (hup₀.1 c hΩ).2
    · exact (Γ'.liveValid c (Finset.mem_filter.mp hU).1).2
  have hγl' : ∀ γ ∈ γs, γ ∈ (Env.hctx Γ' Ω).live := fun γ hγ => (hlive γ).2 (.inl (hγl γ hγ))
  have hHl : ∀ η, H η → η ∈ (Env.hctx Γ' Ω).live := by
    rintro η (hη | ⟨c, hcu, hcy⟩)
    · exact (hlive η).2 (.inr hη)
    · exact (hlive η).2 (.inl (hcy.live (hc_live c hcu)))
  have hHup : ∀ η, H η → ∀ b, BC.LftLe (Env.hctx Γ' Ω) (some η) b → ∃ η', H η' ∧ b = some η' := by
    rintro η (hη | ⟨c, hcu, hcy⟩) b h
    · rcases Env.hctx_lftLe_hidden hX hup₀ (hle.lftLe h) η rfl hη with
        ⟨y, hy, hym⟩ | ⟨c, hcu, y, hy, hcy⟩
      · exact ⟨y, .inl hym, hy⟩
      · exact ⟨y, .inr ⟨c, Finset.mem_union_left _ hcu, hcy⟩, hy⟩
    · have hηl : η ∈ Γ'.live := hcy.live (hc_live c hcu)
      rcases Env.hctx_lftLe_reflect hX hup₀ (hle.lftLe h) η rfl hηl with ⟨y, hy, hym⟩ | h'
      · exact ⟨y, .inl hym, hy⟩
      · obtain ⟨y, hy, -⟩ := h'.live_right η rfl hηl
        rw [hy] at h'
        exact ⟨y, .inr ⟨c, hcu, .trans hcy h'⟩, hy⟩
  have hge : ∀ γ ∈ γs, ∀ b, BC.LftLe (Env.hctx Γ' Ω) (some γ) b →
      b = some γ ∨ ∃ η, H η ∧ b = some η := by
    intro γ hγ b h
    rcases Env.hctx_lftLe_reflect hX hup₀ (hle.lftLe h) γ rfl (hγl γ hγ) with ⟨y, hy, hym⟩ | h'
    · exact .inr ⟨y, .inl hym, hy⟩
    · rcases hgeΓ γ hγ b h' with hγb | ⟨y, hy, c, hcu, hcy⟩
      · exact .inl hγb
      · exact .inr ⟨y, .inr ⟨c, Finset.mem_union_right _ hcu, hcy⟩, hy⟩
  have hle' : ∀ γ ∈ γs, ∀ y ∈ (Env.hctx Γ' Ω).live, ¬ H y →
      BC.LftLe (Env.hctx Γ' Ω) (some y) (some γ) → y = γ := by
    intro γ hγ y hy hny h
    have hyΓ : y ∈ Γ'.live := ((hlive y).1 hy).resolve_right (fun hyh => hny (.inl hyh))
    rcases Env.hctx_lftLe_reflect hX hup₀ (hle.lftLe h) y rfl hyΓ with ⟨z, hz, hzm⟩ | h'
    · cases hz
      exact absurd (hγl γ hγ) (hX γ hzm)
    · exact hleΓ γ hγ y hyΓ h'
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hget' : Ω.bindings[i]? = some (BC.Binder.named x, w) := by
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
      hget]
  have hlook : Ω.lookup i = some w := by simp [Env.lookup, hget']
  obtain ⟨P, N, hr, hvis, hN⟩ := Value.mem_initLfts_visible w ha
  have hrd : EnvRead Ω ⟨i, P⟩ N := .base hlook hr
  have hroot := hwf.bindingsWf _ (Env.mem_bindings_of_mem_curFrame hm)
  obtain ⟨Α', hNwf⟩ := hroot.read hr
  exact Value.ownInitLfts_avoid_pred hγl' hHl hle' hge hHup hNwf
    (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_read hrd))
    (fun b hb =>
      let hbw := Read.toBC_lifetimes_subset hr hvis hb
      ⟨(hviews x w hm b hbw).1, fun hHb => by
        rcases hHb with hbh | ⟨c, hcu, hcb⟩
        · exact (hviews x w hm b hbw).2 hbh
        · exact hviews_up x w hm b hbw c hcu hcb⟩)
    (fun ℓ α₀ τ_p_0 τ_p v he => by
      subst he
      exact hdvp _ ℓ α₀ τ_p_0 τ_p v hrd ⟨x, w, hget', hvis⟩ (by
        unfold Env.OutsideCurFrame
        simpa using hi)) hN

/-- A write of a value without visible children that is not a mutable borrow (a folded value)
    keeps the pins. -/
theorem Env.DeadVisiblePinned.write_opaque {γs : List Lifetime} {Ω Ω' : Env} {π : Path}
    {nv : Value} (hdvp : Env.DeadVisiblePinned γs Ω) (hw : EnvWrite Ω π nv Ω')
    (hnv : ∀ e, nv.visibleChildAt e = none)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p v, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p v) :
    Env.DeadVisiblePinned γs Ω' := by
  intro q ℓ α₀ τ_p_0 τ_p v_c hr hvis hout
  have hout' : ¬ Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [hw.curFrame_bindings_length] at hout
  rcases EnvWrite.read_cases hw hr with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hW⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
      hd.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    exact hdvp q ℓ α₀ τ_p_0 τ_p v_c hr₀ ((hw.visiblePath_iff q hqext).mp hvis) hout'
  · cases S with
    | nil =>
        have he := Read.det hS (.base rfl rfl)
        exact (hnmb _ _ _ _ _ _ he.symm).elim
    | cons e S' =>
        have h2 := ((hw.visiblePath_append (e :: S')).mp hvis).2
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h2
        rw [hnv e] at hc
        cases hc
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S' =>
        obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hW
        have hqext : ∀ (e' : PathElem) (T : PathElems), q ≠ π ++ (e' :: T) := by
          intro e' T he
          have h1 := congrArg (fun r : Path => r.projs.length) he
          have h2 := congrArg (fun r : Path => r.projs.length) hπ
          simp only [Path.append_projs, List.length_append, List.length_cons] at h1 h2
          omega
        exact hdvp q ℓ α₀ τ_p_0 τ_p w hold ((hw.visiblePath_iff q hqext).mp hvis) hout'

end BorrowCheck.LLBCA
