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
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (v_c : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → Ω.VisiblePath π →
    ¬ Ω.OutsideCurFrame π → α₀ ∉ γs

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
  | _ => exact .inl (by revert h; simp [Value.ownInitLfts, Value.initLfts])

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

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {γs : List Lifetime}

private theorem not_dead_of_live {x : Lifetime} (hx : x ∈ Γ'.live) : ¬ BC.LftDead Γ' (some x) := by
  intro h
  cases h with
  | mem hn => exact hn hx

/-- **Node-level `hidden_pinned` for a hide.** At a node whose well-formedness and validity
    hold in a context where every `γ ∈ γ⃗` is live and only reflexively constrained, an initial
    lifetime of the node in `γ⃗` is shown by the node's BC view, unless the node is a dead
    mutable borrow. -/
theorem Value.ownInitLfts_avoid
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live)
    (hc : ∀ γ ∈ γs, ∀ c ∈ Γ'.constraints, c.shorter ≠ c.longer → c.shorter ≠ γ ∧ c.longer ≠ γ)
    {N : Value} {Α : BC.LftSet} {ad : Bool} (hwf : N.WellFormed D Δ Γ' Α ad)
    (hval : N.AllValidLifetimes Γ') (hview : ∀ b ∈ N.toBC.lifetimes, b ∉ γs)
    (hdead : ∀ ℓ α₀ τ_p_0 τ_p v, N = .mutBorrow ℓ α₀ none τ_p_0 τ_p v → α₀ ∉ γs)
    {a : Lifetime} (ha : a ∈ N.ownInitLfts) : a ∉ γs := by
  -- below `γ`: itself or dead; above `γ`: itself
  have hle : ∀ {x γ : Lifetime}, γ ∈ γs → x ∈ Γ'.live →
      BC.LftLe Γ' (some x) (some γ) → x = γ := by
    intro x γ hγ hx h
    rcases BC.LftLe.eq_or_dead_of_le_unconstrained (hc γ hγ) h rfl with he | hd
    · exact Option.some.inj he
    · exact (not_dead_of_live hx hd).elim
  have hge : ∀ {γ : Lifetime} {b : Option Lifetime}, γ ∈ γs →
      BC.LftLe Γ' (some γ) b → b = some γ := fun hγ h =>
    BC.LftLe.eq_of_ge_unconstrained (hc _ hγ) (hγl _ hγ) h rfl
  intro hγ
  cases N with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      cases α with
      | none => exact hdead _ _ _ _ _ rfl hγ
      | some b =>
          obtain ⟨hlb, -⟩ := hwf
          have hb : b ∈ Γ'.live := hval.2.1
          have := hle hγ hb hlb
          subst this
          exact hview b (by simp [Value.toBC, BC.Value.lifetimes]) hγ
  | mutLoan vis ℓ α₀ α τ_f τs =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hla, hvis, -⟩ := hwf
      have he := hge hγ hla
      cases he
      cases vis with
      | true => exact hview a (by simp [Value.toBC, BC.Value.lifetimes]) hγ
      | false => exact not_dead_of_live (hγl a hγ) (hvis rfl)
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨-, hla, -⟩ := hwf
      have he := hge hγ hla
      cases he
      exact hview a (by simp [Value.toBC, BC.Value.lifetimes]) hγ
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases α with
      | none => simp [Value.ownInitLfts] at ha
      | some b =>
          simp only [Value.ownInitLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          obtain ⟨hlb, -⟩ := hwf
          have hb : b ∈ Γ'.live := hval.2.2.1
          have := hle hγ hb hlb
          subst this
          exact hview b (by simp [Value.toBC, BC.Value.lifetimes]) hγ
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      obtain ⟨hlα, hlβ, -, hres, -⟩ := hwf
      simp only [Value.ownInitLfts, Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with rfl | ha
      · have he := hge hγ hlα
        cases he
        cases res with
        | true => exact hview a (by simp [Value.toBC, BC.Value.lifetimes]) hγ
        | false => exact not_dead_of_live (hγl a hγ) (hres rfl)
      · cases β with
        | none => simp at ha
        | some b =>
            simp only [reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
            subst ha
            have hb : b ∈ Γ'.live := hval.2.2.2.1
            have := hle hγ hb hlβ
            subst this
            cases res with
            | true => exact hview b (by simp [Value.toBC, BC.Value.lifetimes]) hγ
            | false => exact hview b (by simp [Value.toBC, BC.Value.lifetimes]) hγ
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      cases β with
      | none => simp [Value.ownInitLfts] at ha
      | some b =>
          simp only [Value.ownInitLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
          subst ha
          obtain ⟨hlb, -⟩ := hwf
          have hb : b ∈ Γ'.live := hval.2.1
          have := hle hγ hb hlb
          subst this
          exact hview b (by simp [Value.toBC, BC.Value.lifetimes]) hγ
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      obtain ⟨-, hlβ, hlαβ, -, -, -, -, -, hvis, -⟩ := hwf
      have hβ₀ : β₀ ∈ γs := by
        simp only [Value.ownInitLfts, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · have he := hge hγ hlαβ
          cases he
          exact hγ
        · exact hγ
      have he := hge hβ₀ hlβ
      subst he
      cases res with
      | true => exact hview β₀ (by simp [Value.toBC, BC.Value.lifetimes]) hβ₀
      | false =>
          cases vis with
          | true => exact hview β₀ (by simp [Value.toBC, BC.Value.lifetimes]) hβ₀
          | false => exact not_dead_of_live (hγl β₀ hβ₀) (hvis rfl)
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      simp only [Value.ownInitLfts, Finset.mem_singleton] at ha
      subst ha
      obtain ⟨hlb, hvis, -⟩ := hwf
      have he := hge hγ hlb
      cases he
      cases vis with
      | true => exact hview a (by simp [Value.toBC, BC.Value.lifetimes]) hγ
      | false => exact not_dead_of_live (hγl a hγ) (hvis rfl)
  | _ => simp [Value.ownInitLfts] at ha

end

/-- **`hidden_pinned` for a hide of `γ⃗`, from the pins and the views.** In a well-formed
    environment whose context has every `γ ∈ γ⃗` live and only reflexively constrained, whose
    current-frame BC views avoid `γ⃗` and whose visible dead mutable borrows of the current frame
    are pinned, no current-frame initial lifetime is in `γ⃗`. -/
theorem Env.initLfts_avoid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : BC.LftCtx} {Ω : Env}
    {γs : List Lifetime} (hwf : Env.WellFormedAndLive D Δ Γ' Ω)
    (hγl : ∀ γ ∈ γs, γ ∈ Γ'.live)
    (hc : ∀ γ ∈ γs, ∀ c ∈ Γ'.constraints, c.shorter ≠ c.longer → c.shorter ≠ γ ∧ c.longer ≠ γ)
    (hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs)
    (hdvp : Env.DeadVisiblePinned γs Ω) :
    ∀ x w, (BC.Binder.named x, w) ∈ Ω.curFrame.bindings → ∀ a ∈ w.initLfts, a ∉ γs := by
  intro x w hm a ha
  have hD := hwf.declsWf
  have hγl' : ∀ γ ∈ γs, γ ∈ (Γ'.extend Ω.hidden []).live := fun γ hγ =>
    (BC.LftCtx.extend_nil_live Γ' Ω.hidden γ).mpr (.inl (hγl γ hγ))
  have hc' : ∀ γ ∈ γs, ∀ c ∈ (Γ'.extend Ω.hidden []).constraints, c.shorter ≠ c.longer →
      c.shorter ≠ γ ∧ c.longer ≠ γ := fun γ hγ c hc₀ hne =>
    hc γ hγ c (BC.LftCtx.mem_extend_nil_constraints.mp hc₀) hne
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  have hget' : Ω.bindings[i]? = some (BC.Binder.named x, w) := by
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
      hget]
  have hlook : Ω.lookup i = some w := by simp [Env.lookup, hget']
  obtain ⟨P, N, hr, hvis, hN⟩ := Value.mem_initLfts_visible w ha
  have hrd : EnvRead Ω ⟨i, P⟩ N := .base hlook hr
  have hroot := hwf.bindingsWf _ (Env.mem_bindings_of_mem_curFrame hm)
  obtain ⟨Α', hNwf⟩ := hroot.read hr
  exact Value.ownInitLfts_avoid hγl' hc' hNwf (hwf.allLive_read hrd)
    (fun b hb => hviews x w hm b (Read.toBC_lifetimes_subset hr hvis hb))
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
