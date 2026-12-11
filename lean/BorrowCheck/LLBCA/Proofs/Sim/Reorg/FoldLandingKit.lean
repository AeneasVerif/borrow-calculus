module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.IteShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandLandingKit

@[expose] public section

/-! # The landing kits across Reorg-Fold (proof layer)

Round m20 (`reports/bc3-w1-m20.md`). Reorg-Fold replaces the constructed value `v` read at a
mutable unfolded path `Q` of a current-frame binding by its folded form `v'` hiding the fresh
lifetimes `γ⃗`; `v'` has the children of `v`. The old landing witnesses below `Q` are witnesses of
`v`'s children (the `down`/`under` lemmas of `IteShiftKit`), the others are off the written slot.
A subject of a newly hidden lifetime is landed below `Q` by the new fold's own hiding; elsewhere it
leaves the folded spine, enters activated content, is visible to BC (excluded: BC's views and the
initial lifetimes BC sees avoid `γ⃗`), or lies strictly inside an older folded value: the last
case is the typing residue `Env.FoldedSubjectsAvoid_m59D` (round m59, after P-WRAP-C: a loan
subject of `γ⃗` strictly inside an older fold outside the written node is deep below `⊥`, and the
promise landing of a content subject below a `⊥` typed above its borrow, strictly inside a fold). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Where a path leaves the BC view -/

/-- Proof-only (merge m637): every set of variants read in `v` has its actual constructor among
    its variants (`n < |V|`), as a well-formed value has
    (`Value.WellFormed.variants_lt_length_ksb`). -/
def Value.VariantsGuarded_m637 (v : Value) : Prop :=
  ∀ Q T n τs vs V, Read v Q (.variants T n τs vs V) → n < V.length

/-- A child step is visible to BC, leaves the folded spine, or enters a folded value or an
    activated reservation (round m20). A set of variants is guarded (merge m637). -/
theorem Value.step_trichotomy_m20 {v c : Value} {e : PathElem} (hc : v.childAt e = some c)
    (hg : ∀ T n τs vs V, v = .variants T n τs vs V → n < V.length) :
    v.visibleChildAt e = some c ∨ ¬ v.FoldedSpineAlong [e] ∨
      (∃ T n hd τs υs ηs ζ φ, v = .adt T n false hd τs υs ηs ζ φ) ∨
      (∃ α τ_p β τ_f c', v = .activatedResBorrow α τ_p β τ_f c') ∨
      (∃ α τ_p τ_c β τ_f c', v = .activatedResLoan α τ_p τ_c β τ_f c') := by
  cases v with
  | adt T n cons hd τs υs ηs ζ φ =>
      cases cons with
      | false => exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))
      | true =>
          cases e with
          | field i => exact .inl (by simpa [Value.visibleChildAt, Value.childAt] using hc)
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      have hn := hg T n τs vs V rfl
      cases e with
      | field i => exact .inl (by simpa [Value.visibleChildAt, Value.childAt, hn] using hc)
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))
  | activatedResLoan => exact .inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, rfl⟩)))
  | resLoan res =>
      cases res with
      | true | false =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp_all [Value.childAt, Value.visibleChildAt, Value.FoldedSpineAlong]
  | bot o τ =>
      cases o with
      | none | some _ =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp_all [Value.childAt, Value.visibleChildAt, Value.FoldedSpineAlong]
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | cyclicResLoan | box | fnPtr | ifThenElse | tuple =>
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp_all [Value.childAt, Value.visibleChildAt, Value.FoldedSpineAlong]

/-- **Along a read path**: the path leaves the folded spine or enters activated content, or it
    is visible to BC, or it enters a folded value strictly above its end (round m20). -/
theorem Value.path_trichotomy_m20 : ∀ {P : PathElems} {root y : Value}, Read root P y →
    root.VariantsGuarded_m637 →
    (¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P) ∨ root.VisibleAlong P ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool),
        P = Q ++ e :: R ∧ Read root Q (.adt T n false hd τs υs ηs ζ φ)
  | [], root, _, _, _ => .inr (.inl (Value.visibleAlong_nil root))
  | e :: P, root, y, hr, hg => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hr₁ : Read root [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      have hgc : c.VariantsGuarded_m637 := fun Q _ _ _ _ _ hq =>
        hg (e :: Q) _ _ _ _ _ (Read.cons_iff.mpr ⟨c, hc, hq⟩)
      rcases Value.step_trichotomy_m20 hc
          (fun _ _ _ _ _ hv => hg [] _ _ _ _ _ (.base rfl hv.symm)) with hv | hns | ⟨T, n, hd, τs, υs, ηs, ζ, φ, rfl⟩ |
          ⟨α, τ_p, β, τ_f, c', rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩
      · rcases Value.path_trichotomy_m20 hrc hgc with (hns | harl) | hvis |
            ⟨Q, e', R, T, n, hd, τs, υs, ηs, ζ, φ, rfl, hrQ⟩
        · exact .inl (.inl fun hs => hns (by
            obtain ⟨-, c₁, hc₁, hs₁⟩ := Value.foldedSpineAlong_cons_iff.mp hs
            rw [hc] at hc₁
            cases hc₁
            exact hs₁))
        · exact .inl (.inr (by simpa using harl.under_m18 hr₁))
        · exact .inr (.inl (Value.visibleAlong_cons.mpr ⟨c, hv, hvis⟩))
        · exact .inr (.inr ⟨e :: Q, e', R, T, n, hd, τs, υs, ηs, ζ, φ, rfl,
            Read.cons_iff.mpr ⟨c, hc, hrQ⟩⟩)
      · exact .inl (.inl fun hs => hns (Value.foldedSpineAlong_cons_iff.mp hs).1)
      · exact .inr (.inr ⟨[], e, P, T, n, hd, τs, υs, ηs, ζ, φ, rfl, .base rfl rfl⟩)
      · cases e with
        | loan => exact .inl (.inr ⟨[], P, _, rfl, .base rfl rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩)
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
      · cases e with
        | loan => exact .inl (.inr ⟨[], P, _, rfl, .base rfl rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩)
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc

/-- A landing subject is a node whose own initial lifetimes BC would see contain its lifetime
    (round m20). -/
theorem Value.LandSubjectAt.own_m20 {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.LandSubjectAt P a) : ∃ y, Read root P y ∧ a ∈ y.ownInitLfts := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩) |
      (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
  · exact ⟨_, hr, by simp [Value.ownInitLfts]⟩
  · exact ⟨_, hr, by simp [Value.ownInitLfts]⟩
  · refine ⟨_, hr, ?_⟩
    rcases ha with rfl | rfl
    · simp [Value.ownInitLfts]
    · simp [Value.ownInitLfts]
  · exact ⟨_, hr, by simp [Value.ownInitLfts]⟩
  · exact ⟨_, hr, by simp [Value.ownInitLfts]⟩

/-- **A landing subject is landed off the spine or in activated content, seen by BC, or strictly
    inside a folded value** (round m20). -/
theorem Value.LandSubjectAt.trichotomy_m20 {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.LandSubjectAt P a) (hg : root.VariantsGuarded_m637) :
    (¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P) ∨ a ∈ root.initLfts ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool),
        P = Q ++ e :: R ∧ Read root Q (.adt T n false hd τs υs ηs ζ φ) := by
  obtain ⟨y, hr, hy⟩ := h.own_m20
  rcases Value.path_trichotomy_m20 hr hg with hl | hvis | hf
  · exact .inl hl
  · exact .inr (.inl (Read.initLfts_subset hr hvis (Value.ownInitLfts_subset_initLfts y hy)))
  · exact .inr (.inr hf)

/-- **An exposed mutable borrow is seen by BC, or lies strictly inside a folded value**
    (round m20): its initial lifetime is one BC sees, and so is its view. -/
theorem Value.ExposedMB.trichotomy_m20 {root w : Value} {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hr : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S)
    (hg : root.VariantsGuarded_m637) :
    (α₀ ∈ root.initLfts ∧ ∀ b, α = some b → b ∈ root.toBC.lifetimes) ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool),
        S = Q ++ e :: R ∧ Read root Q (.adt T n false hd τs υs ηs ζ φ) := by
  rcases Value.path_trichotomy_m20 hr hg with (hns | harl) | hvis | hf
  · exact absurd hexp.1 hns
  · exact absurd harl hexp.2.2
  · refine .inl ⟨Read.initLfts_subset hr hvis
      (Value.ownInitLfts_subset_initLfts _ (by simp [Value.ownInitLfts])), fun b hb => ?_⟩
    subst hb
    exact Read.toBC_lifetimes_subset hr hvis (by simp [Value.toBC, BC.Ty.lifetimes])
  · exact .inr hf


/-! ### Swapping the header of a constructed value for a folded one -/

section Swap

variable {T : String} {n : Nat} {τs τs' : List BC.Ty} {υs : List Value} {hd : Option AdtHeader}
  {γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {c : Value}

theorem Value.foldSwap_mutRead_m20 (hc : υs[k]? = some c) :
    MutRead (.adt T n true none τs υs [] none false) [.field k] c :=
  .fieldAdt rfl hc rfl (.base rfl rfl)

theorem Value.foldSwap_unfolded_m20 (hc : υs[k]? = some c) :
    (Value.adt T n true none τs υs [] none false).UnfoldedPath [.field k] :=
  .step (c := c) rfl (by simp [Value.childAt, hc]) (fun he _ => by cases he; rfl) (.nil rfl)

theorem Value.foldSwap_spine_m20 {cons : Bool} {hd' : Option AdtHeader} {τs'' : List BC.Ty}
    {ηs : List Lifetime} {ζ' : Option Lifetime} {φ' : Bool} (hc : υs[k]? = some c) :
    (Value.adt T n cons hd' τs'' υs ηs ζ' φ').FoldedSpineAlong [.field k] := by
  simp [Value.FoldedSpineAlong, hc]

theorem Value.foldSwap_read_m20 {cons : Bool} {hd' : Option AdtHeader} {τs'' : List BC.Ty}
    {ηs : List Lifetime} {ζ' : Option Lifetime} {φ' : Bool} (hc : υs[k]? = some c) :
    Read (Value.adt T n cons hd' τs'' υs ηs ζ' φ') [.field k] c :=
  Read.cons_iff.mpr ⟨c, by simp [Value.childAt, hc], .base rfl rfl⟩

/-- A landing below a field of the constructed value is one below the folded value. -/
theorem Value.LandedAt.foldSwap_m20 {E : Env} {Y : PathElems} {a : Lifetime}
    (hc : υs[k]? = some c)
    (h : (Value.adt T n true none τs υs [] none false).LandedAt D E (.field k :: Y) a) :
    (Value.adt T n false hd τs' υs γs ζ φ).LandedAt D E (.field k :: Y) a := by
  have hcL := Value.LandedAt.down_m18 (Q := [.field k]) h (Value.foldSwap_mutRead_m20 hc)
    (Value.foldSwap_unfolded_m20 hc) (Value.foldSwap_spine_m20 hc)
  simpa using hcL.under_m18 (Value.foldSwap_read_m20 (hd' := hd) (τs'' := τs') (ηs := γs)
    (ζ' := ζ) (φ' := φ) (cons := false) hc)

/-- Deep below ⊥ below a field of the constructed value is so below the folded value. -/
theorem Value.BelowBotD.foldSwap_m20 {Y : PathElems} (hc : υs[k]? = some c)
    (h : (Value.adt T n true none τs υs [] none false).BelowBotD D (.field k :: Y)) :
    (Value.adt T n false hd τs' υs γs ζ φ).BelowBotD D (.field k :: Y) := by
  have hcL := Value.BelowBotD.down_m18 (Q := [.field k]) h (Value.foldSwap_mutRead_m20 hc)
    (Value.foldSwap_unfolded_m20 hc)
  simpa using hcL.under_m18 (Value.foldSwap_read_m20 hc) (Value.foldSwap_spine_m20 hc)

/-- Activated content below a field of the constructed value is so below the folded value. -/
theorem Value.InArlArbContent.foldSwap_m20 {Y : PathElems} (hc : υs[k]? = some c)
    (h : (Value.adt T n true none τs υs [] none false).InArlArbContent (.field k :: Y)) :
    (Value.adt T n false hd τs' υs γs ζ φ).InArlArbContent (.field k :: Y) := by
  have hcL := Value.InArlArbContent.down_m18 (Q := [.field k]) h (Value.foldSwap_mutRead_m20 hc)
    (Value.foldSwap_unfolded_m20 hc)
  simpa using hcL.under_m18 (Value.foldSwap_read_m20 (hd' := hd) (τs'' := τs') (ηs := γs)
    (ζ' := ζ) (φ' := φ) (cons := false) hc)

/-- A hiding fold below a field of the constructed value is one below the folded value. -/
theorem Value.InsideFoldedHidingChainAlong.foldSwap_m20 {E : Env} {Y : PathElems}
    {a : Lifetime} (hc : υs[k]? = some c)
    (h : (Value.adt T n true none τs υs [] none false).InsideFoldedHidingChainAlong E
      (.field k :: Y) a) :
    (Value.adt T n false hd τs' υs γs ζ φ).InsideFoldedHidingChainAlong E (.field k :: Y) a := by
  have hcL := Value.InsideFoldedHidingChainAlong.down_m18 (Q := [.field k]) h
    (Value.foldSwap_mutRead_m20 hc) (Value.foldSwap_unfolded_m20 hc)
  simpa using hcL.under_m18 (Value.foldSwap_read_m20 (hd' := hd) (τs'' := τs') (ηs := γs)
    (ζ' := ζ) (φ' := φ) (cons := false) hc)

/-- A read strictly below the folded value is one strictly below the constructed value. -/
theorem Read.foldSwap_m20 {e : PathElem} {Y : PathElems} {y : Value} {cons cons' : Bool}
    {hd₁ hd₂ : Option AdtHeader} {τs₁ τs₂ : List BC.Ty} {ηs₁ ηs₂ : List Lifetime}
    {ζ₁ ζ₂ : Option Lifetime} {φ₁ φ₂ : Bool}
    (h : Read (Value.adt T n cons hd₁ τs₁ υs ηs₁ ζ₁ φ₁) (e :: Y) y) :
    Read (Value.adt T n cons' hd₂ τs₂ υs ηs₂ ζ₂ φ₂) (e :: Y) y := by
  obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
  refine Read.cons_iff.mpr ⟨c', ?_, hr⟩
  cases e with
  | field i => simpa [Value.childAt] using hc'
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc'

/-- A landing subject strictly below the folded value is one of the constructed value. -/
theorem Value.LandSubjectAt.foldSwap_m20 {e : PathElem} {Y : PathElems} {a : Lifetime}
    {cons cons' : Bool} {hd₁ hd₂ : Option AdtHeader} {τs₁ τs₂ : List BC.Ty}
    {ηs₁ ηs₂ : List Lifetime} {ζ₁ ζ₂ : Option Lifetime} {φ₁ φ₂ : Bool}
    (h : (Value.adt T n cons hd₁ τs₁ υs ηs₁ ζ₁ φ₁).LandSubjectAt (e :: Y) a) :
    (Value.adt T n cons' hd₂ τs₂ υs ηs₂ ζ₂ φ₂).LandSubjectAt (e :: Y) a := by
  obtain ⟨y, hr, hy⟩ := Value.LandSubjectAt.split_tuD h
  exact Value.LandSubjectAt.of_read_tuD (Read.foldSwap_m20 hr) hy

end Swap

/-- An ADT is no landing subject (round m20). -/
theorem Value.adt_not_landSubjectAt_nil_m20 {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {a : Lifetime} :
    ¬ (Value.adt T n cons hd τs υs ηs ζ φ).LandSubjectAt [] a := by
  intro h
  obtain ⟨y, hr, hy⟩ := h.own_m20
  cases Read.det hr (.base rfl rfl)
  simp [Value.ownInitLfts] at hy

/-- A folded value read in the written root off the written slot is one of the source root
    (round m20). -/
theorem Write.folded_back_m20 {root root' x : Value} {W Q₁ : PathElems} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hw : Write root' W x root) (hW : ¬ W <+: Q₁)
    (hr : Read root' Q₁ (.adt T n false hd τs υs ηs ζ φ)) :
    ∃ υs', Read root Q₁ (.adt T n false hd τs υs' ηs ζ φ) := by
  obtain ⟨u, hru, hu⟩ := Write.read_not_below_tuD hw hr hW
  rcases hu with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨υs, hru⟩
  · obtain ⟨vs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
    exact ⟨vs', hru⟩

/-! ### `loans_landed` across Reorg-Fold -/

/-- **`loans_landed` across Reorg-Fold** (round m20), modulo the typing residue
    `Env.FoldedSubjectsAvoid_m59D` (its loan clause): the constructed value read at the mutable unfolded path `Q` of
    the named binding `i` is replaced by its folded form hiding `γ⃗`. -/
theorem Env.LoansLanded.fold_m20 {Γ₀ Γ' : BC.LftCtx} {Ω : Env} {i : Nat} {x₀ : String}
    {root root' : Value} {Q : PathElems} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {υs : List Value} {hd : Option AdtHeader} {γs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (h : Env.LoansLanded D Γ₀ Ω) (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hm : MutRead root Q (.adt T n true none τs υs [] none false)) (hu : root.UnfoldedPath Q)
    (hw : Write root Q (.adt T n false hd τs' υs γs ζ φ) root')
    (hH : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i root') a)
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ₀.frozen)
    (hinit : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → ∀ a ∈ w.initLfts, a ∉ γs)
    (hvg : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → w.VariantsGuarded_m637)
    (hγfr : ∀ a ∈ γs, a ∉ Γ₀.frozen) (hres : Env.FoldedSubjectsAvoid_m59D D Γ₀ γs Ω i Q) :
    Env.LoansLanded D Γ' (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hr := hm.toRead
  have hrev := Write.reverse_tuD hw hr
  intro j x r P a hb hlP hc
  have hcase : (a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ₀.frozen)) ∨
      (a ∈ γs ∧ j < Ω.curFrame.bindings.length) := by
    rcases hc with hc | ⟨hj, hf⟩
    · rcases (hH a).mp hc with h' | h'
      · exact .inl (.inl h')
      · by_cases hjo : Ω.curFrame.bindings.length ≤ j
        · exact .inl (.inr ⟨hjo, hγfr a h'⟩)
        · exact .inr ⟨h', Nat.lt_of_not_le hjo⟩
    · exact .inl (.inr ⟨hcur ▸ hj, hfr a hf⟩)
  by_cases hji : j = i
  · subst hji
    have hb' := hb
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨hx, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    by_cases hQP : Q <+: P
    · obtain ⟨X, rfl⟩ := hQP
      cases X with
      | nil =>
          obtain ⟨y, hry, hy⟩ := Value.LandSubjectAt.split_tuD hlP
          rw [List.append_nil] at hry
          cases Read.det hry hw.readback
          exact absurd hy Value.adt_not_landSubjectAt_nil_m20
      | cons e Y =>
          rcases hcase with hc₀ | hγ
          · obtain ⟨y, hry, hy⟩ := Value.LandSubjectAt.split_tuD hlP
            have hrY := Read.down_m18 hw.readback hry
            have hrY₀ := Read.foldSwap_m20 (cons' := true) (hd₂ := none) (τs₂ := τs)
              (ηs₂ := []) (ζ₂ := none) (φ₂ := false) hrY
            have hl₀ : root.LandSubjectAt (Q ++ e :: Y) a :=
              Value.LandSubjectAt.of_read_tuD (hr.append hrY₀) hy
            have hL := h j x₀ root (Q ++ e :: Y) a hget hl₀ hc₀
            refine Value.LandedAt.of_chain_m18 ?_ (hC a)
            by_cases hQ : root.FoldedSpineAlong Q
            · have hv := hL.down_m18 hm hu hQ
              obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrY₀
              cases e with
              | field k =>
                  simp only [Value.childAt] at hc
                  exact (hv.foldSwap_m20 (hd := hd) (τs' := τs') (γs := γs) (ζ := ζ) (φ := φ)
                    hc).under_m18 hw.readback
              | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
            · refine .inl fun hs => hQ ?_
              exact (Value.FoldedSpineAlong.writeAt_iff_m18 hr hw).mp
                (Value.FoldedSpineAlong.of_append_m18 hs)
          · exact .inr (.inr (.inr ⟨Q, e, Y, T, n, hd, τs', υs, γs, ζ, φ, rfl, hw.readback,
              .inl hγ.1⟩))
    · rcases hcase with hc₀ | hγ
      · have hl₀ : root.LandSubjectAt P a := Value.LandSubjectAt.write_tuD hlP hrev hQP
        exact ((h j x₀ root P a hget hl₀ hc₀).writeNH_m13 hw hr hQP
          (by simp [Value.HoldsLiveRes])).of_chain_m18 (hC a)
      · obtain ⟨hγ, hjc⟩ := hγ
        by_cases hF : root'.FoldedSpineAlong P
        swap
        · exact .inl hF
        by_cases hA : root'.InArlArbContent P
        · exact .inr (.inr (.inl hA))
        rcases (hlP.trichotomy_m20 (hvg _ _ _ hb)) with hl | hI | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁, υs₁, ηs₁, ζ₁, φ₁,
            rfl, hrQ₁⟩
        · rcases hl with hns | harl
          · exact .inl hns
          · exact .inr (.inr (.inl harl))
        · exact absurd hγ (hinit j x root' hb a hI)
        · /- round m59: below a `⊥` (`Env.FoldedLoansBot_m59D`, after P-WRAP-C), which the write
             off the folded node keeps -/
          have hQQ₁ : ¬ Q <+: Q₁ := fun h' => hQP (h'.trans (List.prefix_append _ _))
          obtain ⟨υs', hrQ₀⟩ := Write.folded_back_m20 hrev hQQ₁ hrQ₁
          have hl₀ : root.LandSubjectAt (Q₁ ++ e :: R) a :=
            Value.LandSubjectAt.write_tuD hlP hrev hQP
          have hB := hres.1 j x₀ root Q₁ e R T₁ n₁ hd₁ τs₁ υs' ηs₁ ζ₁ φ₁ hjc hget hrQ₀
            (.inr hQQ₁) a hl₀
            (Value.FoldedSpineAlong.write_tuD hF hrev fun e' Y he => hQP ⟨e' :: Y, he.symm⟩)
            (fun h' => hA (h'.write_tuD hw hQP)) hγ
          exact ((show root.LandedAt D Ω (Q₁ ++ e :: R) a from .inr (.inl hB)).writeNH_m13 hw hr
            hQP (by simp [Value.HoldsLiveRes])).of_chain_m18 (hC a)
  · have hb₀ := hb
    rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb₀
    rcases hcase with hc₀ | hγ
    · exact (h j x r P a hb₀ hlP hc₀).of_chain_m18 (hC a)
    · obtain ⟨hγ, hjc⟩ := hγ
      by_cases hF : r.FoldedSpineAlong P
      swap
      · exact .inl hF
      by_cases hA : r.InArlArbContent P
      · exact .inr (.inr (.inl hA))
      rcases (hlP.trichotomy_m20 (hvg _ _ _ hb)) with hl | hI | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁, υs₁, ηs₁, ζ₁, φ₁,
          rfl, hrQ₁⟩
      · rcases hl with hns | harl
        · exact .inl hns
        · exact .inr (.inr (.inl harl))
      · exact absurd hγ (hinit j x r hb a hI)
      · exact .inr (.inl (hres.1 j x r Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hjc hb₀ hrQ₁ (.inl hji)
          a hlP hF hA hγ))


/-! ### The walk forgets free lifetimes (landing reading) -/

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

/-- Proof-only (round m20): a lifetime annotation with its free lifetime erased (a bound one is
    kept: an ADT type the walk follows has free or empty lifetime arguments). -/
def LftVar.erase_m20 : Option LftVar → Option LftVar
  | some (.bound b) => some (.bound b)
  | _ => none

/-- Proof-only (round m20): **the landing-walk image of a type**: the walk image with the free
    lifetimes erased, which the landing walk (`lt = true`) never reads. -/
def Ty.lftErase_m20 : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (LftVar.erase_m20 α) (lftErase_m20 τ_p) (lftErase_m20 τ_c)
  | .mutLoan α τ => .mutLoan (LftVar.erase_m20 α) (lftErase_m20 τ)
  | .shrBorrow α τ => .shrBorrow (LftVar.erase_m20 α) (lftErase_m20 τ)
  | .shrLoan α τ => .shrLoan (LftVar.erase_m20 α) (lftErase_m20 τ)
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (LftVar.erase_m20 α) (lftErase_m20 τ_p) (LftVar.erase_m20 β) (lftErase_m20 τ_f)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (LftVar.erase_m20 α) (lftErase_m20 τ_p) (lftErase_m20 τ_c) (LftVar.erase_m20 β)
        (lftErase_m20 τ_f)
  | .box τ => .box (lftErase_m20 τ)
  | .tuple τs => .tuple (τs.map lftErase_m20)
  | .adt T αs τs => .adt T (αs.map LftVar.erase_m20) (τs.map lftErase_m20)
  | .cons T n _ υs => .cons T n [] (υs.map lftErase_m20)
  | .variants T _ V => .variants T [] (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map lftErase_m20))
  | .bot _ => .bot (.tuple [])
  | .fnPtr _ _ _ _ => .fnPtr 0 [] [] (.tuple [])
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (lftErase_m20 τ₀) (lftErase_m20 τ₁)

/-- The landing-walk image of a set of variants maps its variants (merge m637). -/
theorem Ty.lftErase_variants_m20 (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).lftErase_m20 =
      .variants T [] (V.map (Option.map (List.map Ty.lftErase_m20))) := by
  simp only [Ty.lftErase_m20]
  congr 1
  refine List.map_congr_left fun υs? _ => ?_
  cases υs? with
  | none => rfl
  | some υs => rfl

/-- An instantiated free lifetime is erased when the arguments are free or empty (round m20). -/
theorem TypeDecl.substLftVar_erase_m20 (T_d : TypeDecl) {L₁ L₂ : List (Option LftVar)}
    (h₁ : ∀ x ∈ L₁, LftVar.erase_m20 x = none) (h₂ : ∀ x ∈ L₂, LftVar.erase_m20 x = none)
    (α : Option LftVar) :
    LftVar.erase_m20 (T_d.substLftVar L₁ α) = LftVar.erase_m20 (T_d.substLftVar L₂ α) := by
  have key : ∀ (L : List (Option LftVar)), (∀ x ∈ L, LftVar.erase_m20 x = none) →
      ∀ a, LftVar.erase_m20 (T_d.lftArg L a) = none := by
    intro L hL a
    unfold TypeDecl.lftArg
    cases T_d.lifetimes.findIdx? (fun b => b.name = a) with
    | none => rfl
    | some i =>
        show LftVar.erase_m20 ((L[i]?).getD none) = none
        cases hi : L[i]? with
        | none => rfl
        | some x => simpa using hL x (List.mem_of_getElem? hi)
  cases α with
  | none => rfl
  | some v =>
      cases v with
      | free a => simp only [TypeDecl.substLftVar, key L₁ h₁ a, key L₂ h₂ a]
      | bound b => rfl

/-- **The landing-walk image of an instantiation depends only on the images of the type
    arguments**, when the lifetime arguments are free or empty (round m20). -/
theorem Ty.lftErase_substDecl_congr_m20 (T_d : TypeDecl) {τs τs' : List Ty}
    (h : τs.map Ty.lftErase_m20 = τs'.map Ty.lftErase_m20) (f : Ty)
    {L₁ L₂ : List (Option LftVar)} (hL₁ : ∀ x ∈ L₁, LftVar.erase_m20 x = none)
    (hL₂ : ∀ x ∈ L₂, LftVar.erase_m20 x = none) :
    (f.substDecl T_d L₁ τs).lftErase_m20 = (f.substDecl T_d L₂ τs').lftErase_m20 := by
  suffices key : ∀ f : Ty, ∀ (L₁ L₂ : List (Option LftVar)),
      (∀ x ∈ L₁, LftVar.erase_m20 x = none) → (∀ x ∈ L₂, LftVar.erase_m20 x = none) →
      (f.substDecl T_d L₁ τs).lftErase_m20 = (f.substDecl T_d L₂ τs').lftErase_m20 from
    key f L₁ L₂ hL₁ hL₂
  intro f
  apply Ty.rec
    (motive_1 := fun f => ∀ (L₁ L₂ : List (Option LftVar)),
      (∀ x ∈ L₁, LftVar.erase_m20 x = none) → (∀ x ∈ L₂, LftVar.erase_m20 x = none) →
      (f.substDecl T_d L₁ τs).lftErase_m20 = (f.substDecl T_d L₂ τs').lftErase_m20)
    (motive_2 := fun fs => ∀ (L₁ L₂ : List (Option LftVar)),
      (∀ x ∈ L₁, LftVar.erase_m20 x = none) → (∀ x ∈ L₂, LftVar.erase_m20 x = none) →
      (fs.map (Ty.substDecl T_d L₁ τs)).map Ty.lftErase_m20 =
        (fs.map (Ty.substDecl T_d L₂ τs')).map Ty.lftErase_m20)
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (L₁ L₂ : List (Option LftVar)),
      (∀ x ∈ L₁, LftVar.erase_m20 x = none) → (∀ x ∈ L₂, LftVar.erase_m20 x = none) →
      (υs.map (Ty.substDecl T_d L₁ τs)).map Ty.lftErase_m20 =
        (υs.map (Ty.substDecl T_d L₂ τs')).map Ty.lftErase_m20)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (L₁ L₂ : List (Option LftVar)),
      (∀ x ∈ L₁, LftVar.erase_m20 x = none) → (∀ x ∈ L₂, LftVar.erase_m20 x = none) →
      (υs.map (Ty.substDecl T_d L₁ τs)).map Ty.lftErase_m20 =
        (υs.map (Ty.substDecl T_d L₂ τs')).map Ty.lftErase_m20)
    (t := f)
  case lit | symbolic => intros; simp only [Ty.substDecl]
  case var =>
    intro a L₁ L₂ _ _
    have hv : ∀ a, Ty.lftErase_m20 (.var a) = .var a := fun _ => by simp [Ty.lftErase_m20]
    simp only [Ty.substDecl]
    rw [TypeDecl.tyArg_getD_map_m19 T_d Ty.lftErase_m20 hv τs a,
      TypeDecl.tyArg_getD_map_m19 T_d Ty.lftErase_m20 hv τs' a, h]
  case tuple =>
    intro vs ih L₁ L₂ h₁ h₂
    have := ih L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, List.map_map] at this ⊢
    rw [this]
  case mutBorrow =>
    intro α p q ihp ihq L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, ihp L₁ L₂ h₁ h₂, ihq L₁ L₂ h₁ h₂,
      TypeDecl.substLftVar_erase_m20 T_d h₁ h₂]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, ih L₁ L₂ h₁ h₂, TypeDecl.substLftVar_erase_m20 T_d h₁ h₂]
  case resBorrow =>
    intro α p β f ihp ihf L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, ihp L₁ L₂ h₁ h₂, ihf L₁ L₂ h₁ h₂,
      TypeDecl.substLftVar_erase_m20 T_d h₁ h₂]
  case resLoan =>
    intro α p q β f ihp ihq ihf L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, ihp L₁ L₂ h₁ h₂, ihq L₁ L₂ h₁ h₂, ihf L₁ L₂ h₁ h₂,
      TypeDecl.substLftVar_erase_m20 T_d h₁ h₂]
  case box =>
    intro v ih L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, ih L₁ L₂ h₁ h₂]
  case adt =>
    intro T αs vs ih L₁ L₂ h₁ h₂
    have := ih L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, List.map_map] at this ⊢
    rw [this]
    congr 1
    exact List.map_congr_left fun α _ => TypeDecl.substLftVar_erase_m20 T_d h₁ h₂ α
  case cons =>
    intro T n vs ws _ ihw L₁ L₂ h₁ h₂
    have := ihw L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, List.map_map] at this ⊢
    rw [this]
  case bot | fnPtr => intros; simp only [Ty.substDecl, Ty.lftErase_m20]
  case ifThenElse =>
    intro s v w ihv ihw L₁ L₂ h₁ h₂
    simp only [Ty.substDecl, Ty.lftErase_m20, ihv L₁ L₂ h₁ h₂, ihw L₁ L₂ h₁ h₂]
  case variants =>
    intro U υs V _ ihV L₁ L₂ h₁ h₂
    rw [Ty.substDecl_variants, Ty.substDecl_variants, Ty.lftErase_variants_m20,
      Ty.lftErase_variants_m20, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun υs? hυs? => ?_
    cases υs? with
    | none => rfl
    | some ws =>
        simp only [Function.comp_apply, Option.map_some, List.map_map]
        have := ihV ws hυs? L₁ L₂ h₁ h₂
        simp only [List.map_map] at this
        rw [this]
  case nil => intros; rfl
  case cons =>
    intro v vs ih ihs L₁ L₂ h₁ h₂
    simp only [List.map_cons, ih L₁ L₂ h₁ h₂, ihs L₁ L₂ h₁ h₂]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Optional free lifetimes are erased (round m20). -/
theorem LftVar.erase_ofOpt_m20 (α : Option Lifetime) : LftVar.erase_m20 (LftVar.ofOpt α) = none := by
  cases α with
  | none => rfl
  | some a => rfl

/-- A lifetime-argument list whose erasure is that of optional free lifetimes is one
    (round m20). -/
theorem LftVar.ofOpt_of_erase_m20 :
    ∀ {αs : List (Option Lifetime)} {βs : List (Option LftVar)},
      βs.map LftVar.erase_m20 = (αs.map LftVar.ofOpt).map LftVar.erase_m20 →
      ∃ αs' : List (Option Lifetime), βs = αs'.map LftVar.ofOpt
  | [], [], _ => ⟨[], rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | α :: αs, β :: βs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨αs', rfl⟩ := LftVar.ofOpt_of_erase_m20 (αs := αs) (βs := βs)
        (by simpa using h₂)
      rw [LftVar.erase_ofOpt_m20] at h₁
      cases β with
      | none => exact ⟨none :: αs', rfl⟩
      | some v =>
          cases v with
          | free a => exact ⟨some a :: αs', rfl⟩
          | bound b => simp [LftVar.erase_m20] at h₁

/-- The field types of a declaration only depend, up to the landing-walk image, on the images of
    the type arguments, whatever the free lifetime arguments (round m20). -/
theorem TypeDecl.fieldTypesExists_lftErase_m20 (T_d : TypeDecl) (n : Nat)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (γs γs' : List (Option Lifetime))
    (h : τs'.map Ty.lftErase_m20 = τs.map Ty.lftErase_m20) {k : Nat} {τ : Ty}
    (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) :
    ∃ τ', (T_d.fieldTypesExists n αs' τs' γs')[k]? = some τ' ∧
      τ'.lftErase_m20 = τ.lftErase_m20 := by
  rw [TypeDecl.fieldTypesExists_eq_substDecl] at hk ⊢
  rw [List.getElem?_map] at hk ⊢
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hk
  have hL : ∀ (L : List (Option Lifetime)), ∀ x ∈ L.map LftVar.ofOpt, LftVar.erase_m20 x = none :=
    fun L x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact LftVar.erase_ofOpt_m20 y
  exact ⟨_, by rw [hf]; rfl, Ty.lftErase_substDecl_congr_m20 _ h f (hL _) (hL _)⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The landing walk only reads the landing-walk image of its type** (round m20). -/
theorem Value.StructAtD.lftErase_m20 {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true v τ P u) :
    ∀ {τ' : BC.Ty}, τ'.lftErase_m20 = τ.lftErase_m20 →
      ∃ u', Value.StructAtD D true v τ' P u' ∧ u'.lftErase_m20 = u.lftErase_m20 := by
  induction h with
  | nil => exact fun {τ'} hτ => ⟨τ', .nil, hτ⟩
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt _ _ ih₀ ih₁ =>
      intro τ' hτ
      cases τ' with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.ifThenElse.injEq] at hτ
          obtain ⟨rfl, h₀, h₁⟩ := hτ
          obtain ⟨u₀, hu₀, he₀⟩ := ih₀ h₀
          obtain ⟨u₁, hu₁, he₁⟩ := ih₁ h₁
          cases u₀ with
          | bot B₀ =>
              cases u₁ with
              | bot B₁ => exact ⟨_, .tyIte hlt hu₀ hu₁, by simp [BC.Ty.lftErase_m20]⟩
              | _ => simp [BC.Ty.lftErase_m20] at he₁
          | _ => simp [BC.Ty.lftErase_m20] at he₀
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | botBelow hlt =>
      intro τ' hτ
      cases τ' with
      | bot A' => exact ⟨_, .botBelow hlt, by simp [BC.Ty.lftErase_m20]⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | tyMutLoan hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | mutLoan α' τ₀ =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.mutLoan.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2
          exact ⟨u', .tyMutLoan hlt hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | tyShrLoan hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | shrLoan α' τ₀ =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.shrLoan.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2
          exact ⟨u', .tyShrLoan hlt hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | tyMutLoanE _ ih =>
      intro τ' hτ
      cases τ' with
      | mutLoan α' τ₀ =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.mutLoan.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2
          exact ⟨u', .tyMutLoan rfl hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | tyShrLoanE _ ih =>
      intro τ' hτ
      cases τ' with
      | shrLoan α' τ₀ =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.shrLoan.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2
          exact ⟨u', .tyShrLoan rfl hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | tyResLoan hlt hres _ ih =>
      intro τ' hτ
      cases τ' with
      | resLoan α' p' c' β' f' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.resLoan.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2.2.2.2
          exact ⟨u', .tyResLoan hlt hres hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | resLoanCur hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | resLoan α' p' c' β' f' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.resLoan.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2.2.1
          exact ⟨u', .resLoanCur hlt hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | @ite s b w τ_i_0 τ'' τ₀ τ₁ u P _ ih =>
      intro τ' hτ
      cases τ' with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.ifThenElse.injEq] at hτ
          obtain ⟨rfl, h₀, h₁⟩ := hτ
          have hb : (if b then τ₀' else τ₁').lftErase_m20 =
              (if b then τ₀ else τ₁).lftErase_m20 := by
            cases b with
            | true => exact h₀
            | false => exact h₁
          obtain ⟨u', hu', he⟩ := ih hb
          exact ⟨u', .ite hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | vIte _ ih =>
      intro τ' hτ
      obtain ⟨u', hu', he⟩ := ih hτ
      exact ⟨u', .vIte hu', he⟩
  | vLoan hl hsp hres _ ih =>
      intro τ' hτ
      obtain ⟨u', hu', he⟩ := ih hτ
      exact ⟨u', .vLoan hl hsp hres hu', he⟩
  | box _ ih =>
      intro τ' hτ
      cases τ' with
      | box τ₀ =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.box.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ
          exact ⟨u', .box hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | mutBorrow _ ih =>
      intro τ' hτ
      cases τ' with
      | mutBorrow β' p' c' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.mutBorrow.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2.2
          exact ⟨u', .mutBorrow hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | resBorrow hlt _ ih =>
      intro τ' hτ
      cases τ' with
      | resBorrow α' c' β' f' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.resBorrow.injEq] at hτ
          obtain ⟨u', hu', he⟩ := ih hτ.2.1
          exact ⟨u', .resBorrow hlt hu', he⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | tuple hwi hτi _ ih =>
      intro τ' hτ
      cases τ' with
      | tuple τs' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.tuple.injEq] at hτ
          obtain ⟨τi', hτi', he⟩ := List.getElem?_of_map_eq_m19 hτ hτi
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .tuple hwi hτi' hu', he'⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | cons hwk hυ _ ih =>
      intro τ' hτ
      cases τ' with
      | cons T' n' τs'' υs' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.cons.injEq] at hτ
          obtain ⟨rfl, rfl, -, hυs⟩ := hτ
          obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυ
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .cons hwk hυ' hu', he'⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | @variants T n c h τs' vs ηs ζ φ τs V υs k w υ u P hltV hnV hwk hυ _ ih =>
      intro τ' hτ
      cases τ' with
      | variants T' τs'' V' =>
          rw [BC.Ty.lftErase_variants_m20, BC.Ty.lftErase_variants_m20] at hτ
          simp only [BC.Ty.variants.injEq] at hτ
          obtain ⟨rfl, -, hV⟩ := hτ
          have hl : BC.Variants.lookup (V'.map (Option.map (List.map BC.Ty.lftErase_m20))) n =
              some (υs.map BC.Ty.lftErase_m20) := by
            rw [hV, BC.Variants.lookup_map_optMap, hnV, Option.map_some]
          obtain ⟨υs', hnV', hυs⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl
          obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυ
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .variants hltV hnV' hwk hυ' hu', he'⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ
  | @vField T n τsF vs VF τF k w υ u P hltV hwk hυ _ ih =>
      intro τ' hτ
      cases hυ with
      | @variants τs W υs υ hnV hυk =>
          cases τ' with
          | variants T' τs'' V' =>
              rw [BC.Ty.lftErase_variants_m20, BC.Ty.lftErase_variants_m20] at hτ
              simp only [BC.Ty.variants.injEq] at hτ
              obtain ⟨rfl, -, hV⟩ := hτ
              have hl : BC.Variants.lookup (V'.map (Option.map (List.map BC.Ty.lftErase_m20)))
                  n = some (υs.map BC.Ty.lftErase_m20) := by
                rw [hV, BC.Variants.lookup_map_optMap, hnV, Option.map_some]
              obtain ⟨υs', hnV', hυs⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hl
              obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυk
              obtain ⟨u', hu', he'⟩ := ih he
              exact ⟨u', .vField hltV hwk (.variants hnV' hυ') hu', he'⟩
          | _ => simp [BC.Ty.lftErase_m20] at hτ
      | cons hυk =>
          cases τ' with
          | cons T' n' τs'' υs' =>
              simp only [BC.Ty.lftErase_m20, BC.Ty.cons.injEq] at hτ
              obtain ⟨rfl, rfl, -, hυs⟩ := hτ
              obtain ⟨υ', hυ', he⟩ := List.getElem?_of_map_eq_m19 hυs hυk
              obtain ⟨u', hu', he'⟩ := ih he
              exact ⟨u', .vField hltV hwk (.cons hυ') hu', he'⟩
          | _ => simp [BC.Ty.lftErase_m20] at hτ
      | @adt T_d αsT τsT _ hT hτk =>
          cases τ' with
          | adt T' αs' τsT' =>
              simp only [BC.Ty.lftErase_m20, BC.Ty.adt.injEq] at hτ
              obtain ⟨rfl, hαs, hτs⟩ := hτ
              obtain ⟨αsT', rfl⟩ := BC.LftVar.ofOpt_of_erase_m20 hαs
              rw [Value.fieldTypes_getElem?_nil_m637S] at hτk
              obtain ⟨τk', hτk', he⟩ :=
                BC.TypeDecl.fieldTypesExists_lftErase_m20 T_d _ (αs' := αsT') _ _ hτs hτk
              rw [← Value.fieldTypes_getElem?_nil_m637S] at hτk'
              obtain ⟨u', hu', he'⟩ := ih he
              exact ⟨u', .vField hltV hwk (.adt hT hτk') hu', he'⟩
          | _ => simp [BC.Ty.lftErase_m20] at hτ
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτk _ ih =>
      intro τ' hτ
      cases τ' with
      | adt T' αs' τsT' =>
          simp only [BC.Ty.lftErase_m20, BC.Ty.adt.injEq] at hτ
          obtain ⟨rfl, hαs, hτs⟩ := hτ
          obtain ⟨αsT', rfl⟩ := BC.LftVar.ofOpt_of_erase_m20 hαs
          obtain ⟨τk', hτk', he⟩ :=
            BC.TypeDecl.fieldTypesExists_lftErase_m20 T_d n (αs' := αsT') _ _ hτs hτk
          obtain ⟨u', hu', he'⟩ := ih he
          exact ⟨u', .adt hT hwk hτk' hu', he'⟩
      | _ => simp [BC.Ty.lftErase_m20] at hτ


/-! ### The landing walk across the fold of a node -/

section FoldWalk

variable {T : String} {n : Nat} {τs τs' : List BC.Ty} {υs : List Value} {hd : Option AdtHeader}
  {γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- **A landing walk from a constructed value is one from its folded form** (round m20): the
    walk reads the same children; at a field step against the ADT type, the declared field type
    differs only in its existential lifetimes, which the landing walk does not read. -/
theorem Value.StructAtD.foldNode_m20 {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true x τ P u)
    (hx : x = .adt T n true none τs υs [] none false) :
    ∃ u', Value.StructAtD D true (.adt T n false hd τs' υs γs ζ φ) τ P u' ∧
      ∀ A, u = .bot A → ∃ A', u' = .bot A' := by
  induction h with
  | nil => exact ⟨_, .nil, fun A hA => ⟨A, hA⟩⟩
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt _ _ ih₀ ih₁ =>
      subst hx
      obtain ⟨u₀, hu₀, hb₀⟩ := ih₀ rfl
      obtain ⟨u₁, hu₁, hb₁⟩ := ih₁ rfl
      obtain ⟨B₀, rfl⟩ := hb₀ A₀ rfl
      obtain ⟨B₁, rfl⟩ := hb₁ A₁ rfl
      exact ⟨_, .tyIte hlt hu₀ hu₁, fun A hA => ⟨B₀, rfl⟩⟩
  | botBelow hlt => exact ⟨_, .botBelow hlt, fun A hA => ⟨A, hA⟩⟩
  | tyMutLoan hlt _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyMutLoan hlt hu', hb⟩
  | tyShrLoan hlt _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyShrLoan hlt hu', hb⟩
  | tyMutLoanE _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyMutLoanE hu', hb⟩
  | tyShrLoanE _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyShrLoanE hu', hb⟩
  | tyResLoan hlt _ _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyResLoan hlt (by simp [Value.HoldsLiveRes]) hu', hb⟩
  | resLoanCur => cases hx
  | ite => cases hx
  | vIte => cases hx
  | vLoan hl =>
      subst hx
      simp [Value.childAt] at hl
  | box => cases hx
  | mutBorrow => cases hx
  | resBorrow => cases hx
  | tuple => cases hx
  | cons hwk hυ h' _ =>
      cases hx
      exact ⟨_, .cons hwk hυ h', fun A hA => ⟨A, hA⟩⟩
  | variants hltV hnV hwk hυ h' _ =>
      cases hx
      exact ⟨_, .variants hltV hnV hwk hυ h', fun A hA => ⟨A, hA⟩⟩
  | vField => cases hx
  | @adt T₀ n₀ c₀ h₀ τs₀ vs ηs ζ₀ φ₀ T_d αsT τsT k w τk u P hT hwk hτk hst _ =>
      cases hx
      obtain ⟨τk', hτk', he⟩ := BC.TypeDecl.fieldTypesExists_lftErase_m20 T_d n (αs' := αsT)
        [] (γs.map some) rfl (by simpa using hτk)
      obtain ⟨u', hu', he'⟩ := hst.lftErase_m20 he
      refine ⟨u', .adt hT hwk (by simpa using hτk') hu', fun A hA => ?_⟩
      subst hA
      cases u' with
      | bot A' => exact ⟨A', rfl⟩
      | _ => simp [BC.Ty.lftErase_m20] at he'

/-- **A landing walk through a constructed node is one through its folded form** written in its
    place (round m20; the fold twin of `Value.StructAtD.iteIns_m18`). -/
theorem Value.StructAtD.foldIns_m20 {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true x τ P u) :
    ∀ {W Y : PathElems} {x' : Value}, P = W ++ Y →
      Read x W (.adt T n true none τs υs [] none false) →
      Write x W (.adt T n false hd τs' υs γs ζ φ) x' →
      ∃ u', Value.StructAtD D true x' τ P u' ∧ ∀ A, u = .bot A → ∃ A', u' = .bot A' := by
  induction h with
  | nil =>
      intro W Y x' hP hr hw
      exact ⟨_, .nil, fun A hA => ⟨A, hA⟩⟩
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt h₀ h₁ ih₀ ih₁ =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.foldNode_m20 (τs := τs) (.tyIte hlt h₀ h₁) rfl
      | cons e W =>
          obtain ⟨u₀, hu₀, hb₀⟩ := ih₀ hP hr hw
          obtain ⟨u₁, hu₁, hb₁⟩ := ih₁ hP hr hw
          obtain ⟨B₀, rfl⟩ := hb₀ A₀ rfl
          obtain ⟨B₁, rfl⟩ := hb₁ A₁ rfl
          exact ⟨_, .tyIte hlt hu₀ hu₁, fun A hA => ⟨B₀, rfl⟩⟩
  | botBelow hlt =>
      intro W Y x' hP hr hw
      exact ⟨_, .botBelow hlt, fun A hA => ⟨A, hA⟩⟩
  | tyMutLoan hlt h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyMutLoan hlt hu', hb⟩
  | tyShrLoan hlt h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyShrLoan hlt hu', hb⟩
  | tyMutLoanE h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyMutLoanE hu', hb⟩
  | tyShrLoanE h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyShrLoanE hu', hb⟩
  | tyResLoan hlt hres h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      cases W with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw] at hu' ⊢
          exact ⟨u', .tyResLoan hlt (by simp [Value.HoldsLiveRes]) hu', hb⟩
      | cons e W =>
          exact ⟨u', .tyResLoan hlt
            ((Write.headKept_tuD (lt := true) hw fun h n hn => by
              simp [Value.HoldsLiveRes] at h) hlt hres) hu', hb⟩
  | @resLoanCur ℓ₁ α₀ α₁ τp w vis₁ β₀ β₁ τf τs₁ α' τ_p τ_c β' τ_f u P hlt h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .resLoanCur hlt hu', hb⟩
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .ite hu', hb⟩
  | @vIte s b w τ_i_0 τ' τ u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .vIte hu', hb⟩
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp [Value.childAt] at hl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          rw [hl] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) hu', hb⟩
  | @box w τ u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .box hu', hb⟩
  | @mutBorrow ℓ₁ α₀ α₁ τp0 τp w β τ_p τ_c u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .mutBorrow hu', hb⟩
  | @resBorrow ℓ₁ α₀ α₁ τp0 τp w α' τ_c β τ_f u P hlt h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .resBorrow hlt hu', hb⟩
  | @tuple ws τs₁ i w τ u P hwi hτ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwi] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ hu',
            hb⟩
  | @cons T₀ n₀ cn hd₀ τs₀ vs ηs ζ₀ φ₀ τs₁ υs₁ k w υ u P hwk hυ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.foldNode_m20 (τs := τs) (.cons hwk hυ h') rfl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hu',
            hb⟩
  | @variants T₀ n₀ cn hd₀ τs₀ vs ηs ζ₀ φ₀ τs₁ Vv υs₁ k w υ u P hltV hnV hwk hυ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.foldNode_m20 (τs := τs) (.variants hltV hnV hwk hυ h') rfl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hu',
            hb⟩
  | @vField T₀ n₀ τsF vs VF τF k w υ u P hltV hwk hυ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hu',
            hb⟩
  | @adt T₀ n₀ cn hd₀ τs₀ vs ηs ζ₀ φ₀ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.foldNode_m20 (τs := τs) (.adt hT hwk hτ h') rfl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ hu',
            hb⟩

end FoldWalk


/-! ### Promise landing helpers -/

/-- Folded spines ignore an ADT's header (round m20). -/
theorem Value.foldedSpineAlong_adtSwap_m20 {T : String} {n : Nat} {υs : List Value}
    {cons cons' : Bool} {hd hd' : Option AdtHeader} {τs τs' : List BC.Ty}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool} {P : PathElems} :
    (Value.adt T n cons hd τs υs ηs ζ φ).FoldedSpineAlong P ↔
      (Value.adt T n cons' hd' τs' υs ηs' ζ' φ').FoldedSpineAlong P := by
  cases P with
  | nil => simp [Value.FoldedSpineAlong]
  | cons e P =>
      cases e with
      | field i => simp [Value.FoldedSpineAlong]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong]

/-- The content of a mutable borrow is read below it (round m20). -/
theorem Read.mb_content_m20 {r w : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} (hrS : Read r S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Read r (S ++ [.deref]) w :=
  hrS.append (show Read (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w from
    Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)

/-- **Off the spine or in activated content below an exposed borrow is so in its content**
    (round m20). -/
theorem Value.PromiseLanded.of_lite_m20 {E : Env} {r w : Value} {S X : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hrS : Read r S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : r.ExposedMB D S)
    (h : ¬ r.FoldedSpineAlong (S ++ .deref :: X) ∨ r.InArlArbContent (S ++ .deref :: X)) :
    Value.PromiseLanded D E r S w τ_p X a := by
  rcases h with hns | ⟨Q₀, R, u, hP, hru, hu⟩
  · refine .inr (.inl fun hs => hns ?_)
    exact (Value.FoldedSpineAlong.append_iff_tuD hrS).mpr
      ⟨hexp.1, by simpa [Value.FoldedSpineAlong] using hs⟩
  · rcases List.append_eq_append_iff.mp hP with ⟨a', rfl, hrest⟩ | ⟨c', hS, hrest⟩
    · cases a' with
      | nil => simp at hrest
      | cons e a'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          refine .inr (.inr (.inr (.inl ⟨a'', R, u, rfl, ?_, hu⟩)))
          exact Read.down_m18 (Read.mb_content_m20 hrS) (by simpa using hru)
    · cases c' with
      | nil => simp at hrest
      | cons e c'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, -⟩ := hrest
          exact absurd ⟨Q₀, c'', u, hS, hru, hu⟩ hexp.2.2

/-- The parts of a typing anchor (round m20). -/
theorem Value.TypeAnchor.decomp_m20 {root v : Value} {Q' : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q' v τ) :
    ∃ Q₀ e K node, Q' = Q₀ ++ e :: K ∧ root.FoldedSpineAlong Q₀ ∧ Read root Q₀ node ∧
      e ≠ .deref ∧
      ((∃ T n hd τs υs ηs ζ φ, node = .adt T n false hd τs υs ηs ζ φ) ∨
        (e = .loan ∧ ((∃ α τ_p β τ_f c, node = .activatedResBorrow α τ_p β τ_f c) ∨
          ∃ α τ_p τ_c β τ_f c, node = .activatedResLoan α τ_p τ_c β τ_f c))) ∧
      ∀ {root' : Value} {Q₀' : PathElems}, root'.FoldedSpineAlong Q₀' → Read root' Q₀' node →
        Read root' (Q₀' ++ e :: K) v → root'.TypeAnchor D (Q₀' ++ e :: K) v τ := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hk⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hc, hlr, hτ⟩
  · exact ⟨Q₀, .field k, [], _, rfl, hsp, hr₀, by simp,
      .inl ⟨_, _, _, _, _, _, _, _, rfl⟩, fun hs hr hrv =>
        ⟨_, hs, hrv, .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr, hT, hk⟩⟩⟩
  · exact ⟨Q₀, .loan, [], _, rfl, hsp, hr₀, by simp,
      .inr ⟨rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩, fun hs hr hrv =>
        ⟨_, hs, hrv, .inr (.inl ⟨α, τ_p, β, τ_f, c, rfl, hr, hτ⟩)⟩⟩
  · exact ⟨Q₀, .loan, [.loan], _, rfl, hsp, hr₀, by simp,
      .inr ⟨rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩, fun hs hr hrv =>
        ⟨_, hs, hrv, .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr, hc, hlr, hτ⟩)⟩⟩

/-- **Deep below ⊥ below a borrow**: by an anchor inside its content, or the borrow is in
    activated content, or strictly inside a folded value (round m20). -/
theorem Value.BelowBotD.split_mb_m20 {r w : Value} {S X : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (h : r.BelowBotD D (S ++ .deref :: X)) (hrS : Read r S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    w.BelowBotD D X ∨ r.InArlArbContent S ∨
      ∃ (Q₁ : PathElems) (e : PathElem) (R : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool),
        S = Q₁ ++ e :: R ∧ Read r Q₁ (.adt T n false hd τs υs ηs ζ φ) := by
  obtain ⟨Q', v, τ, S₁, S₂, A, hP, hanc, hst⟩ := h
  obtain ⟨Q₀, e, K, node, rfl, hsp, hr₀, hne, hkind, hmk⟩ := hanc.decomp_m20
  have hrw := Read.mb_content_m20 hrS
  have hQ₀L : Q₀ <+: S ++ .deref :: X := ⟨e :: K ++ S₁ ++ S₂, by rw [hP]; simp⟩
  have hSL : S ++ [.deref] <+: S ++ .deref :: X := ⟨X, by simp⟩
  by_cases hin : S ++ [.deref] <+: Q₀
  · obtain ⟨Q₀', rfl⟩ := hin
    have hs' : w.FoldedSpineAlong Q₀' := by
      have h₁ := ((Value.FoldedSpineAlong.append_iff_tuD hrS).mp (by simpa using hsp)).2
      simpa [Value.FoldedSpineAlong] using h₁
    have hrn : Read w Q₀' node := Read.down_m18 hrw hr₀
    have hrv : Read w (Q₀' ++ e :: K) v := by
      obtain ⟨_, -, hrQ, -⟩ := hanc
      exact Read.down_m18 hrw (by simpa [List.append_assoc] using hrQ)
    refine .inl ⟨Q₀' ++ e :: K, v, τ, S₁, S₂, A, ?_, hmk hs' hrn hrv, hst⟩
    simp only [List.append_assoc, List.cons_append] at hP
    simpa [List.append_assoc] using hP
  · have hQ₀S : Q₀ <+: S := by
      rcases List.prefix_or_prefix_of_prefix hQ₀L hSL with h₁ | h₁
      · refine List.prefix_of_prefix_length_le h₁ (List.prefix_append S [.deref]) ?_
        have hl := h₁.length_le
        have hne' : Q₀ ≠ S ++ [.deref] := fun he => hin (he ▸ List.prefix_refl _)
        have : Q₀.length ≠ (S ++ [PathElem.deref]).length := fun hl' =>
          hne' (List.IsPrefix.eq_of_length h₁ hl')
        simp only [List.length_append, List.length_singleton] at hl this ⊢
        omega
      · exact absurd h₁ hin
    obtain ⟨R', rfl⟩ := hQ₀S
    cases R' with
    | nil =>
        exfalso
        have h₂ : Q₀ ++ [e] <+: Q₀ ++ [] ++ .deref :: X :=
          ⟨K ++ S₁ ++ S₂, by rw [hP]; simp⟩
        simp only [List.append_nil] at h₂
        have h₃ := (List.prefix_append_right_inj Q₀).mp h₂
        exact hne (List.cons_prefix_cons.mp h₃).1
    | cons e' R =>
        rcases hkind with ⟨T, n, hd, τs, υs, ηs, ζ, φ, rfl⟩ | ⟨rfl, hk⟩
        · exact .inr (.inr ⟨Q₀, e', R, T, n, hd, τs, υs, ηs, ζ, φ, rfl, hr₀⟩)
        · have h₂ : Q₀ ++ [PathElem.loan] <+: Q₀ ++ (e' :: R ++ .deref :: X) :=
            ⟨K ++ S₁ ++ S₂, by simpa [List.append_assoc] using hP.symm⟩
          have h₃ := (List.prefix_append_right_inj Q₀).mp h₂
          obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp h₃
          refine .inr (.inl ⟨Q₀, R, node, rfl, hr₀, ?_⟩)
          rcases hk with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
          · exact .inl ⟨_, _, _, _, _, rfl⟩
          · exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- A promise landing whose hiding-chain disjunct transports (round m20). -/
theorem Value.PromiseLanded.root_m20 {E : Env} {root root' w : Value} {S X : PathElems}
    {τ_p : BC.Ty} {a : Lifetime} (h : Value.PromiseLanded D E root S w τ_p X a)
    (hroot : root.InsideFoldedHidingChainAlong E (S ++ .deref :: X) a →
      root'.InsideFoldedHidingChainAlong E (S ++ .deref :: X) a) :
    Value.PromiseLanded D E root' S w τ_p X a := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (hroot h))))


/-! ### Witnesses strictly inside a constructed value, across its fold -/

section AdtSwap

variable {T : String} {n : Nat} {υs : List Value} {hd₁ hd₂ : Option AdtHeader}
  {τs₁ τs₂ : List BC.Ty} {ηs₁ ηs₂ : List Lifetime} {ζ₁ ζ₂ : Option Lifetime} {φ₁ φ₂ : Bool}
  {cons₂ : Bool}

/-- A read of a nonempty path of an ADT is one of any ADT with its children (round m20). -/
theorem Read.adtSwap_m20 {P : PathElems} {y : Value} (hP : P ≠ [])
    (h : Read (Value.adt T n true hd₁ τs₁ υs ηs₁ ζ₁ φ₁) P y) :
    Read (Value.adt T n cons₂ hd₂ τs₂ υs ηs₂ ζ₂ φ₂) P y := by
  cases P with
  | nil => exact absurd rfl hP
  | cons e Y => exact Read.foldSwap_m20 h

/-- A typing anchor of a constructed value is one of any ADT with its children (round m20). -/
theorem Value.TypeAnchor.adtSwap_m20 {Q' : PathElems} {x : Value} {τ : BC.Ty}
    (h : (Value.adt T n true hd₁ τs₁ υs ηs₁ ζ₁ φ₁).TypeAnchor D Q' x τ) :
    (Value.adt T n cons₂ hd₂ τs₂ υs ηs₂ ζ₂ φ₂).TypeAnchor D Q' x τ := by
  obtain ⟨Q₀, e, K, node, rfl, hsp, hr₀, -, hkind, hmk⟩ := h.decomp_m20
  have hrx : Read (Value.adt T n true hd₁ τs₁ υs ηs₁ ζ₁ φ₁) (Q₀ ++ e :: K) x := by
    obtain ⟨_, -, hrQ, -⟩ := h
    exact hrQ
  cases Q₀ with
  | nil =>
      cases Read.det hr₀ (.base rfl rfl)
      rcases hkind with ⟨_, _, _, _, _, _, _, _, he⟩ | ⟨-, ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩⟩
      · cases he
      · cases he
      · cases he
  | cons e₁ Q₀ =>
      exact hmk (Value.foldedSpineAlong_adtSwap_m20.mp hsp) (Read.adtSwap_m20 (by simp) hr₀)
        (Read.adtSwap_m20 (by simp) hrx)

/-- Deep below ⊥ in a constructed value is so in any ADT with its children (round m20). -/
theorem Value.BelowBotD.adtSwap_m20 {Y : PathElems}
    (h : (Value.adt T n true hd₁ τs₁ υs ηs₁ ζ₁ φ₁).BelowBotD D Y) :
    (Value.adt T n cons₂ hd₂ τs₂ υs ηs₂ ζ₂ φ₂).BelowBotD D Y := by
  obtain ⟨Q', x, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  exact ⟨Q', x, τ, S₁, S₂, A, rfl, hanc.adtSwap_m20, hst⟩

/-- Activated content in a constructed value is so in any ADT with its children (round m20). -/
theorem Value.InArlArbContent.adtSwap_m20 {Y : PathElems}
    (h : (Value.adt T n true hd₁ τs₁ υs ηs₁ ζ₁ φ₁).InArlArbContent Y) :
    (Value.adt T n cons₂ hd₂ τs₂ υs ηs₂ ζ₂ φ₂).InArlArbContent Y := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  cases Q₀ with
  | nil =>
      cases Read.det hru (.base rfl rfl)
      rcases hu with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩
      · cases he
      · cases he
  | cons e Q₀ => exact ⟨e :: Q₀, R, u, rfl, Read.adtSwap_m20 (by simp) hru, hu⟩

/-- A hiding fold in a constructed value is one in any ADT with its children (round m20). -/
theorem Value.InsideFoldedHidingChainAlong.adtSwap_m20 {E : Env} {Y : PathElems} {a : Lifetime}
    (h : (Value.adt T n true hd₁ τs₁ υs ηs₁ ζ₁ φ₁).InsideFoldedHidingChainAlong E Y a) :
    (Value.adt T n cons₂ hd₂ τs₂ υs ηs₂ ζ₂ φ₂).InsideFoldedHidingChainAlong E Y a := by
  obtain ⟨Q₀, e, S, T', n', αs, τs, υs', ηs, ζ, φ, rfl, hr, hη⟩ := h
  cases Q₀ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e₁ Q₀ =>
      exact ⟨e₁ :: Q₀, e, S, T', n', αs, τs, υs', ηs, ζ, φ, rfl, Read.adtSwap_m20 (by simp) hr, hη⟩

end AdtSwap

/-- **A landed content subject of an exposed borrow is promise-landed, unless it lies below a
    `⊥` typed above the borrow** (round m56, worker D): off the spine, in activated content, inside
    a hiding fold, or below a `⊥` reached from inside the content, the landing is one of the
    promise landing's own disjuncts; the remaining case is `habove`. -/
theorem Value.PromiseLanded.of_landed_m56D {E : Env} {r w : Value} {S X : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hrS : Read r S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : r.ExposedMB D S)
    (hL : r.LandedAt D E (S ++ .deref :: X) a)
    (habove : r.BelowBotD D (S ++ .deref :: X) → ¬ w.BelowBotD D X →
      Value.PromiseLanded D E r S w τ_p X a) :
    Value.PromiseLanded D E r S w τ_p X a := by
  rcases hL with hns | hbb | harl | hifhc
  · exact Value.PromiseLanded.of_lite_m20 hrS hexp (.inl hns)
  · by_cases hwb : w.BelowBotD D X
    · exact .inr (.inr (.inl hwb))
    · exact habove hbb hwb
  · exact Value.PromiseLanded.of_lite_m20 hrS hexp (.inr harl)
  · exact .inr (.inr (.inr (.inr hifhc)))

/-- **The residue's promise clause at a landed subject** (round m56, worker D): the source's
    landing of a content subject of an exposed borrow, strictly inside the folded value at `Q₁`,
    newly made a subject by `γ⃗`, gives its promise landing, by `Env.FoldedPromiseAbove_m59D` in
    the one case `Value.PromiseLanded.of_landed_m56D` leaves. -/
theorem Env.FoldedPromiseAbove_m59D.promiseLanded {Γ₀ : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} (hres : Env.FoldedPromiseAbove_m59D D Γ₀ γs Ω) (hll : Env.LoansLanded D Γ₀ Ω)
    {j : Nat} {x : String} {root w : Value} {Q₁ : PathElems} {e₁ : PathElem} {R : PathElems}
    {T₁ : String} {n₁ : Nat} {hd₁ : Option AdtHeader} {τs₁ : List BC.Ty} {υs₁ : List Value}
    {ηs₁ : List Lifetime} {ζ₁ : Option Lifetime} {φ₁ : Bool} {S X : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hget : Ω.bindings[j]? = some (.named x, root))
    (hrQ₁ : Read root Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁)) (hP : S = Q₁ ++ e₁ :: R)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S)
    (hnb : α₀ ∈ γs ∨ ∃ b, α = some b ∧ b ∈ γs) (hlX : w.LandSubjectAt X a)
    (ha : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ₀.frozen)) :
    Value.PromiseLanded D Ω root S w τ_p X a := by
  have hlr : root.LandSubjectAt (S ++ .deref :: X) a := by
    obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
    exact Value.LandSubjectAt.of_read_tuD (by simpa using (Read.mb_content_m20 hrS).append hy) hyn
  refine Value.PromiseLanded.of_landed_m56D hrS hexp (hll j x root _ a hget hlr ha)
    fun hbb hwb => ?_
  subst hP
  exact hres j x root Q₁ e₁ R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ ℓ α₀ α τ_p_0 τ_p w X a hget hrQ₁ hrS
    hexp (.inl hnb) hlX (.inl ha) hbb hwb

/-- **The promise landing of a content subject of `γ⃗` strictly inside an older fold** (round m59,
    worker D): after P-WRAP-C the loan clause puts the subject deep below `⊥`
    (`Env.FoldedLoansBot_m59D`); below a `⊥` reached from inside the content it is promise-landed
    as it is, from an anchor above the borrow by the promise clause
    (`Env.FoldedPromiseAbove_m59D`, whose round-m59 borrow condition `a ∈ γ⃗` covers it). -/
theorem Env.FoldedSubjectsAvoid_m59D.promiseLandedNew_m59D {Γ₀ : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} {i₀ : Nat} {Q₀ : PathElems} (hres : Env.FoldedSubjectsAvoid_m59D D Γ₀ γs Ω i₀ Q₀)
    {j : Nat} {x : String} {root w : Value} {Q₁ : PathElems} {e₁ : PathElem} {R : PathElems}
    {T₁ : String} {n₁ : Nat} {hd₁ : Option AdtHeader} {τs₁ : List BC.Ty} {υs₁ : List Value}
    {ηs₁ : List Lifetime} {ζ₁ : Option Lifetime} {φ₁ : Bool} {S X : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {a : Lifetime}
    (hj : j < Ω.curFrame.bindings.length) (hget : Ω.bindings[j]? = some (.named x, root))
    (hrQ₁ : Read root Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁))
    (hoff : j ≠ i₀ ∨ ¬ Q₀ <+: Q₁) (hP : S ++ .deref :: X = Q₁ ++ e₁ :: R)
    (hrS : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hexp : root.ExposedMB D S)
    (hlX : w.LandSubjectAt X a) (hl : root.LandSubjectAt (Q₁ ++ e₁ :: R) a)
    (hF : root.FoldedSpineAlong (Q₁ ++ e₁ :: R)) (hA : ¬ root.InArlArbContent (Q₁ ++ e₁ :: R))
    (hγ : a ∈ γs) :
    Value.PromiseLanded D Ω root S w τ_p X a := by
  have hbb : root.BelowBotD D (S ++ .deref :: X) := by
    rw [hP]
    exact hres.1 j x root Q₁ e₁ R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hj hget hrQ₁ hoff a hl hF hA hγ
  by_cases hwb : w.BelowBotD D X
  · exact .inr (.inr (.inl hwb))
  rcases hbb.split_mb_m20 hrS with hbw | harlS | ⟨Q₂, e₂, R₂, T₂, n₂, hd₂, τs₂, υs₂, ηs₂, ζ₂,
      φ₂, hS, hrQ₂⟩
  · exact absurd hbw hwb
  · exact absurd harlS hexp.2.2
  · subst hS
    exact hres.2 j x root Q₂ e₂ R₂ T₂ n₂ hd₂ τs₂ υs₂ ηs₂ ζ₂ φ₂ ℓ α₀ α τ_p_0 τ_p w X a hget hrQ₂
      hrS hexp (.inr hγ) hlX (.inr hγ) hbb hwb

/-! ### `promise_landed` across Reorg-Fold -/

/-- **`promise_landed` across Reorg-Fold** (round m20), modulo the typing residue
    `Env.FoldedSubjectsAvoid_m59D`. A borrow inside the new fold keeps its landings (they are
    witnesses of the constructed value's children); a borrow newly made a subject by `γ⃗` has its
    old subjects' landings (`loans_landed`) as promise landings, an anchor above it being excluded
    (activated content) or covered by the residue's promise clause (round m56); a subject of `γ⃗` inside the new fold is landed by the
    fold's hiding, elsewhere it is off the spine, in activated content, or excluded. -/
theorem Env.PromiseLandedInv.fold_m20 {Γ₀ Γ' : BC.LftCtx} {Ω : Env} {i : Nat} {x₀ : String}
    {root root' : Value} {Q : PathElems} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {υs : List Value} {hd : Option AdtHeader} {γs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (hll : Env.LoansLanded D Γ₀ Ω) (h : Env.PromiseLandedInv D Γ₀ Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hm : MutRead root Q (.adt T n true none τs υs [] none false)) (hu : root.UnfoldedPath Q)
    (hw : Write root Q (.adt T n false hd τs' υs γs ζ φ) root')
    (hH : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i root') a)
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ₀.frozen) (hlive : ∀ a, a ∈ Γ'.live → a ∈ Γ₀.live)
    (hinit : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → ∀ a ∈ w.initLfts, a ∉ γs)
    (hvg : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → w.VariantsGuarded_m637)
    (hviews : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → ∀ a ∈ w.toBC.lifetimes, a ∉ γs)
    (hγfr : ∀ a ∈ γs, a ∉ Γ₀.frozen) (hres : Env.FoldedSubjectsAvoid_m59D D Γ₀ γs Ω i Q) :
    Env.PromiseLandedInv D Γ' (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hr := hm.toRead
  have hrev := Write.reverse_tuD hw hr
  intro j x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  -- the borrow is an old subject, or newly made one by `γ⃗`
  have hsubc : Env.PromiseSubject Γ₀ Ω j α₀ α ∨ (α₀ ∈ γs ∨ ∃ b, α = some b ∧ b ∈ γs) := by
    rcases hsub with (h₁ | ⟨b, hb', hbh⟩) | ⟨hj, h₂⟩
    · rcases (hH α₀).mp h₁ with h' | h'
      · exact .inl (.inl (.inl h'))
      · exact .inr (.inl h')
    · rcases (hH b).mp hbh with h' | h'
      · exact .inl (.inl (.inr ⟨b, hb', h'⟩))
      · exact .inr (.inr ⟨b, hb', h'⟩)
    · refine .inl (.inr ⟨hcur ▸ hj, ?_⟩)
      rcases h₂ with ⟨hl, hf⟩ | ⟨b, hb', hl, hf⟩
      · exact .inl ⟨hlive _ hl, hfr _ hf⟩
      · exact .inr ⟨b, hb', hlive _ hl, hfr _ hf⟩
  have hacase : (a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ₀.frozen)) ∨
      (a ∈ γs ∧ j < Ω.curFrame.bindings.length) := by
    rcases ha with hc | ⟨hj, hf⟩
    · rcases (hH a).mp hc with h' | h'
      · exact .inl (.inl h')
      · by_cases hjo : Ω.curFrame.bindings.length ≤ j
        · exact .inl (.inr ⟨hjo, hγfr a h'⟩)
        · exact .inr ⟨h', Nat.lt_of_not_le hjo⟩
    · exact .inl (.inr ⟨hcur ▸ hj, hfr a hf⟩)
  have hlr : r.LandSubjectAt (S ++ .deref :: X) a := by
    obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
    exact Value.LandSubjectAt.of_read_tuD (by simpa using (Read.mb_content_m20 hrS).append hy) hyn
  -- a content subject of `γ⃗`, excluded inside older folds by `hfold`
  have hnewc : a ∈ γs → (∀ (Q₁ : PathElems) (e : PathElem) (R : PathElems) (T₁ : String)
      (n₁ : Nat) (hd₁ : Option AdtHeader) (τs₁ : List BC.Ty) (υs₁ : List Value)
      (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime) (φ₁ : Bool),
      S ++ .deref :: X = Q₁ ++ e :: R → Read r Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) →
        r.FoldedSpineAlong (S ++ .deref :: X) → ¬ r.InArlArbContent (S ++ .deref :: X) →
          Value.PromiseLanded D (Ω.update i root') r S w τ_p X a) →
      Value.PromiseLanded D (Ω.update i root') r S w τ_p X a := by
    intro hγ hfold
    by_cases hF : r.FoldedSpineAlong (S ++ .deref :: X)
    swap
    · exact Value.PromiseLanded.of_lite_m20 hrS hexp (.inl hF)
    by_cases hA : r.InArlArbContent (S ++ .deref :: X)
    · exact Value.PromiseLanded.of_lite_m20 hrS hexp (.inr hA)
    rcases (hlr.trichotomy_m20 (hvg _ _ _ hb)) with hl | hI | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hP,
        hrQ₁⟩
    · exact Value.PromiseLanded.of_lite_m20 hrS hexp hl
    · exact absurd hγ (hinit j x r hb a hI)
    · exact hfold Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ hF hA
  -- a newly subject borrow, excluded inside older folds by `hfold`
  have hnewb : ∀ {G : Prop}, (α₀ ∈ γs ∨ ∃ b, α = some b ∧ b ∈ γs) → (∀ (Q₁ : PathElems)
      (e : PathElem) (R : PathElems) (T₁ : String) (n₁ : Nat) (hd₁ : Option AdtHeader)
      (τs₁ : List BC.Ty) (υs₁ : List Value) (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime) (φ₁ : Bool),
      S = Q₁ ++ e :: R → Read r Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) → G) → G := by
    intro G hnb hfold
    rcases Value.ExposedMB.trichotomy_m20 hrS hexp (hvg _ _ _ hb) with ⟨hI, hV⟩ | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁,
        υs₁, ηs₁, ζ₁, φ₁, hP, hrQ₁⟩
    · rcases hnb with hα | ⟨b, rfl, hbγ⟩
      · exact (hinit j x r hb α₀ hI hα).elim
      · exact (hviews j x r hb b (hV b rfl) hbγ).elim
    · exact hfold Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁
  by_cases hji : j = i
  · subst hji
    have hb' := hb
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨hx, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    obtain rfl : x = x₀ := by cases hx; rfl
    -- the lift of the witnesses below the folded place
    have hlift : ∀ {Y : PathElems} {E : Env} {b : Lifetime},
        root.InsideFoldedHidingChainAlong E (Q ++ Y) b →
        root'.InsideFoldedHidingChainAlong E (Q ++ Y) b := fun hi =>
      ((hi.down_m18 hm hu).adtSwap_m20 (cons₂ := false) (hd₂ := hd) (τs₂ := τs') (ηs₂ := γs)
        (ζ₂ := ζ) (φ₂ := φ)).under_m18 hw.readback
    by_cases hQS : Q <+: S
    · -- the borrow lies inside the new fold
      obtain ⟨Z, rfl⟩ := hQS
      have hrZ := Read.down_m18 hw.readback hrS
      cases Z with
      | nil => cases Read.det hrZ (.base rfl rfl)
      | cons e Z =>
      have hrS₀ : Read root (Q ++ e :: Z) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
        hr.append (Read.foldSwap_m20 hrZ)
      have hFQ : root'.FoldedSpineAlong Q := Value.FoldedSpineAlong.of_append_m18 hexp.1
      have hexp₀ : root.ExposedMB D (Q ++ e :: Z) := by
        refine ⟨?_, fun hbb => hexp.2.1 ?_, fun harl => hexp.2.2 ?_⟩
        · have h₁ := (Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hexp.1
          exact (Value.FoldedSpineAlong.append_iff_tuD hr).mpr
            ⟨(Value.FoldedSpineAlong.writeAt_iff_m18 hr hw).mp h₁.1,
              Value.foldedSpineAlong_adtSwap_m20.mp h₁.2⟩
        · exact ((hbb.down_m18 hm hu).adtSwap_m20 (cons₂ := false) (hd₂ := hd) (τs₂ := τs')
            (ηs₂ := γs) (ζ₂ := ζ) (φ₂ := φ)).under_m18 hw.readback hFQ
        · exact ((harl.down_m18 hm hu).adtSwap_m20 (cons₂ := false) (hd₂ := hd) (τs₂ := τs')
            (ηs₂ := γs) (ζ₂ := ζ) (φ₂ := φ)).under_m18 hw.readback
      have hroot : root.InsideFoldedHidingChainAlong Ω ((Q ++ e :: Z) ++ .deref :: X) a →
          root'.InsideFoldedHidingChainAlong Ω ((Q ++ e :: Z) ++ .deref :: X) a := fun hi => by
        simpa [List.append_assoc] using hlift (Y := e :: Z ++ .deref :: X)
          (by simpa [List.append_assoc] using hi)
      have hifhcNew : a ∈ γs →
          root'.InsideFoldedHidingChainAlong (Ω.update j root') ((Q ++ e :: Z) ++ .deref :: X) a :=
        fun hγ => ⟨Q, e, Z ++ .deref :: X, T, n, hd, τs', υs, γs, ζ, φ, by simp, hw.readback,
          .inl hγ⟩
      rcases hacase with ha₀ | hγ
      · have hlX₀ : root.LandSubjectAt ((Q ++ e :: Z) ++ .deref :: X) a := by
          obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
          exact Value.LandSubjectAt.of_read_tuD
            (by simpa using (Read.mb_content_m20 hrS₀).append hy) hyn
        have hp : Value.PromiseLanded D Ω root (Q ++ e :: Z) w τ_p X a := by
          rcases hsubc with hsub₀ | hnb
          · exact h j x root (Q ++ e :: Z) ℓ α₀ α τ_p_0 τ_p w X a hget hrS₀ hsub₀ hexp₀ hlX ha₀
          · refine Value.PromiseLanded.of_landed_m56D hrS₀ hexp₀ (hll j x root _ a hget hlX₀ ha₀)
              fun hbb hwb => ?_
            rcases hbb.split_mb_m20 hrS₀ with hbw | harlS | ⟨Q₁, e₁, R, T₁, n₁, hd₁, τs₁, υs₁,
                ηs₁, ζ₁, φ₁, hP, hrQ₁⟩
            · exact absurd hbw hwb
            · exact absurd harlS hexp₀.2.2
            · exact hres.2.promiseLanded hll hget hrQ₁ hP hrS₀ hexp₀ hnb hlX ha₀
        exact (hp.root_m20 hroot).of_chain (hC a)
      · exact .inr (.inr (.inr (.inr (hifhcNew hγ.1))))
    · -- the borrow lies off the folded place, or above it
      have hfoldR : ∀ {P₁ : PathElems} (Q₁ : PathElems) (e : PathElem) (R : PathElems)
          (T₁ : String) (n₁ : Nat) (hd₁ : Option AdtHeader) (τs₁ : List BC.Ty) (υs₁ : List Value)
          (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime) (φ₁ : Bool), ¬ Q <+: P₁ →
          P₁ = Q₁ ++ e :: R → Read root' Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) →
          ∃ υs', Read root Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs' ηs₁ ζ₁ φ₁) := by
        intro P₁ Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hQP hP hrQ₁
        exact Write.folded_back_m20 hrev
          (fun h' => hQP (h'.trans ⟨e :: R, hP.symm⟩)) hrQ₁
      have hexp₀ : root.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 hrev fun e Y he => hQS ⟨e :: Y, he.symm⟩,
          fun hbb => hexp.2.1 (hbb.write_tuD hw hQS (by simp [Value.HoldsLiveRes])),
          fun harl => hexp.2.2 (harl.write_tuD hw hQS)⟩
      /- round m59: a content subject of `γ⃗` strictly inside an older fold is promise-landed
         in the source (`Env.FoldedSubjectsAvoid_m59D.promiseLandedNew_m59D`), which `hconv`
         carries to the target -/
      have hnewc' : a ∈ γs → j < Ω.curFrame.bindings.length → ¬ Q <+: S ++ .deref :: X →
          ∀ {w₀ : Value}, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) →
          w₀.LandSubjectAt X a →
          (Value.PromiseLanded D Ω root S w₀ τ_p X a →
            Value.PromiseLanded D (Ω.update j root') root' S w τ_p X a) →
          Value.PromiseLanded D (Ω.update j root') root' S w τ_p X a := by
        intro hγ hjc hQX w₀ hrS₀ hl₀w hconv
        refine hnewc hγ fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ hF hA => ?_
        obtain ⟨υs', hrQ₀⟩ := hfoldR Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hQX hP hrQ₁
        have hl₀ : root.LandSubjectAt (Q₁ ++ e :: R) a :=
          hP ▸ Value.LandSubjectAt.write_tuD hlr hrev hQX
        exact hconv (hres.promiseLandedNew_m59D hjc hget hrQ₀
          (.inr fun h' => hQX (h'.trans ⟨e :: R, hP.symm⟩)) hP hrS₀ hexp₀ hl₀w hl₀
          (hP ▸ Value.FoldedSpineAlong.write_tuD hF hrev fun e' Y he => hQX ⟨e' :: Y, he.symm⟩)
          (hP ▸ fun h' => hA (h'.write_tuD hw hQX)) hγ)
      have hnewP : ∀ {w₀ : Value} {X' : PathElems} {a' : Lifetime},
          Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) →
          (α₀ ∈ γs ∨ ∃ b, α = some b ∧ b ∈ γs) → w₀.LandSubjectAt X' a' →
          (a' ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a' ∉ Γ₀.frozen)) →
          Value.PromiseLanded D Ω root S w₀ τ_p X' a' := by
        intro w₀ X' a' hrS₀ hnb hl ha'
        refine hnewb hnb fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ => ?_
        obtain ⟨υs', hrQ₀⟩ := hfoldR Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hQS hP hrQ₁
        exact hres.2.promiseLanded hll hget hrQ₀ hP hrS₀ hexp₀ hnb hl ha'
      by_cases hSQ : S ++ [.deref] <+: Q
      · -- the new fold sits in the content, at `Z`
        obtain ⟨Z, rfl⟩ := hSQ
        obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split (by simpa using hw :
          Write root (S ++ .deref :: Z) (.adt T n false hd τs' υs γs ζ φ) root')
        obtain rfl := Read.det hw₂.readback hrS
        obtain ⟨w₀, rfl, hwZ, -⟩ := Write.cons_inv_mutBorrow_m18 hw₁
        have hpS : ∀ {X' : PathElems} {a' : Lifetime}, w₀.LandSubjectAt X' a' →
            (a' ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a' ∉ Γ₀.frozen)) →
            Value.PromiseLanded D Ω root S w₀ τ_p X' a' := fun hl ha' => by
          rcases hsubc with hsub₀ | hnb
          · exact h j x root S ℓ α₀ α τ_p_0 τ_p w₀ _ _ hget hr₁ hsub₀ hexp₀ hl ha'
          · exact hnewP hr₁ hnb hl ha'
        have hrZ' : Read w Z (.adt T n false hd τs' υs γs ζ φ) := hwZ.readback
        have hmZ : MutRead w₀ Z (.adt T n true none τs υs [] none false) := by
          obtain ⟨n₃, hm₁, hm₂⟩ := MutRead.split_m18 (P₀ := S) (P₁ := .deref :: Z)
            (by simpa using hm)
          obtain rfl := Read.det hm₁.toRead hr₁
          exact MutRead.derefMutBorrow_m18 hm₂
        have huZ : w₀.UnfoldedPath Z :=
          Value.UnfoldedPath.drop_m18 (A := S ++ [.deref]) (by simpa using hu)
            (Read.mb_content_m20 hr₁)
        by_cases hZX : Z <+: X
        · obtain ⟨X', rfl⟩ := hZX
          cases X' with
          | nil =>
              exfalso
              obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
              rw [List.append_nil] at hy
              cases Read.det hy hrZ'
              exact Value.adt_not_landSubjectAt_nil_m20 hyn
          | cons e Y =>
          rcases hacase with ha₀ | hγ
          · have hlX₀ : w₀.LandSubjectAt (Z ++ e :: Y) a := by
              obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
              exact Value.LandSubjectAt.of_read_tuD
                (hmZ.toRead.append (Read.foldSwap_m20 (Read.down_m18 hrZ' hy))) hyn
            have hp := hpS hlX₀ ha₀
            refine Value.PromiseLanded.of_chain ?_ (hC a)
            rcases hp with ⟨S₁, S₂, B, hX, hst⟩ | hns | hbb | harl | hifhc
            · by_cases hpass : ∃ e₁ Y₁, S₁ = Z ++ e₁ :: Y₁
              · obtain ⟨e₁, Y₁, rfl⟩ := hpass
                obtain ⟨u', hu', hb'⟩ := hst.foldIns_m20 (Y := e₁ :: Y₁) rfl hmZ.toRead hwZ
                obtain ⟨B', rfl⟩ := hb' B rfl
                exact .inl ⟨Z ++ e₁ :: Y₁, S₂, B', hX, hu'⟩
              · refine .inl ⟨S₁, S₂, B, hX, hst.write_tuD hwZ
                  (fun e₁ Y₁ he => hpass ⟨e₁, Y₁, he⟩) (fun hZ n' hn' => ?_)
                  (by intro _ h'; simp [Value.HoldsLiveRes] at h')⟩
                obtain rfl := Read.det hn' hmZ.toRead
                exact fun _ _ => by simp [Value.HoldsLiveRes]
            · refine .inr (.inl fun hs => hns ?_)
              have h₁ := (Value.FoldedSpineAlong.append_iff_tuD hrZ').mp hs
              exact (Value.FoldedSpineAlong.append_iff_tuD hmZ.toRead).mpr
                ⟨(Value.FoldedSpineAlong.writeAt_iff_m18 hmZ.toRead hwZ).mp h₁.1,
                  Value.foldedSpineAlong_adtSwap_m20.mp h₁.2⟩
            · by_cases hFZ : w.FoldedSpineAlong Z
              · exact .inr (.inr (.inl (((hbb.down_m18 hmZ huZ).adtSwap_m20 (cons₂ := false)
                  (hd₂ := hd) (τs₂ := τs') (ηs₂ := γs) (ζ₂ := ζ) (φ₂ := φ)).under_m18 hrZ' hFZ)))
              · exact .inr (.inl fun hs => hFZ (Value.FoldedSpineAlong.of_append_m18 hs))
            · exact .inr (.inr (.inr (.inl (((harl.down_m18 hmZ huZ).adtSwap_m20
                (cons₂ := false) (hd₂ := hd) (τs₂ := τs') (ηs₂ := γs) (ζ₂ := ζ)
                (φ₂ := φ)).under_m18 hrZ'))))
            · refine .inr (.inr (.inr (.inr ?_)))
              simpa [List.append_assoc] using hlift (Y := e :: Y)
                (by simpa [List.append_assoc] using hifhc)
          · exact .inr (.inr (.inr (.inr ⟨S ++ [.deref] ++ Z, e, Y, T, n, hd, τs', υs, γs, ζ, φ,
              by simp, hw.readback, .inl hγ.1⟩)))
        · have hQX : ¬ (S ++ [.deref] ++ Z) <+: S ++ .deref :: X := fun h' => hZX (by
            simpa using h')
          rcases hacase with ha₀ | hγ
          · have hlX₀ : w₀.LandSubjectAt X a :=
              Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hmZ.toRead) hZX
            have hp := hpS hlX₀ ha₀
            exact (hp.writeContentNH_m13 (E' := Ω.update j root') hwZ hmZ.toRead hZX
              (by simp [Value.HoldsLiveRes])
              (fun hi => (hi.write_tuD hw hQX).mono_m19 (hC a)))
          · exact hnewc' hγ.1 hγ.2 hQX hr₁
              (Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hmZ.toRead) hZX)
              fun hp => hp.writeContentNH_m13 (E' := Ω.update j root') hwZ hmZ.toRead hZX
                (by simp [Value.HoldsLiveRes]) (fun hi => (hi.write_tuD hw hQX).mono_m19 (hC a))
      · -- the content is the old one
        obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrS hQS
        have hrS₀ : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
          rcases hn' with rfl | ⟨Z₁, hQ, hZ₁, hwZ⟩
          · exact hrn'
          · exfalso
            cases Z₁ with
            | nil => exact hZ₁ rfl
            | cons e Z₁ =>
                obtain ⟨c, c', hc, -, -⟩ := Write.cons_tuD hwZ
                cases e with
                | deref => exact hSQ ⟨Z₁, by rw [hQ]; simp⟩
                | var | loan | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
        have hQX : ¬ Q <+: S ++ .deref :: X := by
          intro h'
          rcases List.prefix_or_prefix_of_prefix h'
              (⟨X, by simp⟩ : S ++ [.deref] <+: S ++ .deref :: X) with h₁ | h₁
          · by_cases hl : Q.length ≤ S.length
            · exact hQS (List.prefix_of_prefix_length_le h₁ (List.prefix_append S [.deref]) hl)
            · have hl' := h₁.length_le
              simp only [List.length_append, List.length_singleton] at hl'
              exact hSQ (List.IsPrefix.eq_of_length h₁ (by simp; omega) ▸ List.prefix_refl _)
          · exact hSQ h₁
        rcases hacase with ha₀ | hγ
        · have hp : Value.PromiseLanded D Ω root S w τ_p X a := by
            rcases hsubc with hsub₀ | hnb
            · exact h j x root S ℓ α₀ α τ_p_0 τ_p w X a hget hrS₀ hsub₀ hexp₀ hlX ha₀
            · exact hnewP hrS₀ hnb hlX ha₀
          exact (hp.root_m20 fun hi => hi.write_tuD hw hQX).of_chain (hC a)
        · exact hnewc' hγ.1 hγ.2 hQX hrS₀ hlX fun hp =>
            (hp.root_m20 fun hi => hi.write_tuD hw hQX).of_chain (hC a)
  · have hb₀ := hb
    rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb₀
    rcases hacase with ha₀ | hγ
    · have hp : Value.PromiseLanded D Ω r S w τ_p X a := by
        rcases hsubc with hsub₀ | hnb
        · exact h j x r S ℓ α₀ α τ_p_0 τ_p w X a hb₀ hrS hsub₀ hexp hlX ha₀
        · exact hnewb hnb fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ =>
            hres.2.promiseLanded hll hb₀ hrQ₁ hP hrS hexp hnb hlX ha₀
      exact hp.of_chain (hC a)
    · exact hnewc hγ.1 fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ hF hA =>
        (hres.promiseLandedNew_m59D hγ.2 hb₀ hrQ₁ (.inl hji) hP hrS hexp hlX (hP ▸ hlr)
          (hP ▸ hF) (hP ▸ hA) hγ.1).of_chain (hC a)


/-! ### The kits across a cut that hides: Reorg-Forget-MutableBorrow -/

/-- **`loans_landed` across the write of a node no folded spine leaves, hiding new lifetimes
    below it** (round m20; `Env.LoansLanded.updateCut_m16` with hidden growth `H`), modulo the
    typing residue: the subjects strictly below the node are off every spine, the old ones
    elsewhere keep their landings, and a subject of `H` elsewhere is off the spine, in activated
    content, seen by BC (excluded by `hinit`) or strictly inside an older fold
    (`Env.FoldedSubjectsAvoid_m59D`, its loan clause). -/
theorem Env.LoansLanded.cutHide_m20 {Γ₀ Γ' : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root root' x old : Value} {Q : PathElems} {H : List Lifetime}
    (h : Env.LoansLanded D Γ₀ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrd : Read root Q old) (hwr : Write root Q x root')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden ∨ a ∈ H)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i root') a)
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ₀.frozen)
    (hinit : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → ∀ a ∈ w.initLfts, a ∉ H)
    (hvg : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → w.VariantsGuarded_m637)
    (hγfr : ∀ a ∈ H, a ∉ Γ₀.frozen) (hres : Env.FoldedSubjectsAvoid_m59D D Γ₀ H Ω i Q) :
    Env.LoansLanded D Γ' (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hrev := Write.reverse_tuD hwr hrd
  intro j x' r P a hb hlP hc
  have hcase : (a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ₀.frozen)) ∨
      (a ∈ H ∧ j < Ω.curFrame.bindings.length) := by
    rcases hc with hc | ⟨hj, hf⟩
    · rcases (hH a).mp hc with h' | h'
      · exact .inl (.inl h')
      · by_cases hjo : Ω.curFrame.bindings.length ≤ j
        · exact .inl (.inr ⟨hjo, hγfr a h'⟩)
        · exact .inr ⟨h', Nat.lt_of_not_le hjo⟩
    · exact .inl (.inr ⟨hcur ▸ hj, hfr a hf⟩)
  by_cases hji : j = i
  · subst hji
    have hb' := hb
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨hx, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    subst hx
    by_cases hQP : Q <+: P
    · obtain ⟨T, rfl⟩ := hQP
      cases T with
      | nil =>
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlP
          rw [List.append_nil] at hrn
          obtain rfl := Read.det hrn hwr.readback
          exact absurd hn (hxl a)
      | cons e Y =>
          exact .inl fun hs => hxS e Y
            (((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2)
    · rcases hcase with hc₀ | hγ
      · have hl₀ : root.LandSubjectAt P a := Value.LandSubjectAt.write_tuD hlP hrev hQP
        exact ((h j x' root P a hget hl₀ hc₀).writeNH_m13 hwr hrd hQP hxH).of_chain_m18 (hC a)
      · obtain ⟨hγ, hjc⟩ := hγ
        by_cases hF : root'.FoldedSpineAlong P
        swap
        · exact .inl hF
        by_cases hA : root'.InArlArbContent P
        · exact .inr (.inr (.inl hA))
        rcases (hlP.trichotomy_m20 (hvg _ _ _ hb)) with hl | hI | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁, υs₁, ηs₁, ζ₁, φ₁,
            rfl, hrQ₁⟩
        · rcases hl with hns | harl
          · exact .inl hns
          · exact .inr (.inr (.inl harl))
        · exact absurd hγ (hinit j x' root' hb a hI)
        · /- round m59: below a `⊥` (`Env.FoldedLoansBot_m59D`), kept by the write off it -/
          have hQQ₁ : ¬ Q <+: Q₁ := fun h' => hQP (h'.trans (List.prefix_append _ _))
          obtain ⟨υs', hrQ₀⟩ := Write.folded_back_m20 hrev hQQ₁ hrQ₁
          have hl₀ : root.LandSubjectAt (Q₁ ++ e :: R) a :=
            Value.LandSubjectAt.write_tuD hlP hrev hQP
          have hB := hres.1 j x' root Q₁ e R T₁ n₁ hd₁ τs₁ υs' ηs₁ ζ₁ φ₁ hjc hget hrQ₀
            (.inr hQQ₁) a hl₀
            (Value.FoldedSpineAlong.write_tuD hF hrev fun e' Y he => hQP ⟨e' :: Y, he.symm⟩)
            (fun h' => hA (h'.write_tuD hwr hQP)) hγ
          exact ((show root.LandedAt D Ω (Q₁ ++ e :: R) a from .inr (.inl hB)).writeNH_m13 hwr
            hrd hQP hxH).of_chain_m18 (hC a)
  · have hb₀ := hb
    rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb₀
    rcases hcase with hc₀ | hγ
    · exact (h j x' r P a hb₀ hlP hc₀).of_chain_m18 (hC a)
    · obtain ⟨hγ, hjc⟩ := hγ
      by_cases hF : r.FoldedSpineAlong P
      swap
      · exact .inl hF
      by_cases hA : r.InArlArbContent P
      · exact .inr (.inr (.inl hA))
      rcases (hlP.trichotomy_m20 (hvg _ _ _ hb)) with hl | hI | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁, υs₁, ηs₁, ζ₁, φ₁,
          rfl, hrQ₁⟩
      · rcases hl with hns | harl
        · exact .inl hns
        · exact .inr (.inr (.inl harl))
      · exact absurd hγ (hinit j x' r hb a hI)
      · exact .inr (.inl (hres.1 j x' r Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hjc hb₀ hrQ₁
          (.inl hji) a hlP hF hA hγ))

/-- **`promise_landed` across the write of a node no folded spine leaves, hiding new lifetimes
    below it** (round m20; `Env.PromiseLandedInv.updateCut_m16` with hidden growth `H`), modulo
    the typing residue: a borrow newly made a subject by `H` is seen by BC (excluded by `hinit`,
    `hviews`) or strictly inside an older fold (the residue); a subject of `H` in an old borrow's
    content is off the spine, in activated content, seen by BC or inside an older fold. -/
theorem Env.PromiseLandedInv.cutHide_m20 {Γ₀ Γ' : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root root' x old : Value} {Q : PathElems} {H : List Lifetime}
    (hll : Env.LoansLanded D Γ₀ Ω)
    (h : Env.PromiseLandedInv D Γ₀ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrd : Read root Q old) (hwr : Write root Q x root')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden ∨ a ∈ H)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i root') a)
    (hfr : ∀ a, a ∉ Γ'.frozen → a ∉ Γ₀.frozen) (hlive : ∀ a, a ∈ Γ'.live → a ∈ Γ₀.live)
    (hinit : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → ∀ a ∈ w.initLfts, a ∉ H)
    (hvg : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → w.VariantsGuarded_m637)
    (hviews : ∀ (j : Nat) (x : String) (w : Value),
      (Ω.update i root').bindings[j]? = some (.named x, w) → ∀ a ∈ w.toBC.lifetimes, a ∉ H)
    (hγfr : ∀ a ∈ H, a ∉ Γ₀.frozen) (hres : Env.FoldedSubjectsAvoid_m59D D Γ₀ H Ω i Q) :
    Env.PromiseLandedInv D Γ' (Ω.update i root') := by
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hrev := Write.reverse_tuD hwr hrd
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  have hsubc : Env.PromiseSubject Γ₀ Ω j α₀ α ∨ (α₀ ∈ H ∨ ∃ c, α = some c ∧ c ∈ H) := by
    rcases hsub with (h₁ | ⟨c, hc', hch⟩) | ⟨hj, h₂⟩
    · rcases (hH α₀).mp h₁ with h' | h'
      · exact .inl (.inl (.inl h'))
      · exact .inr (.inl h')
    · rcases (hH c).mp hch with h' | h'
      · exact .inl (.inl (.inr ⟨c, hc', h'⟩))
      · exact .inr (.inr ⟨c, hc', h'⟩)
    · refine .inl (.inr ⟨hcur ▸ hj, ?_⟩)
      rcases h₂ with ⟨hl, hf⟩ | ⟨c, hc', hl, hf⟩
      · exact .inl ⟨hlive _ hl, hfr _ hf⟩
      · exact .inr ⟨c, hc', hlive _ hl, hfr _ hf⟩
  have hacase : (a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ₀.frozen)) ∨
      (a ∈ H ∧ j < Ω.curFrame.bindings.length) := by
    rcases ha with hc | ⟨hj, hf⟩
    · rcases (hH a).mp hc with h' | h'
      · exact .inl (.inl h')
      · by_cases hjo : Ω.curFrame.bindings.length ≤ j
        · exact .inl (.inr ⟨hjo, hγfr a h'⟩)
        · exact .inr ⟨h', Nat.lt_of_not_le hjo⟩
    · exact .inl (.inr ⟨hcur ▸ hj, hfr a hf⟩)
  have hlr : r.LandSubjectAt (S ++ .deref :: X) a := by
    obtain ⟨y, hy, hyn⟩ := Value.LandSubjectAt.split_tuD hlX
    exact Value.LandSubjectAt.of_read_tuD (by simpa using (Read.mb_content_m20 hrS).append hy) hyn
  have hnewc : a ∈ H → (∀ (Q₁ : PathElems) (e : PathElem) (R : PathElems) (T₁ : String)
      (n₁ : Nat) (hd₁ : Option AdtHeader) (τs₁ : List BC.Ty) (υs₁ : List Value)
      (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime) (φ₁ : Bool),
      S ++ .deref :: X = Q₁ ++ e :: R → Read r Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) →
        r.FoldedSpineAlong (S ++ .deref :: X) → ¬ r.InArlArbContent (S ++ .deref :: X) →
          Value.PromiseLanded D (Ω.update i root') r S w τ_p X a) →
      Value.PromiseLanded D (Ω.update i root') r S w τ_p X a := by
    intro hγ hfold
    by_cases hF : r.FoldedSpineAlong (S ++ .deref :: X)
    swap
    · exact Value.PromiseLanded.of_lite_m20 hrS hexp (.inl hF)
    by_cases hA : r.InArlArbContent (S ++ .deref :: X)
    · exact Value.PromiseLanded.of_lite_m20 hrS hexp (.inr hA)
    rcases (hlr.trichotomy_m20 (hvg _ _ _ hb)) with hl | hI | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hP,
        hrQ₁⟩
    · exact Value.PromiseLanded.of_lite_m20 hrS hexp hl
    · exact absurd hγ (hinit j x' r hb a hI)
    · exact hfold Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ hF hA
  have hnewb : ∀ {G : Prop}, (α₀ ∈ H ∨ ∃ c, α = some c ∧ c ∈ H) → (∀ (Q₁ : PathElems)
      (e : PathElem) (R : PathElems) (T₁ : String) (n₁ : Nat) (hd₁ : Option AdtHeader)
      (τs₁ : List BC.Ty) (υs₁ : List Value) (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime) (φ₁ : Bool),
      S = Q₁ ++ e :: R → Read r Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) → G) → G := by
    intro G hnb hfold
    rcases Value.ExposedMB.trichotomy_m20 hrS hexp (hvg _ _ _ hb) with ⟨hI, hV⟩ | ⟨Q₁, e, R, T₁, n₁, hd₁, τs₁,
        υs₁, ηs₁, ζ₁, φ₁, hP, hrQ₁⟩
    · rcases hnb with hα | ⟨c, rfl, hcγ⟩
      · exact (hinit j x' r hb α₀ hI hα).elim
      · exact (hviews j x' r hb c (hV c rfl) hcγ).elim
    · exact hfold Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁
  by_cases hji : j = i
  · subst hji
    have hb' := hb
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨hx, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    subst hx
    by_cases hQS : Q <+: S
    · exfalso
      obtain ⟨S', rfl⟩ := hQS
      obtain ⟨m, hm, hmS⟩ := Read.split hrS
      obtain rfl := Read.det hm hwr.readback
      cases S' with
      | nil => exact hxm _ _ _ _ _ _ (Read.det hmS (.base rfl rfl)).symm
      | cons e Y =>
          exact hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hexp.1).2
    have hfoldR : ∀ {P₁ : PathElems} (Q₁ : PathElems) (e : PathElem) (R : PathElems)
        (T₁ : String) (n₁ : Nat) (hd₁ : Option AdtHeader) (τs₁ : List BC.Ty) (υs₁ : List Value)
        (ηs₁ : List Lifetime) (ζ₁ : Option Lifetime) (φ₁ : Bool), ¬ Q <+: P₁ →
        P₁ = Q₁ ++ e :: R → Read root' Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁) →
        ∃ υs', Read root Q₁ (.adt T₁ n₁ false hd₁ τs₁ υs' ηs₁ ζ₁ φ₁) := by
      intro P₁ Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hQP hP hrQ₁
      exact Write.folded_back_m20 hrev (fun h' => hQP (h'.trans ⟨e :: R, hP.symm⟩)) hrQ₁
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 hrev fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hwr hQS fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hwr hQS)⟩
    /- round m59: as in `Env.PromiseLandedInv.fold_m20` -/
    have hnewc' : a ∈ H → j < Ω.curFrame.bindings.length → ¬ Q <+: S ++ .deref :: X →
        ∀ {w₀ : Value}, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) →
        w₀.LandSubjectAt X a →
        (Value.PromiseLanded D Ω root S w₀ τ_p X a →
          Value.PromiseLanded D (Ω.update j root') root' S w τ_p X a) →
        Value.PromiseLanded D (Ω.update j root') root' S w τ_p X a := by
      intro hγ hjc hQX w₀ hrS₀ hl₀w hconv
      refine hnewc hγ fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ hF hA => ?_
      obtain ⟨υs', hrQ₀⟩ := hfoldR Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hQX hP hrQ₁
      have hl₀ : root.LandSubjectAt (Q₁ ++ e :: R) a :=
        hP ▸ Value.LandSubjectAt.write_tuD hlr hrev hQX
      exact hconv (hres.promiseLandedNew_m59D hjc hget hrQ₀
        (.inr fun h' => hQX (h'.trans ⟨e :: R, hP.symm⟩)) hP hrS₀ hexp₀ hl₀w hl₀
        (hP ▸ Value.FoldedSpineAlong.write_tuD hF hrev fun e' Y he => hQX ⟨e' :: Y, he.symm⟩)
        (hP ▸ fun h' => hA (h'.write_tuD hwr hQX)) hγ)
    have hnewP : ∀ {w₀ : Value} {X' : PathElems} {a' : Lifetime},
        Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) →
        (α₀ ∈ H ∨ ∃ c, α = some c ∧ c ∈ H) → w₀.LandSubjectAt X' a' →
        (a' ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a' ∉ Γ₀.frozen)) →
        Value.PromiseLanded D Ω root S w₀ τ_p X' a' := by
      intro w₀ X' a' hrS₀ hnb hl ha'
      refine hnewb hnb fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ => ?_
      obtain ⟨υs', hrQ₀⟩ := hfoldR Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hQS hP hrQ₁
      exact hres.2.promiseLanded hll hget hrQ₀ hP hrS₀ hexp₀ hnb hl ha'
    by_cases hSQ : S <+: Q
    · obtain ⟨Z, rfl⟩ := hSQ
      obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hwr
      obtain rfl := Read.det hw₂.readback hrS
      cases Z with
      | nil => exact absurd ⟨[], by simp⟩ hQS
      | cons e Z' =>
      obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow_m18 hw₁
      obtain ⟨n₂, hn₂, hrold⟩ := Read.split hrd
      obtain rfl := Read.det hn₂ hr₁
      obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      by_cases hZX : Z' <+: X
      · obtain ⟨X', rfl⟩ := hZX
        cases X' with
        | nil =>
            obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlX
            rw [List.append_nil] at hrn
            obtain rfl := Read.det hrn hwZ.readback
            exact absurd hn (hxl a)
        | cons e₁ Y =>
            exact .inr (.inl fun hs => hxS e₁ Y
              ((Value.FoldedSpineAlong.append_iff_tuD hwZ.readback).mp hs).2)
      · have hQX : ¬ (S ++ .deref :: Z') <+: S ++ .deref :: X := fun hp' =>
          hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
        rcases hacase with ha₀ | hγ
        · have hl₀ : w₀.LandSubjectAt X a :=
            Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
          have hp : Value.PromiseLanded D Ω root S w₀ τ_p X a := by
            rcases hsubc with hsub₀ | hnb
            · exact h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hsub₀ hexp₀ hl₀ ha₀
            · exact hnewP hr₁ hnb hl₀ ha₀
          exact (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc =>
            hfc.write_tuD hwr hQX).of_chain (hC a)
        · exact hnewc' hγ.1 hγ.2 hQX hr₁
            (Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX) fun hp =>
              (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc =>
                hfc.write_tuD hwr hQX).of_chain (hC a)
    · have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
        rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
        · exact hQS h'
        · exact hSQ h'
      obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrS hQS
      rcases hn' with rfl | ⟨Z, he, -, -⟩
      swap
      · exact absurd ⟨Z, he.symm⟩ hSQ
      rcases hacase with ha₀ | hγ
      · have hp : Value.PromiseLanded D Ω root S w τ_p X a := by
          rcases hsubc with hsub₀ | hnb
          · exact h j x' root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hsub₀ hexp₀ hlX ha₀
          · exact hnewP hrn' hnb hlX ha₀
        exact (hp.root_m20 fun hi => hi.write_tuD hwr (hoff _)).of_chain (hC a)
      · exact hnewc' hγ.1 hγ.2 (hoff _) hrn' hlX fun hp =>
          (hp.root_m20 fun hi => hi.write_tuD hwr (hoff _)).of_chain (hC a)
  · have hb₀ := hb
    rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb₀
    rcases hacase with ha₀ | hγ
    · have hp : Value.PromiseLanded D Ω r S w τ_p X a := by
        rcases hsubc with hsub₀ | hnb
        · exact h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb₀ hrS hsub₀ hexp hlX ha₀
        · exact hnewb hnb fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ =>
            hres.2.promiseLanded hll hb₀ hrQ₁ hP hrS hexp hnb hlX ha₀
      exact hp.of_chain (hC a)
    · exact hnewc hγ.1 fun Q₁ e R T₁ n₁ hd₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hP hrQ₁ hF hA =>
        (hres.promiseLandedNew_m59D hγ.2 hb₀ hrQ₁ (.inl hji) hP hrS hexp hlX (hP ▸ hlr)
          (hP ▸ hF) (hP ▸ hA) hγ.1).of_chain (hC a)

end BorrowCheck.LLBCA
