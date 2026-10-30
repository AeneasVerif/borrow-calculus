/-
  BorrowCheck.LLBCA.Proofs.Typing.ShcRev — a value transform loses no recorded hidden
  constraint that the weakened context does not entail (Lean-only).

  The view transports of the end transforms need the hidden constraints recorded below the mode
  for the transformed value (`Value.SatBelowMode`); the views up to saturation provide them for
  the value *after* the transform. `Value.ShcRev Γ s t` carries them back: every constraint
  recorded for `s` in a mode is recorded for `t` in the same mode, or is entailed. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMono
public import BorrowCheck.LLBCA.Proofs.RetargetLinks

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: in every weakening `Γ'` of `Γ` and every mode, the hidden constraints recorded
    for `s` (`shared_hidden_constraints`) are recorded for `t` or entailed by `Γ'`.
    Proof-only. -/
structure Value.ShcRev (Γ : LftCtx) (s t : Value) : Prop where
  rev : ∀ {Γ' : LftCtx}, BC.Ctx.Le Γ Γ' → ∀ (m : BC.ExtSubtypeMode) (c : BC.LftConstraint),
    c ∈ Value.sharedHiddenConstraints Γ' m s →
    c ∈ Value.sharedHiddenConstraints Γ' m t ∨ BC.LftLe Γ' (some c.shorter) (some c.longer)

namespace Value.ShcRev

variable {Γ : LftCtx}

theorem refl (v : Value) : Value.ShcRev Γ v v :=
  ⟨fun _ _ _ hc => Or.inl hc⟩

theorem trans {u v w : Value} (h₁ : Value.ShcRev Γ u v) (h₂ : Value.ShcRev Γ v w) :
    Value.ShcRev Γ u w := by
  refine ⟨fun hle m c hc => ?_⟩
  rcases h₁.rev hle m c hc with hv | hent
  case inl => exact h₂.rev hle m c hv
  case inr => exact Or.inr hent

theorem of_subset {s t : Value}
    (h : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m s ⊆ Value.sharedHiddenConstraints Γ' m t) :
    Value.ShcRev Γ s t :=
  ⟨fun _ m _ hc => Or.inl (h _ m hc)⟩

/-- Subtyping keeps the recorded constraints exactly. -/
theorem subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {s t : Value} (h : Subtype D Δ Γx Α Λ s t) : Value.ShcRev Γ s t :=
  of_subset (fun Γ' m => h.sharedHiddenConstraints_supset Γ' m)

/-- A wrapper whose recorded constraints are, in each mode, those of its content in a mode
    computed from the context and the wrapper alone. -/
theorem wrap {s t s' t' : Value} (f : LftCtx → BC.ExtSubtypeMode → BC.ExtSubtypeMode)
    (hs : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m s' = Value.sharedHiddenConstraints Γ' (f Γ' m) s)
    (ht : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m t' = Value.sharedHiddenConstraints Γ' (f Γ' m) t)
    (h : Value.ShcRev Γ s t) : Value.ShcRev Γ s' t' := by
  refine ⟨fun {Γ'} hle m c hc => ?_⟩
  rw [hs] at hc
  rw [ht]
  exact h.rev hle (f Γ' m) c hc

/-- Reverse transport of the recorded hidden constraints below the mode. -/
theorem satBelowMode {s t : Value} (h : Value.ShcRev Γ s t) {Γ' : LftCtx}
    {H : Finset Lifetime} {m : BC.ExtSubtypeMode} (hle : BC.Ctx.Le Γ Γ')
    (hs : Value.SatBelowMode Γ' H m t) : Value.SatBelowMode Γ' H m s := by
  intro ρ hm «λ» hlam hlρ c hc
  rcases h.rev hle _ c hc with ht | hent
  case inl => exact hs ρ hm «λ» hlam hlρ c ht
  case inr => exact hent

/-- Reverse transport of the hidden constraints justified below the mode (`Value.SatBelow`),
    through the converse of the witness lemma. -/
theorem satBelow {s t : Value} (h : Value.ShcRev Γ s t) {Γ' : LftCtx}
    {H : Finset Lifetime} {m : BC.ExtSubtypeMode} (hle : BC.Ctx.Le Γ Γ')
    (hs : Value.SatBelow Γ' H m t) : Value.SatBelow Γ' H m s := by
  intro α₀ ρ hm hρ hlρ lam η P hlam hadt hP hE
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hr, hη⟩ := hadt
  have hc := Value.mem_sharedHiddenConstraints_of_read (Γ := Γ') («λ» := lam) hr rfl hη hP hE
  rcases h.rev hle _ _ hc with ht | hent
  case inl =>
    obtain ⟨ρ', hm', -, P', T', n', cons', αs'?, τs', vs', ηs', hr', hη', hP', hE'⟩ :=
      Value.sharedHiddenConstraints_witnessE t _ _ ht
    exact hs α₀ ρ hm hρ hlρ lam η P' hlam ⟨T', n', cons', αs'?, τs', vs', ηs', hr', hη'⟩ hP' hE'
  case inr => exact hent

end Value.ShcRev

/-- Subtyping steps keep the recorded constraints exactly. -/
theorem SubtypeSteps.shcRev {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {s t : Value}
    (h : SubtypeSteps D Δ Γ s t) : Value.ShcRev Γ s t := by
  induction h with
  | refl => exact Value.ShcRev.refl _
  | step hsub => exact Value.ShcRev.subtype hsub
  | trans _ _ ih₀₁ ih₁₂ => exact ih₀₁.trans ih₁₂

/-! ### Recorded constraints of the single-content wrappers -/

/-- Outside `shared-strict` (where nothing is recorded), `w` records the constraints of `v` in
    the mode `f m`: then it does in every mode, provided `f` keeps `shared-strict`. -/
theorem Value.sharedHiddenConstraints_eq_of_ne_strict {Γ : LftCtx} {v w : Value}
    {f : BC.ExtSubtypeMode → BC.ExtSubtypeMode} (hf : f .sharedStrict = .sharedStrict)
    (h : ∀ m : BC.ExtSubtypeMode, m ≠ .sharedStrict →
      Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ (f m) v)
    (m : BC.ExtSubtypeMode) :
    Value.sharedHiddenConstraints Γ m w = Value.sharedHiddenConstraints Γ (f m) v := by
  by_cases hm : m = .sharedStrict
  case pos =>
    subst hm
    rw [hf]
    simp [Value.sharedHiddenConstraints]
  case neg => exact h m hm

theorem BC.ExtSubtypeMode.cross_sharedStrict (Γ : BC.LftCtx) (β : Option Lifetime) :
    BC.ExtSubtypeMode.cross Γ .sharedStrict β = .sharedStrict := rfl

section Equations

variable {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}

theorem Value.sharedHiddenConstraints_box :
    Value.sharedHiddenConstraints Γ m (.box v) = Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_ghost (ηs : List Lifetime) :
    Value.sharedHiddenConstraints Γ m (.ghost v ηs) = Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_fakeMutLoan (α : Option Lifetime) :
    Value.sharedHiddenConstraints Γ m (.fakeMutLoan α v) = Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_virtualMutLoan (α₀ α : Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value) :
    Value.sharedHiddenConstraints Γ m (.virtualMutLoan α₀ α v τ_f τs) =
      Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) :
    Value.sharedHiddenConstraints Γ m (.shrLoan vis ℓ α v) = Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_botSome (τ : BC.Value) :
    Value.sharedHiddenConstraints Γ m (.bot (some v) τ) = Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_ifThenElse (sy : SymbolId) (b : Bool) (τ_i_0 τ : BC.Value) :
    Value.sharedHiddenConstraints Γ m (.ifThenElse sy b v τ_i_0 τ) =
      Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_activatedResBorrow (α : Option Lifetime) (τ_p : BC.Value)
    (β : Option Lifetime) (τ_f : BC.Value) :
    Value.sharedHiddenConstraints Γ m (.activatedResBorrow α τ_p β τ_f v) =
      Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_activatedResLoan (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (β : Option Lifetime) (τ_f : BC.Value) (ηs : List Lifetime) :
    Value.sharedHiddenConstraints Γ m (.activatedResLoan α τ_p τ_c β τ_f v ηs) =
      Value.sharedHiddenConstraints Γ m v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict (f := id) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints, id]) m

theorem Value.sharedHiddenConstraints_mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Value) :
    Value.sharedHiddenConstraints Γ m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) =
      Value.sharedHiddenConstraints Γ (BC.ExtSubtypeMode.cross Γ m (some α₀)) v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict
    (f := fun m => BC.ExtSubtypeMode.cross Γ m (some α₀)) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints]) m

theorem Value.sharedHiddenConstraints_resLoan (res : Bool) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) :
    Value.sharedHiddenConstraints Γ m (.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs) =
      Value.sharedHiddenConstraints Γ (BC.ExtSubtypeMode.cross Γ m (some α₀)) v :=
  Value.sharedHiddenConstraints_eq_of_ne_strict
    (f := fun m => BC.ExtSubtypeMode.cross Γ m (some α₀)) rfl
    (fun _ _ => by simp only [Value.sharedHiddenConstraints]) m

theorem Value.sharedHiddenConstraints_var (a : String) :
    Value.sharedHiddenConstraints Γ m (.var a v) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

theorem Value.sharedHiddenConstraints_cyclicMutBorrow (ℓ : LoanId) (Α_c : BC.LftSet)
    (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) :
    Value.sharedHiddenConstraints Γ m (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

theorem Value.sharedHiddenConstraints_cyclicResLoan (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
    (β₀ β : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    Value.sharedHiddenConstraints Γ m (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

end Equations

theorem Value.sharedHiddenConstraints_tuple_set_subset {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {vs : List Value} {i : Nat} (hi : i < vs.length) (t : Value) :
    Value.sharedHiddenConstraints Γ m t ⊆
      Value.sharedHiddenConstraints Γ m (.tuple (vs.set i t)) := by
  have h := Value.sharedHiddenConstraints_tuple_subset (Γ := Γ) (m := m) (vs := vs.set i t) i
    (by simpa using hi)
  simpa using h

theorem Value.sharedHiddenConstraints_adt_set_subset {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {i : Nat} (hi : i < vs.length)
    (t : Value) :
    Value.sharedHiddenConstraints Γ m t ⊆
      Value.sharedHiddenConstraints Γ m (.adt T n cons αs? τs (vs.set i t) ηs) := by
  have h := Value.sharedHiddenConstraints_adt_subset (Γ := Γ) (m := m) (T := T) (n := n)
    (cons := cons) (αs? := αs?) (τs := τs) (vs := vs.set i t) (ηs := ηs) i (by simpa using hi)
  simpa using h

theorem Value.sharedHiddenConstraints_tuple_mem_subset {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {vs : List Value} {w : Value} (hw : w ∈ vs) :
    Value.sharedHiddenConstraints Γ m w ⊆ Value.sharedHiddenConstraints Γ m (.tuple vs) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  exact Value.sharedHiddenConstraints_tuple_subset k hk

theorem Value.sharedHiddenConstraints_adt_mem_subset {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {w : Value} (hw : w ∈ vs) :
    Value.sharedHiddenConstraints Γ m w ⊆
      Value.sharedHiddenConstraints Γ m (.adt T n cons αs? τs vs ηs) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  exact Value.sharedHiddenConstraints_adt_subset k hk

/-- Two wrappers recording, in each mode, the constraints of their contents in that same mode. -/
theorem Value.ShcRev.transparent {Γ : LftCtx} {s t s' t' : Value}
    (hs : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m s' = Value.sharedHiddenConstraints Γ' m s)
    (ht : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m t' = Value.sharedHiddenConstraints Γ' m t)
    (h : Value.ShcRev Γ s t) : Value.ShcRev Γ s' t' :=
  h.wrap (fun _ m => m) hs ht

theorem Value.ShcRev.box {Γ : LftCtx} {s t : Value} (h : Value.ShcRev Γ s t) :
    Value.ShcRev Γ (.box s) (.box t) :=
  h.transparent (fun _ _ => Value.sharedHiddenConstraints_box)
    (fun _ _ => Value.sharedHiddenConstraints_box)

theorem Value.ShcRev.mutBorrow {Γ : LftCtx} {s t : Value} (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (α' : Option Lifetime) (τ'_p_0 τ'_p : BC.Value)
    (h : Value.ShcRev Γ s t) :
    Value.ShcRev Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p s) (.mutBorrow ℓ α₀ α' τ'_p_0 τ'_p t) :=
  h.wrap (fun Γ' m => BC.ExtSubtypeMode.cross Γ' m (some α₀))
    (fun _ _ => Value.sharedHiddenConstraints_mutBorrow _ _ _ _ _)
    (fun _ _ => Value.sharedHiddenConstraints_mutBorrow _ _ _ _ _)

theorem Value.ShcRev.resLoan {Γ : LftCtx} {s t : Value} (res : Bool) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) (res' : Bool) (ℓ' : LoanId) (α' : Option Lifetime)
    (τ'_p : BC.Value) (vis' : Bool) (β'₀ : Lifetime) (β' : Option Lifetime) (τ'_f : BC.Value)
    (τs' : List BC.Value) (h : Value.ShcRev Γ s t) :
    Value.ShcRev Γ (.resLoan res ℓ α₀ α τ_p s vis β₀ β τ_f τs)
      (.resLoan res' ℓ' α₀ α' τ'_p t vis' β'₀ β' τ'_f τs') :=
  h.wrap (fun Γ' m => BC.ExtSubtypeMode.cross Γ' m (some α₀))
    (fun _ _ => Value.sharedHiddenConstraints_resLoan _ _ _ _ _ _ _ _ _ _)
    (fun _ _ => Value.sharedHiddenConstraints_resLoan _ _ _ _ _ _ _ _ _ _)

private theorem foldl_shc_mem {Γ : LftCtx} {m : BC.ExtSubtypeMode} {vs : List Value}
    {c : BC.LftConstraint} :
    c ∈ vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m w) ∅ ↔
      ∃ w ∈ vs, c ∈ Value.sharedHiddenConstraints Γ m w := by
  constructor
  case mp =>
    intro h
    obtain h | h := (mem_foldl_union _ vs ∅ c).mp h
    case inl => exact absurd h (Finset.notMem_empty c)
    case inr => exact h
  case mpr =>
    intro h
    exact (mem_foldl_union _ vs ∅ c).mpr (Or.inr h)

/-- The components of a list with one component replaced. -/
private theorem foldl_set_rev {Γ : LftCtx} {Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ')
    {m : BC.ExtSubtypeMode} {vs : List Value} {i : Nat} {s t : Value}
    (hlookup : vs[i]? = some s) (h : Value.ShcRev Γ s t) {c : BC.LftConstraint}
    (hc : c ∈ vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m w) ∅) :
    c ∈ (vs.set i t).foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m w) ∅ ∨
      BC.LftLe Γ' (some c.shorter) (some c.longer) := by
  obtain ⟨w, hw, hcw⟩ := foldl_shc_mem.mp hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hlookup).1
  by_cases hki : k = i
  case pos =>
    subst hki
    have hget : vs[k] = s := (List.getElem?_eq_some_iff.mp hlookup).2
    rw [hget] at hcw
    rcases h.rev hle m c hcw with ht | hent
    case inl =>
      refine Or.inl (foldl_shc_mem.mpr ⟨t, ?_, ht⟩)
      exact List.mem_iff_getElem.mpr ⟨k, by simpa using hk, by simp⟩
    case inr => exact Or.inr hent
  case neg =>
    refine Or.inl (foldl_shc_mem.mpr ⟨vs[k], ?_, hcw⟩)
    exact List.mem_iff_getElem.mpr ⟨k, by simpa using hk,
      List.getElem_set_ne (fun heq => hki heq.symm) _⟩

/-- Lists of components related componentwise. -/
private theorem foldl_all_rev {Γ : LftCtx} {Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ')
    {m : BC.ExtSubtypeMode} {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.ShcRev Γ vs[i] (vs'[i]'(hlen ▸ hi)))
    {c : BC.LftConstraint}
    (hc : c ∈ vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m w) ∅) :
    c ∈ vs'.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m w) ∅ ∨
      BC.LftLe Γ' (some c.shorter) (some c.longer) := by
  obtain ⟨w, hw, hcw⟩ := foldl_shc_mem.mp hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  rcases (h k hk).rev hle m c hcw with ht | hent
  case inl => exact Or.inl (foldl_shc_mem.mpr ⟨_, List.getElem_mem _, ht⟩)
  case inr => exact Or.inr hent

theorem Value.ShcRev.tuples {Γ : LftCtx} {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.ShcRev Γ vs[i] (vs'[i]'(hlen ▸ hi))) :
    Value.ShcRev Γ (.tuple vs) (.tuple vs') := by
  refine ⟨fun {Γ'} hle m c hc => ?_⟩
  by_cases hm : m = .sharedStrict
  case pos =>
    subst hm
    simp [Value.sharedHiddenConstraints] at hc
  case neg =>
    have heq : ∀ ws : List Value, Value.sharedHiddenConstraints Γ' m (.tuple ws) =
        ws.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m w) ∅ := by
      intro ws
      simp only [Value.sharedHiddenConstraints]
    rw [heq] at hc
    rw [heq]
    exact foldl_all_rev hle hlen h hc

theorem Value.ShcRev.adts {Γ : LftCtx} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs vs' : List Value}
    {ηs : List Lifetime} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.ShcRev Γ vs[i] (vs'[i]'(hlen ▸ hi))) :
    Value.ShcRev Γ (.adt T n cons αs? τs vs ηs) (.adt T n cons αs? τs vs' ηs) := by
  refine ⟨fun {Γ'} hle m c hc => ?_⟩
  cases m with
  | sharedExists ρ =>
      cases ρ with
      | none => simp [Value.sharedHiddenConstraints] at hc
      | some ρ =>
          simp only [Value.sharedHiddenConstraints, Finset.mem_union] at hc ⊢
          rcases hc with hη | hc
          case inl => exact Or.inl (Or.inl hη)
          case inr =>
            rcases foldl_all_rev hle hlen h hc with ht | hent
            case inl => exact Or.inl (Or.inr ht)
            case inr => exact Or.inr hent
  | sharedStrict => simp [Value.sharedHiddenConstraints] at hc
  | regular => simp [Value.sharedHiddenConstraints] at hc
  | fnptr => simp [Value.sharedHiddenConstraints] at hc

theorem Value.ShcRev.tupleSet {Γ : LftCtx} {vs : List Value} {i : Nat} {s t : Value}
    (hlookup : vs[i]? = some s) (h : Value.ShcRev Γ s t) :
    Value.ShcRev Γ (.tuple vs) (.tuple (vs.set i t)) := by
  refine ⟨fun {Γ'} hle m c hc => ?_⟩
  by_cases hm : m = .sharedStrict
  case pos =>
    subst hm
    simp [Value.sharedHiddenConstraints] at hc
  case neg =>
    have heq : ∀ ws : List Value, Value.sharedHiddenConstraints Γ' m (.tuple ws) =
        ws.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m w) ∅ := by
      intro ws
      simp only [Value.sharedHiddenConstraints]
    rw [heq] at hc
    rw [heq]
    exact foldl_set_rev hle hlookup h hc

theorem Value.ShcRev.adtSet {Γ : LftCtx} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {i : Nat} {s t : Value}
    (hlookup : vs[i]? = some s) (h : Value.ShcRev Γ s t) :
    Value.ShcRev Γ (.adt T n cons αs? τs vs ηs) (.adt T n cons αs? τs (vs.set i t) ηs) := by
  refine ⟨fun {Γ'} hle m c hc => ?_⟩
  cases m with
  | sharedExists ρ =>
      cases ρ with
      | none => simp [Value.sharedHiddenConstraints] at hc
      | some ρ =>
          simp only [Value.sharedHiddenConstraints, Finset.mem_union] at hc ⊢
          rcases hc with hη | hc
          case inl => exact Or.inl (Or.inl hη)
          case inr =>
            rcases foldl_set_rev hle hlookup h hc with ht | hent
            case inl => exact Or.inl (Or.inr ht)
            case inr => exact Or.inr hent
  | sharedStrict => simp [Value.sharedHiddenConstraints] at hc
  | regular => simp [Value.sharedHiddenConstraints] at hc
  | fnptr => simp [Value.sharedHiddenConstraints] at hc

/-- A value recording nothing satisfies the hypothesis of the view transports. -/
theorem Value.SatBelowMode.of_empty {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {v : Value}
    (h : ∀ «λ» : Lifetime, Value.sharedHiddenConstraints Γ' (.sharedExists (some «λ»)) v = ∅) :
    Value.SatBelowMode Γ' H m v := by
  intro ρ _ «λ» _ _ c hc
  rw [h «λ»] at hc
  exact absurd hc (Finset.notMem_empty c)

/-- The value given back, possibly below a fake mutable loan. -/
theorem Value.SatBelowMode.of_iteFake {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {vis : Bool} {α : Option Lifetime} {v : Value}
    (h : Value.SatBelowMode Γ' H m (if vis = true then .fakeMutLoan α v else v)) :
    Value.SatBelowMode Γ' H m v := by
  cases vis with
  | true => exact h.child (fun _ => Value.sharedHiddenConstraints_fakeMutLoan _)
  | false => exact h

/-- Values recording nothing in any mode. -/
theorem Value.ShcRev.of_empty {Γ : LftCtx} {s t : Value}
    (h : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode), Value.sharedHiddenConstraints Γ' m s = ∅) :
    Value.ShcRev Γ s t := by
  refine ⟨fun {Γ'} _ m c hc => ?_⟩
  rw [h Γ' m] at hc
  exact absurd hc (Finset.notMem_empty c)

theorem Value.sharedHiddenConstraints_mutLoan {Γ : LftCtx} {m : BC.ExtSubtypeMode} (vis : Bool)
    (ℓ : LoanId) (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    Value.sharedHiddenConstraints Γ m (.mutLoan vis ℓ α₀ α τ_f τs) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

theorem Value.sharedHiddenConstraints_shrBorrow {Γ : LftCtx} {m : BC.ExtSubtypeMode} (ℓ : LoanId)
    (α₀ : Lifetime) (τ₀ : BC.Value) (α : Option Lifetime) (τ : BC.Value) :
    Value.sharedHiddenConstraints Γ m (.shrBorrow ℓ α₀ τ₀ α τ) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

theorem Value.sharedHiddenConstraints_cyclicResBorrow {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f τ_p : BC.Value)
    (τs : List BC.Value) :
    Value.sharedHiddenConstraints Γ m (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

theorem Value.sharedHiddenConstraints_cyclicMutLoan {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value) :
    Value.sharedHiddenConstraints Γ m (.cyclicMutLoan vis ℓ Α_c α τ_f τs) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

/-- Every constraint recorded below a mutable borrow whose initial lifetime is dead is
    entailed: its shorter lifetime lies below the dead initial lifetime. -/
theorem Value.ShcRev.of_deadMutBorrow {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c t : Value}
    (hdead : BC.LftDead Γ (some α₀)) :
    Value.ShcRev Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) t := by
  refine ⟨fun {Γ'} hle m c hc => Or.inr ?_⟩
  obtain ⟨ρ, -, -, P, T, n, cons, αs?, τs, vs, ηs, hr, -, hP⟩ :=
    Value.sharedHiddenConstraints_witness _ m c hc
  cases P with
  | nil => cases hr.det (.base rfl rfl)
  | cons e P =>
      have hα : BC.LftLe Γ' (some c.shorter) (some α₀) := by
        cases e with
        | deref => exact hP.2.2.1 [] P ℓ α₀ α τ_p_0 τ_p v_c rfl (.base rfl rfl)
        | var | loan | cycle | bot | field | ifThenElse =>
            obtain ⟨w, hw, -⟩ := Read.cons_iff.mp hr
            simp [Value.childAt] at hw
      exact .deadLe ((hle.lftDead hdead).leDead hα)

theorem Value.sharedHiddenConstraints_resBorrow {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Value) (τs : List BC.Value)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Value) :
    Value.sharedHiddenConstraints Γ m (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) = ∅ := by
  cases m with
  | sharedStrict | sharedExists | regular | fnptr => simp [Value.sharedHiddenConstraints]

/-- Every constraint recorded below a reserved loan whose initial lifetime is dead is entailed. -/
theorem Value.ShcRev.of_deadResLoan {Γ : LftCtx} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
    {v_c t : Value} (hdead : BC.LftDead Γ (some α₀)) :
    Value.ShcRev Γ (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) t := by
  refine ⟨fun {Γ'} hle m c hc => Or.inr ?_⟩
  obtain ⟨ρ, -, -, P, T, n, cons, αs?, τs', vs, ηs, hr, -, hP⟩ :=
    Value.sharedHiddenConstraints_witness _ m c hc
  cases P with
  | nil => cases hr.det (.base rfl rfl)
  | cons e P =>
      have hα : BC.LftLe Γ' (some c.shorter) (some α₀) := by
        cases e with
        | loan =>
            exact hP.2.2.2 [] P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs rfl (.base rfl rfl)
        | var | deref | cycle | bot | field | ifThenElse =>
            obtain ⟨w, hw, -⟩ := Read.cons_iff.mp hr
            simp [Value.childAt] at hw
      exact .deadLe ((hle.lftDead hdead).leDead hα)

end BorrowCheck.LLBCA

end
