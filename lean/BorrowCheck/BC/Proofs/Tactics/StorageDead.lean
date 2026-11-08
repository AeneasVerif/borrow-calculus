module

public import BorrowCheck.BC.Proofs.Tactics.WP
public import BorrowCheck.BC.Proofs.Tactics.LftDecide
public import BorrowCheck.BC.Proofs.Tactics.Lemmas
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.EnvLegacy
public import BorrowCheck.Tactics.Termination

@[expose] public section

/-!
# The end of the storage of a local

The extracted rustc tests end the storage of a local `x` with
`_xk = &mut x; _uk = storage_dead::<'static, 'α, τ>(move _xk);`: a fresh `α`
(and the lifetimes of `τ` which are not live, made live again for the call),
`α ≤ 'static`, the borrow promising `⊥(τ)`, the call, the end of `α` (and of the
revived lifetimes) and the removal of the dead loan of `x`
(`Reorg-FreshLifetime`, `Reorg-AddConstraint`, `Eval-Assign` with
`Rv-MutBorrow`, `Eval-Call`, `Reorg-EndLifetimes`, `Reorg-Subtype`).

`wpBlock_storageDead` derives this sequence once and for all. The end of the
lifetimes ranges over the whole environment: the bindings other than `x`, `_xk`
and `_uk` are left unchanged by it, which is checked by the computable
`Env.endStableExceptB` (all their lifetimes are live, no function pointer, all
their ADTs declared), whose soundness gives the `End`, `endable` and `valid`
premises on these bindings.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-! ### Values unchanged by the end of the dead lifetimes -/

/-- An optional lifetime of a type which is a free lifetime live in `Γ`. -/
def lftLiveB (Γ : LftCtx) : Option LftVar → Bool
  | some (.free a) => decide (a ∈ Γ.live)
  | _ => false

mutual

/-- `τ` has only free lifetimes live in `Γ` (outside the layout annotations), no
    function pointer, and only ADTs declared in `D`: the end of the lifetimes
    dead in `Γ` leaves it unchanged, and it is endable and valid in `Γ`
    (`Value.endStableB_sound`). -/
def Value.endStableB (D : DeclCtx) (Γ : LftCtx) : Value → Bool
  | .lit _ => true
  | .var _ => true
  | .tuple τs => Value.endStableListB D Γ τs
  | .mutBorrow α τ_p τ_c =>
    lftLiveB Γ α && Value.endStableB D Γ τ_p && Value.endStableB D Γ τ_c
  | .shrBorrow α τ => lftLiveB Γ α && Value.endStableB D Γ τ
  | .mutLoan α τ => lftLiveB Γ α && Value.endStableB D Γ τ
  | .shrLoan α τ => lftLiveB Γ α && Value.endStableB D Γ τ
  | .resBorrow α τ_p β τ_f =>
    lftLiveB Γ α && lftLiveB Γ β && Value.endStableB D Γ τ_p && Value.endStableB D Γ τ_f
  | .resLoan α τ_p τ_c β τ_f =>
    lftLiveB Γ α && lftLiveB Γ β && Value.endStableB D Γ τ_p && Value.endStableB D Γ τ_c &&
      Value.endStableB D Γ τ_f
  | .box τ => Value.endStableB D Γ τ
  | .adt T αs τs =>
    (D.types.find? (·.name = T)).isSome && αs.all (lftLiveB Γ) && Value.endStableListB D Γ τs
  | .cons _ _ _ υs => Value.endStableListB D Γ υs
  | .bot _ => true
  | .fnPtr .. => false
  | .symbolic .. => true
  | .ifThenElse _ τ₀ τ₁ => Value.endStableB D Γ τ₀ && Value.endStableB D Γ τ₁

/-- `Value.endStableB` on every element of a list. -/
def Value.endStableListB (D : DeclCtx) (Γ : LftCtx) : List Value → Bool
  | [] => true
  | τ :: τs => Value.endStableB D Γ τ && Value.endStableListB D Γ τs

end

/-- `Value.endStableB` on the bindings of `bs` (the first at position `n`) whose
    positions are not in `skip`. -/
def Env.endStableExceptB (D : DeclCtx) (Γ : LftCtx) (skip : List Nat) :
    Nat → List (String × Value) → Bool
  | _, [] => true
  | n, (_, τ) :: bs =>
    (skip.contains n || Value.endStableB D Γ τ) && Env.endStableExceptB D Γ skip (n + 1) bs

theorem lftLiveB_sound {Γ : LftCtx} {α : Option LftVar} (h : lftLiveB Γ α = true) :
    ∃ a, α = some (.free a) ∧ a ∈ Γ.live := by
  match α, h with
  | some (.free a), h => exact ⟨a, rfl, by simpa [lftLiveB] using h⟩

theorem Value.endStableListB_iff {D : DeclCtx} {Γ : LftCtx} :
    ∀ {τs : List Value}, Value.endStableListB D Γ τs = true ↔
      ∀ i (hi : i < τs.length), Value.endStableB D Γ τs[i] = true
  | [] => by simp [Value.endStableListB]
  | τ :: τs => by
    rw [Value.endStableListB, Bool.and_eq_true, Value.endStableListB_iff]
    constructor
    · rintro ⟨h, hs⟩ i hi
      cases i with
      | zero => exact h
      | succ i => exact hs i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

/-- The three conclusions of `Value.endStableB`. -/
def EndStable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Value) : Prop :=
  τ.EndLifetimes D Γ τ ∧ τ.Endable D Δ Γ ∧ τ.AllValidLifetimes Γ

theorem not_lftDead_of_mem {Γ : LftCtx} {a : Lifetime} (h : a ∈ Γ.live) :
    ¬ LftDead Γ (some a) := fun hd => LftDead.not_live hd h

theorem Value.endStableB_sound {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (τ : Value), Value.endStableB D Γ τ = true → EndStable D Δ Γ τ
  | .lit _, _ => ⟨.lit rfl rfl, .lit rfl, .lit rfl⟩
  | .var _, _ => ⟨.var rfl rfl, .var rfl, .var rfl⟩
  | .tuple τs, h => by
    rw [Value.endStableB, Value.endStableListB_iff] at h
    have ih : ∀ i (hi : i < τs.length), EndStable D Δ Γ τs[i] := fun i hi =>
      Value.endStableB_sound (Δ := Δ) τs[i] (h i hi)
    exact ⟨.tuple rfl rfl rfl (fun i hi => (ih i hi).1),
      .tuple rfl (fun i hi => (ih i hi).2.1), .tuple rfl (fun i hi => (ih i hi).2.2)⟩
  | .mutBorrow α τ_p τ_c, h => by
    simp only [Value.endStableB, Bool.and_eq_true] at h
    obtain ⟨⟨hα, hp⟩, hc⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hα
    have ihp := Value.endStableB_sound (Δ := Δ) τ_p hp
    have ihc := Value.endStableB_sound (Δ := Δ) τ_c hc
    exact ⟨.mutBorrowLive (α := some a) rfl rfl ha ihp.1 ihc.1,
      .mutBorrow (α := some a) rfl (fun hd => absurd hd (not_lftDead_of_mem ha)) ihc.2.1,
      .mutBorrow (α := some a) rfl (LftLiveOpt_some.mpr ha) ihp.2.2 ihc.2.2⟩
  | .shrBorrow α τ, h => by
    simp only [Value.endStableB, Bool.and_eq_true] at h
    obtain ⟨hα, h⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hα
    have ih := Value.endStableB_sound (Δ := Δ) τ h
    exact ⟨.shrBorrowLive (α := some a) rfl rfl ha ih.1, .shrBorrow (α := some a) rfl,
      .shrBorrow (α := some a) rfl (LftLiveOpt_some.mpr ha) ih.2.2⟩
  | .mutLoan α τ, h => by
    simp only [Value.endStableB, Bool.and_eq_true] at h
    obtain ⟨hα, h⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hα
    have ih := Value.endStableB_sound (Δ := Δ) τ h
    exact ⟨.mutLoanLive (α := some a) rfl rfl ha ih.1, .mutLoan (α := some a) rfl ih.2.1,
      .mutLoan (α := some a) rfl (LftLiveOpt_some.mpr ha) ih.2.2⟩
  | .shrLoan α τ, h => by
    simp only [Value.endStableB, Bool.and_eq_true] at h
    obtain ⟨hα, h⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hα
    have ih := Value.endStableB_sound (Δ := Δ) τ h
    exact ⟨.shrLoanLive (α := some a) rfl rfl ha ih.1, .shrLoan (α := some a) rfl ih.2.1,
      .shrLoan (α := some a) rfl (LftLiveOpt_some.mpr ha) ih.2.2⟩
  | .resBorrow α τ_p β τ_f, h => by
    simp only [Value.endStableB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hα, hβ⟩, hp⟩, hf⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hα
    obtain ⟨b, rfl, hb⟩ := lftLiveB_sound hβ
    have ihp := Value.endStableB_sound (Δ := Δ) τ_p hp
    have ihf := Value.endStableB_sound (Δ := Δ) τ_f hf
    exact ⟨.resBorrow (α := some a) (β := some b) rfl rfl
        (LftCtx.endLft_eq_self (α := some a) (LftLiveOpt_some.mpr ha)).symm
        (LftCtx.endLft_eq_self (α := some b) (LftLiveOpt_some.mpr hb)).symm ihp.1 ihf.1,
      .resBorrow (α := some a) (β := some b) rfl ihp.2.1
        (fun hd => absurd hd (not_lftDead_of_mem hb)),
      .resBorrow (α := some a) (β := some b) rfl (LftLiveOpt_some.mpr ha) (LftLiveOpt_some.mpr hb) ihp.2.2 ihf.2.2⟩
  | .resLoan α τ_p τ_c β τ_f, h => by
    simp only [Value.endStableB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hα, hβ⟩, hp⟩, hc⟩, hf⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hα
    obtain ⟨b, rfl, hb⟩ := lftLiveB_sound hβ
    have ihp := Value.endStableB_sound (Δ := Δ) τ_p hp
    have ihc := Value.endStableB_sound (Δ := Δ) τ_c hc
    have ihf := Value.endStableB_sound (Δ := Δ) τ_f hf
    exact ⟨.resLoan (α := some a) (β := some b) rfl rfl
        (LftCtx.endLft_eq_self (α := some a) (LftLiveOpt_some.mpr ha)).symm
        (LftCtx.endLft_eq_self (α := some b) (LftLiveOpt_some.mpr hb)).symm ihp.1 ihc.1 ihf.1,
      .resLoan (α := some a) (β := some b) rfl ihc.2.1 ihf.2.1
        (fun hd => absurd hd (not_lftDead_of_mem ha)),
      .resLoan (α := some a) (β := some b) rfl (LftLiveOpt_some.mpr ha) (LftLiveOpt_some.mpr hb) ihp.2.2 ihc.2.2 ihf.2.2⟩
  | .box τ, h => by
    rw [Value.endStableB] at h
    have ih := Value.endStableB_sound (Δ := Δ) τ h
    exact ⟨.box rfl rfl ih.1, .box rfl ih.2.1, .box rfl ih.2.2⟩
  | .adt T αs τs, h => by
    simp only [Value.endStableB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hT, hαs⟩, hτs⟩ := h
    rw [Value.endStableListB_iff] at hτs
    obtain ⟨T_d, hT_d⟩ := Option.isSome_iff_exists.mp hT
    have ih : ∀ j (hj : j < τs.length), EndStable D Δ Γ τs[j] := fun j hj =>
      Value.endStableB_sound (Δ := Δ) τs[j] (hτs j hj)
    have hfree : αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
      rw [List.map_map]
      conv => lhs; rw [← List.map_id αs]
      apply List.map_congr_left
      intro α hα
      obtain ⟨a, rfl, _⟩ := lftLiveB_sound (hαs α hα)
      rfl
    have hlive : ∀ i (hi : i < (αs.map LftVar.toFree?).length),
        ∃ a, (αs.map LftVar.toFree?)[i] = some a ∧ a ∈ Γ.live := by
      intro i hi
      rw [List.length_map] at hi
      obtain ⟨a, ha, hlive⟩ := lftLiveB_sound (hαs αs[i] (List.getElem_mem hi))
      exact ⟨a, by simp [ha, LftVar.toFree?], hlive⟩
    rw [hfree]
    refine ⟨.adt rfl rfl rfl (fun i hi => ?_) rfl (fun j hj => (ih j hj).1),
      .adt rfl hT_d ?_ (fun j hj _ => (ih j hj).2.1),
      .adt rfl (fun i hi => ?_) (fun j hj => (ih j hj).2.2)⟩
    · obtain ⟨a, ha, hlive⟩ := hlive i hi
      rw [ha]
      exact (LftCtx.endLft_eq_self (α := some a) (LftLiveOpt_some.mpr hlive)).symm
    · rintro ⟨i, hi, hd⟩
      obtain ⟨a, ha, hlive⟩ := hlive i hi
      rw [ha] at hd
      exact not_lftDead_of_mem hlive hd
    · obtain ⟨a, ha, hlive⟩ := hlive i hi
      rw [ha]
      exact LftLiveOpt_some.mpr hlive
  | .cons T n τs υs, h => by
    rw [Value.endStableB, Value.endStableListB_iff] at h
    have ih : ∀ k (hk : k < υs.length), EndStable D Δ Γ υs[k] := fun k hk =>
      Value.endStableB_sound υs[k] (h k hk)
    exact ⟨.cons rfl rfl rfl (fun _ _ => .refl) rfl (fun k hk => (ih k hk).1),
      .cons rfl (fun k hk => (ih k hk).2.1), .cons rfl (fun k hk => (ih k hk).2.2)⟩
  | .bot _, _ => ⟨.bot rfl rfl (.refl), .bot rfl, .bot rfl⟩
  | .symbolic _ _, _ => ⟨.symbolic rfl rfl, .symbolic rfl, .symbolic rfl⟩
  | .ifThenElse _ τ₀ τ₁, h => by
    simp only [Value.endStableB, Bool.and_eq_true] at h
    have ih₀ := Value.endStableB_sound (Δ := Δ) τ₀ h.1
    have ih₁ := Value.endStableB_sound (Δ := Δ) τ₁ h.2
    exact ⟨.ifThenElse rfl rfl ih₀.1 ih₁.1, .ifThenElse rfl ih₀.2.1 ih₁.2.1,
      .ifThenElse rfl ih₀.2.2 ih₁.2.2⟩
decreasing_by
  all_goals remove_invImage_assumptions
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption)); omega)

theorem Env.endStableExceptB_sound {D : DeclCtx} {Γ : LftCtx} {skip : List Nat} :
    ∀ {n : Nat} {bs : List (String × Value)}, Env.endStableExceptB D Γ skip n bs = true →
      ∀ m (hm : m < bs.length), n + m ∉ skip → Value.endStableB D Γ bs[m].2 = true
  | _, [], _, m, hm, _ => absurd hm (Nat.not_lt_zero m)
  | n, (_, τ) :: bs, h, m, hm, hskip => by
    simp only [Env.endStableExceptB, Bool.and_eq_true, Bool.or_eq_true] at h
    cases m with
    | zero =>
      rcases h.1 with h' | h'
      · exact absurd (List.contains_iff_mem.mp h') hskip
      · exact h'
    | succ m =>
      have := Env.endStableExceptB_sound h.2 m (by simpa using hm)
        (by rwa [show n + 1 + m = n + (m + 1) by omega])
      simpa using this

/-! ### Environments updated at given positions -/

theorem Env.update_getElem? (Ω : Env) (i : Nat) (τ : Value) (n : Nat) :
    (Ω.update i τ).bindings[n]? =
      Ω.bindings[n]?.map (fun p => (p.1, if n = i then τ else p.2)) := by
  unfold Env.update
  split
  · next b v h =>
    rw [List.getElem?_set]
    by_cases hn : n = i
    · subst hn
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
      simp [hlt, heq]
    · simp [Ne.symm hn, hn]
  · next h =>
    by_cases hn : n = i
    · subst hn
      simp [h]
    · simp [hn]

theorem Env.update_length (Ω : Env) (i : Nat) (τ : Value) :
    (Ω.update i τ).bindings.length = Ω.bindings.length := by
  unfold Env.update
  split
  · simp
  · rfl

theorem Env.update_lookup (Ω : Env) (i : Nat) (τ : Value) (n : Nat) :
    (Ω.update i τ).lookup n = (Ω.lookup n).map (fun v => if n = i then τ else v) := by
  unfold Env.lookup
  rw [Env.update_getElem?]
  cases Ω.bindings[n]? with
  | none => rfl
  | some p =>
    by_cases hn : n = i
    · simp [hn]
    · simp [hn]

theorem Env.update_findVarPos (Ω : Env) (i : Nat) (τ : Value) (x : String) :
    (Ω.update i τ).findVarPos x = Ω.findVarPos x := by
  have hnames : (Ω.update i τ).bindings.map Prod.fst = Ω.bindings.map Prod.fst := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_map, List.getElem?_map, Env.update_getElem?]
    cases Ω.bindings[n]? with
    | none => rfl
    | some p =>
      by_cases hn : n = i
      · simp [hn]
      · simp [hn]
  have h : ∀ Ω' : Env, Ω'.findVarPos x = (Ω'.bindings.map Prod.fst).findIdx? (· == x) := by
    intro Ω'
    unfold Env.findVarPos
    rw [List.findIdx?_map]
    rfl
  rw [h, h, hnames]

theorem Env.ext_bindings {Ω Ω' : Env} (h : Ω.bindings = Ω'.bindings) : Ω = Ω' := by
  cases Ω
  cases Ω'
  simp only at h
  rw [h]

theorem Env.update_update_same (Ω : Env) (i : Nat) (τ τ' : Value) :
    (Ω.update i τ).update i τ' = Ω.update i τ' := by
  apply Env.ext_bindings
  apply List.ext_getElem?
  intro n
  simp only [Env.update_getElem?, Option.map_map, Function.comp_def]
  congr 1
  funext p
  by_cases hn : n = i
  · simp [hn]
  · simp [hn]

/-- The bindings of an environment updated at the positions `i`, `j`, `k`. -/
theorem Env.update3_getElem? (Ω : Env) (i j k : Nat) (τ_i τ_j τ_k : Value) (n : Nat) :
    (((Ω.update i τ_i).update j τ_j).update k τ_k).bindings[n]? =
      Ω.bindings[n]?.map (fun p =>
        (p.1, if n = k then τ_k else if n = j then τ_j else if n = i then τ_i else p.2)) := by
  simp only [Env.update_getElem?, Option.map_map, Function.comp_def]

theorem Env.update3_length (Ω : Env) (i j k : Nat) (τ_i τ_j τ_k : Value) :
    (((Ω.update i τ_i).update j τ_j).update k τ_k).bindings.length = Ω.bindings.length := by
  rw [Env.update_length, Env.update_length, Env.update_length]

/-- The place `x` (without projections) of a variable at position `i`. -/
theorem envAccess_var {Γ : LftCtx} {Ω : Env} {x : String} {i : Nat} {τ : Value} {k : Capa}
    (hx : Ω.findVarPos x = some i) (hτ : Ω.lookup i = some τ) :
    EnvAccess Γ Ω ⟨x, []⟩ k τ ⟨i, []⟩ :=
  EnvAccess.baseOld hx hτ (Access.baseOld rfl rfl rfl) rfl

theorem envWrite_var {Ω : Env} {i : Nat} {τ τ' : Value} (hτ : Ω.lookup i = some τ) :
    EnvWrite Ω ⟨i, []⟩ τ' (Ω.update i τ') :=
  EnvWrite.baseOld hτ (Write.baseOld rfl rfl) rfl

theorem forall₂_of_getElem? {X Y : Type} {R : X → Y → Prop} {l₁ : List X} {l₂ : List Y}
    (hlen : l₁.length = l₂.length)
    (h : ∀ (n : Nat) a b, l₁[n]? = some a → l₂[n]? = some b → R a b) : List.Forall₂ R l₁ l₂ := by
  rw [List.forall₂_iff_get]
  refine ⟨hlen, fun n h₁ h₂ => h n _ _ ?_ ?_⟩
  · simp [List.getElem?_eq_getElem h₁]
  · simp [List.getElem?_eq_getElem h₂]

theorem forall_mem_of_getElem? {X : Type} {P : X → Prop} {l : List X}
    (h : ∀ (n : Nat) a, l[n]? = some a → P a) : ∀ a ∈ l, P a := by
  intro a ha
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
  exact h n _ (List.getElem?_eq_getElem hn)

/-- The value at position `n` of an environment updated at `i`, `j`, `k`. -/
theorem Env.update3_value {i j k n : Nat} {τ_i τ_j τ_k : Value} {P : Value → Prop}
    (hk : P τ_k) (hj : P τ_j) (hi : P τ_i) (ho : n ≠ i → n ≠ j → n ≠ k → P τ) :
    P (if n = k then τ_k else if n = j then τ_j else if n = i then τ_i else τ) := by
  by_cases hnk : n = k
  · rw [if_pos hnk]
    exact hk
  · rw [if_neg hnk]
    by_cases hnj : n = j
    · rw [if_pos hnj]
      exact hj
    · rw [if_neg hnj]
      by_cases hni : n = i
      · rw [if_pos hni]
        exact hi
      · rw [if_neg hni]
        exact ho hni hnj hnk

theorem Env.update3_forall_mem {Ω : Env} {i j k : Nat} {τ_i τ_j τ_k : Value}
    {P : Value → Prop} (hk : P τ_k) (hj : P τ_j) (hi : P τ_i)
    (ho : ∀ (n : Nat) p, Ω.bindings[n]? = some p → n ≠ i → n ≠ j → n ≠ k → P p.2) :
    ∀ p ∈ (((Ω.update i τ_i).update j τ_j).update k τ_k).bindings, P p.2 := by
  refine forall_mem_of_getElem? (fun n a hn => ?_)
  rw [Env.update3_getElem?] at hn
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact Env.update3_value hk hj hi (ho n p hp)

theorem Env.update3_forall₂ {Ω : Env} {i j k : Nat} {τ_i τ_j τ_k τ'_i τ'_j τ'_k : Value}
    {R : Value → Value → Prop} (hk : R τ_k τ'_k) (hj : R τ_j τ'_j) (hi : R τ_i τ'_i)
    (ho : ∀ (n : Nat) p, Ω.bindings[n]? = some p → n ≠ i → n ≠ j → n ≠ k → R p.2 p.2) :
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ R p.2 p'.2)
      (((Ω.update i τ_i).update j τ_j).update k τ_k).bindings
      (((Ω.update i τ'_i).update j τ'_j).update k τ'_k).bindings := by
  refine forall₂_of_getElem? (by rw [Env.update3_length, Env.update3_length])
    (fun n a b ha hb => ?_)
  rw [Env.update3_getElem?] at ha hb
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [hp, Option.map_some, Option.some.injEq] at hb
  subst hb
  refine ⟨rfl, ?_⟩
  by_cases hnk : n = k
  · simp only [if_pos hnk]
    exact hk
  · simp only [if_neg hnk]
    by_cases hnj : n = j
    · simp only [if_pos hnj]
      exact hj
    · simp only [if_neg hnj]
      by_cases hni : n = i
      · simp only [if_pos hni]
        exact hi
      · simp only [if_neg hni]
        exact ho n p hp hni hnj hnk

/-! ### The lifetime context of the call -/

/-- `Γ` with the lifetimes `βs` made live one after the other
    (Reorg-FreshLifetime). -/
def _root_.BorrowCheck.BC.LftCtx.addLiveList (Γ : LftCtx) : List Lifetime → LftCtx
  | [] => Γ
  | β :: βs => (Γ.addLive β).addLiveList βs

theorem LftCtx.addLiveList_live (Γ : LftCtx) :
    ∀ βs : List Lifetime, (Γ.addLiveList βs).live = Γ.live ∪ βs.toFinset
  | [] => by simp [LftCtx.addLiveList]
  | β :: βs => by
    rw [LftCtx.addLiveList, LftCtx.addLiveList_live]
    ext a
    simp [LftCtx.addLive]

theorem LftCtx.addLiveList_frozen (Γ : LftCtx) :
    ∀ βs : List Lifetime, (Γ.addLiveList βs).frozen = Γ.frozen
  | [] => rfl
  | β :: βs => by
    rw [LftCtx.addLiveList, LftCtx.addLiveList_frozen]
    rfl

theorem LftCtx.addLiveList_constraints (Γ : LftCtx) :
    ∀ βs : List Lifetime, (Γ.addLiveList βs).constraints = Γ.constraints
  | [] => rfl
  | β :: βs => by
    rw [LftCtx.addLiveList, LftCtx.addLiveList_constraints]
    rfl

theorem LftCtx.fresh_of_not_live {Γ : LftCtx} {α : Lifetime} (h : α ∉ Γ.live) : Γ.fresh α :=
  ⟨h, fun hf => h (Γ.frozenLive hf), fun c hc =>
    ⟨fun he => h (he ▸ (Γ.liveValid c hc).1), fun he => h (he ▸ (Γ.liveValid c hc).2)⟩⟩

theorem wpBlock_addLiveList {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} {b : Block}
    {Q : Outcome → Prop} :
    ∀ {Γ : LftCtx} {βs : List Lifetime}, (∀ β ∈ βs, β ∉ Γ.live) → βs.Nodup →
      WPBlock D Δ (Γ.addLiveList βs) Ω b Q → WPBlock D Δ Γ Ω b Q
  | _, [], _, _, h => h
  | Γ, β :: βs, hβs, hnd, h => by
    rw [List.nodup_cons] at hnd
    refine wpBlock_directReorg (DirectReorg.freshLifetime (α := β)
      (LftCtx.fresh_of_not_live (hβs β List.mem_cons_self)) rfl rfl) ?_
    refine wpBlock_addLiveList (fun β' hβ' => ?_) hnd.2 h
    simp only [LftCtx.addLive, Finset.mem_insert, not_or]
    exact ⟨fun he => hnd.1 (he ▸ hβ'), hβs β' (List.mem_cons_of_mem _ hβ')⟩

/-- The lifetime context of the call of `storage_dead`: `Γ` with the revived
    lifetimes `βs` and the fresh `α` live, and `α ≤ s`. -/
def _root_.BorrowCheck.BC.LftCtx.storageDeadCtx (Γ : LftCtx) (βs : List Lifetime) (α s : Lifetime)
    (hs : s ∈ Γ.live) : LftCtx :=
  ((Γ.addLiveList βs).addLive α).addConstraint ⟨α, s⟩ (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (by
      rw [LftCtx.addLiveList_live]
      exact Finset.mem_union_left _ hs))

theorem LftCtx.storageDeadCtx_live {Γ : LftCtx} {βs : List Lifetime} {α s : Lifetime}
    {hs : s ∈ Γ.live} :
    (Γ.storageDeadCtx βs α s hs).live = insert α (Γ.live ∪ βs.toFinset) := by
  simp only [LftCtx.storageDeadCtx, LftCtx.addConstraint, LftCtx.addLive,
    LftCtx.addLiveList_live]

theorem LftCtx.storageDeadCtx_frozen {Γ : LftCtx} {βs : List Lifetime} {α s : Lifetime}
    {hs : s ∈ Γ.live} : (Γ.storageDeadCtx βs α s hs).frozen = Γ.frozen := by
  simp only [LftCtx.storageDeadCtx, LftCtx.addConstraint, LftCtx.addLive,
    LftCtx.addLiveList_frozen]

theorem LftCtx.storageDeadCtx_killSet {Γ : LftCtx} {βs : List Lifetime} {α s : Lifetime}
    {hs : s ∈ Γ.live} (hα : α ∉ Γ.live) (hβs : ∀ β ∈ βs, β ∉ Γ.live) :
    (Γ.storageDeadCtx βs α s hs).killSet (α :: βs).toFinset = Γ := by
  set Γ₂ := Γ.storageDeadCtx βs α s hs with hΓ₂
  have hlive : Γ₂.live = insert α (Γ.live ∪ βs.toFinset) := LftCtx.storageDeadCtx_live
  have hfrozen : Γ₂.frozen = Γ.frozen := LftCtx.storageDeadCtx_frozen
  have hcs : Γ₂.constraints = insert ⟨α, s⟩ Γ.constraints := by
    simp only [hΓ₂, LftCtx.storageDeadCtx, LftCtx.addConstraint, LftCtx.addLive,
      LftCtx.addLiveList_constraints]
  have hA : ∀ γ ∈ (α :: βs).toFinset, γ ∉ Γ.live := by
    intro γ hγ
    rw [List.mem_toFinset, List.mem_cons] at hγ
    rcases hγ with rfl | hγ
    · exact hα
    · exact hβs γ hγ
  have hsub : ∀ β ∈ Γ.live, β ∈ Γ₂.live := by
    intro β hβ
    rw [hlive]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hβ)
  -- a live lifetime of `Γ` is shorter than no killed lifetime
  have hnot : ∀ β ∈ Γ.live, ¬ ∃ γ ∈ (α :: βs).toFinset, LftLe Γ₂ (some β) (some γ) := by
    rintro β hβ ⟨γ, hγ, hle⟩
    refine not_lftLe_of_closed Γ.live hβ (hA γ hγ) (hsub β hβ) (fun c hc _ => ?_) hle
    rw [hcs, Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact hs
    · exact (Γ.liveValid c hc).2
  have hkilled : ∀ γ ∈ (α :: βs).toFinset, ∃ γ' ∈ (α :: βs).toFinset,
      LftLe Γ₂ (some γ) (some γ') := fun γ hγ => ⟨γ, hγ, LftLe.refl⟩
  apply lftCtx_ext
  · ext β
    simp only [LftCtx.killSet, Finset.mem_filter]
    constructor
    · rintro ⟨hβ, hn⟩
      rw [hlive, Finset.mem_insert, Finset.mem_union] at hβ
      rcases hβ with rfl | hβ | hβ
      · exact absurd (hkilled _ (by simp)) hn
      · exact hβ
      · exact absurd (hkilled _ (by simp [List.mem_toFinset.mp hβ])) hn
    · intro hβ
      exact ⟨hsub β hβ, hnot β hβ⟩
  · ext β
    simp only [LftCtx.killSet, Finset.mem_filter, hfrozen]
    constructor
    · exact fun h => h.1
    · exact fun hβ => ⟨hβ, hnot β (Γ.frozenLive hβ)⟩
  · ext c
    simp only [LftCtx.killSet, Finset.mem_filter, hcs, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hc, hn⟩
      · exact absurd ⟨α, by simp, Or.inl (LftLe.refl)⟩ hn
      · exact hc
    · intro hc
      refine ⟨Or.inr hc, ?_⟩
      rintro ⟨γ, hγ, hle | hle⟩
      · exact hnot _ (Γ.liveValid c hc).1 ⟨γ, hγ, hle⟩
      · exact hnot _ (Γ.liveValid c hc).2 ⟨γ, hγ, hle⟩

/-! ### The end of the storage of a local -/

/-- `_xk = &mut x; _uk = f::<αs, τ>(move _xk);` (the end of the storage of `x`,
    `f` being `storage_dead<'static, 'a, T>(x: &'a mut (⊥(T) | ⊥(T))) -> ()
    where 'a <= 'static`) evaluated as: the lifetimes `βs` made live and the
    fresh `α` (Reorg-FreshLifetime), `α ≤ s` (Reorg-AddConstraint), the borrow
    of `x` with loan and borrow lifetime `α` promising `⊥(τ)` (`Eval-Assign`,
    `Rv-MutBorrow`), the call (`Eval-Call`), the end of `α` and `βs`
    (Reorg-EndLifetimes), back to `Γ`, and the removal of the dead loan of `x`
    (Reorg-Subtype). `x`, `_xk` and `_uk` end up with `⊥(τ)`, the moved-out
    borrow and the output of the call; the other bindings, checked by
    `Env.endStableExceptB`, are unchanged. The premises on the call and on the
    previous values of `x`, `_xk` and `_uk` are those of the rules, in the
    lifetime context `Γ₂` of the call. -/
theorem wpBlock_storageDead {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₂ : LftCtx} {Ω : Env}
    {rest : Block} {Q : Outcome → Prop} {x xk uk f : String} {α s : Lifetime}
    {βs αs : List Lifetime} {τ τ_x v_xk v_uk τ_out : Value} {f_d : FunDecl}
    {i j k : Nat}
    (hα : α ∉ Γ.live) (hαβ : α ∉ βs) (hβs : ∀ β ∈ βs, β ∉ Γ.live) (hnd : βs.Nodup)
    (hs : s ∈ Γ.live) (hΓ₂ : Γ.storageDeadCtx βs α s hs = Γ₂)
    (hx : Ω.findVarPos x = some i) (hτ_x : Ω.lookup i = some τ_x)
    (hxk : Ω.findVarPos xk = some j) (hv_xk : Ω.lookup j = some v_xk)
    (huk : Ω.findVarPos uk = some k) (hv_uk : Ω.lookup k = some v_uk)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcompat_x : Compat D (.bot τ) τ_x)
    (hforget_xk : Forgettable D Δ Γ₂ ∅ false v_xk)
    (hcompat_xk : Compat D (.mutBorrow (some (.free α)) (.bot τ) τ_x) v_xk)
    (hmoveable : (Value.mutBorrow (some (.free α)) (.bot τ) τ_x).isMoveable D Δ)
    (hdecl : D.HasFunDecl f f_d)
    (hαs : αs.length = f_d.lifetimes.length)
    (hτs : [τ].length = f_d.typeVars.length)
    (hlive : ∀ a ∈ αs, LftLive Γ₂ a)
    (hτlive : ∀ τ' ∈ [τ], Value.AllLiveLifetimes Γ₂ τ')
    (hτwf : ∀ τ' ∈ [τ], Value.WellFormed D Δ τ')
    (hcs : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe Γ₂ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hmove : ∀ j τ_j, [τ][j]? = some τ_j → f_d.moveClause j = true → τ_j.isMoveable D Δ)
    (hcopy : ∀ j τ_j, [τ][j]? = some τ_j → f_d.copyClause j = true → Copyable D Δ τ_j)
    (hforget : ∀ j τ_j, [τ][j]? = some τ_j → f_d.forgetClause j = true →
      Forgettable D Δ Γ₂ ∅ false τ_j)
    (hargs : List.Forall₂ (fun υ (xτ : String × Value) =>
      Subtype D Δ Γ₂ ∅ υ (Value.substFunDecl f_d αs [τ] xτ.2))
      [.mutBorrow (some (.free α)) (.bot τ) τ_x] f_d.inputs)
    (hout : Value.substFunDecl f_d αs [τ] f_d.output = τ_out)
    (hforget_uk : Forgettable D Δ Γ₂ ∅ false v_uk)
    (hcompat_uk : Compat D τ_out v_uk)
    (hrest : Env.endStableExceptB D Γ [i, j, k] 0 Ω.bindings = true)
    (hout_stable : Value.endStableB D Γ τ_out = true)
    (h : WPBlock D Δ Γ (((Ω.update i (.bot τ)).update j
      (.bot (.mutBorrow (some (.free α)) (.bot τ) τ_x))).update k τ_out) rest Q) :
    WPBlock D Δ Γ Ω (.assign ⟨xk, []⟩ (.mutBorrow ⟨x, []⟩) ::
      .call ⟨uk, []⟩ f αs [τ] [.move ⟨xk, []⟩] :: rest) Q := by
  subst hΓ₂ hout
  have hjk' : k ≠ j := Ne.symm hjk
  have hik' : k ≠ i := Ne.symm hik
  have hij' : j ≠ i := Ne.symm hij
  have hαΓ₂ : α ∈ (Γ.storageDeadCtx βs α s hs).live := by
    rw [LftCtx.storageDeadCtx_live]
    exact Finset.mem_insert_self _ _
  -- Reorg-FreshLifetime (`βs`, `α`), Reorg-AddConstraint (`α ≤ s`)
  refine wpBlock_addLiveList hβs hnd ?_
  refine wpBlock_directReorg (DirectReorg.freshLifetime (α := α)
    (LftCtx.fresh_of_not_live ?_) rfl rfl) ?_
  · rw [LftCtx.addLiveList_live, Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hα, hαβ⟩
  refine wpBlock_directReorg (DirectReorg.addConstraint (α := α) (β := s) ?_ ?_ rfl rfl) ?_
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (by
      rw [LftCtx.addLiveList_live]
      exact Finset.mem_union_left _ hs)
  change WPBlock D Δ (Γ.storageDeadCtx βs α s hs) Ω _ Q
  -- `_xk = &mut x`
  set mb : Value := .mutBorrow (some (.free α)) (.bot τ) τ_x with hmb
  set Ω₁ := Ω.update i (.mutLoan (some (.free α)) (.bot τ)) with hΩ₁
  have hxk₁ : Ω₁.findVarPos xk = some j := by rw [Env.update_findVarPos]; exact hxk
  have hv_xk₁ : Ω₁.lookup j = some v_xk := by rw [Env.update_lookup, hv_xk]; simp [hij']
  refine wpBlock_cons .refl ?_
  refine wpStmt_assign (EvalRv.mutBorrow (α := α) (β := α) (τ_p := .bot τ) rfl
    (envAccess_var hx hτ_x) hcompat_x (.bot rfl) hαΓ₂ LftLe.refl (envWrite_var hτ_x) rfl)
    (envAccess_var hxk₁ hv_xk₁) hforget_xk hcompat_xk (envWrite_var hv_xk₁) ?_
  rw [SeqPost.unit]
  -- `_uk = f::<αs, τ>(move _xk)`
  set Ω₂ := Ω₁.update j mb with hΩ₂
  have hxk₂ : Ω₂.findVarPos xk = some j := by rw [Env.update_findVarPos]; exact hxk₁
  have hv_xk₂ : Ω₂.lookup j = some mb := by rw [Env.update_lookup, hv_xk₁]; simp
  set Ω₃ := Ω₂.update j (.bot mb) with hΩ₃
  have huk₃ : Ω₃.findVarPos uk = some k := by
    rw [Env.update_findVarPos, Env.update_findVarPos, Env.update_findVarPos]; exact huk
  have hv_uk₃ : Ω₃.lookup k = some v_uk := by
    rw [Env.update_lookup, Env.update_lookup, Env.update_lookup, hv_uk]; simp [hjk', hik']
  refine wpBlock_cons .refl ?_
  refine wpStmt_call' hdecl hαs hτs hlive hτlive hτwf hcs hmove hcopy hforget
    (EvalOps.cons (EvalOp.move rfl (envAccess_var hxk₂ hv_xk₂) hmoveable (envWrite_var hv_xk₂))
      (EvalOps.nil rfl))
    hargs (envAccess_var huk₃ hv_uk₃) hforget_uk hcompat_uk (envWrite_var hv_uk₃) ?_
  rw [SeqPost.unit, Env.update_update_same]
  set τ_o := Value.substFunDecl f_d αs [τ] f_d.output with hτ_o
  have hkill := LftCtx.storageDeadCtx_killSet (βs := βs) (s := s) (hs := hs) hα hβs
  have hother : ∀ (n : Nat) p, Ω.bindings[n]? = some p → n ≠ i → n ≠ j → n ≠ k →
      EndStable D Δ Γ p.2 := by
    intro n p hp hni hnj hnk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hp
    have hB := Env.endStableExceptB_sound hrest n hlt (by simp [hni, hnj, hnk])
    rw [heq] at hB
    exact Value.endStableB_sound p.2 hB
  have hτ_oS : EndStable D Δ Γ τ_o := Value.endStableB_sound τ_o hout_stable
  -- Reorg-EndLifetimes: `α` and `βs`
  refine wpBlock_directReorg
    (Ω' := ((Ω.update i (.mutLoan none (.bot τ))).update j (.bot mb)).update k τ_o)
    (DirectReorg.endLifetimes (Alpha := (α :: βs).toFinset) ?_ ?_ ?_ rfl) ?_
  · rw [NoOutliveFrozen, hkill]
    intro a ha
    rw [LftFrozen, LftCtx.storageDeadCtx_frozen] at ha
    exact Γ.frozenLive ha
  · rw [hkill]
    exact fun x τ hp => Env.update3_forall_mem (P := fun v => v.Endable D Δ Γ) hτ_oS.2.1
      (.bot rfl) (.mutLoan (α := some α) rfl (.bot rfl))
      (fun n p hp hni hnj hnk => (hother n p hp hni hnj hnk).2.1) (x, τ) hp
  · rw [hkill]
    exact Env.update3_forall₂ (R := Value.EndLifetimes D Γ) hτ_oS.1
      (.bot rfl rfl .refl)
      (.mutLoanDead (α := some α) rfl rfl (LftDead.mem rfl hα) (.bot rfl rfl .refl))
      (fun n p hp hni hnj hnk => (hother n p hp hni hnj hnk).1)
  rw [hkill]
  -- Reorg-Subtype: the dead loan of `x`
  refine wpBlock_directReorg (DirectReorg.subtype rfl ?_ ?_) h
  · exact EnvSubtype.iff_forall₂.mpr (Env.update3_forall₂ (R := Subtype D Δ Γ ∅) .refl .refl
      (SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) (LftDead.empty rfl) .refl)
      (fun _ _ _ _ _ _ => .refl))
  · exact fun x τ hp => Env.update3_forall_mem (P := Value.AllValidLifetimes Γ) hτ_oS.2.2
      (.bot rfl) (.bot rfl) (fun n p hp hni hnj hnk => (hother n p hp hni hnj hnk).2.2) (x, τ) hp

end BorrowCheck.BC.Tactics

end
