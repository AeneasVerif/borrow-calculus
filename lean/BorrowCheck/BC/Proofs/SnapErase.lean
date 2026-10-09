/-
  BorrowCheck.BC.Proofs.SnapErase — relational shared-loan erasure and its
  pullback along BC subtyping.

  `SnapErasure D Γ F x x'` erases from `x` some shared loans subsumed at the
  local index (starting from `F`), following the index flow of the `Subtype`
  rules: `filterLe` under the current of a mutable borrow, the promise of a
  reserved borrow and the current of a reserved loan; unchanged under box,
  tuple, mutable loan, constructor fields and if-then-else. It never enters the
  `∅`-indexed positions (promises of mutable borrows, futures of reserved
  borrows, shared borrows, bottom), nor the arguments of an ADT. A
  single-constructor ADT may be unfolded (as by Subtype-Adt-Struct), which is
  what makes `adt S [] [SL δ u32] ≤_F adt S [] [u32]` erasable.

  The judgement is non-deterministic and finitely derived: this replaces the
  fuel-indexed canonical erasure of the feasibility prototype, which fails on
  recursive structures.

  The main result is the pullback `Subtype.erasure_pullback`: an erasure of the
  target of a subtyping derivation lifts to an erasure of its source, the two
  erasures being related at the residual index. Its corollary
  `Subtype.rollback_view` is the snapshot-redesign lemma.
-/
module

public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.BC.Proofs.VarianceTransport
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.EndableSubst

@[expose] public section

namespace BorrowCheck.BC

/-- `δ` is subsumed at the index `F`: the side condition of
    Subtype-SharedLoan-Subsumed, as a predicate. -/
def LftSubsumed (Γ : LftCtx) (F : LftSet) (δ : Option Lifetime) : Prop :=
  ∃ γ ∈ F, LftLe Γ δ γ

/-- `A` is covered by `F ∪ G` up to subsumption: every member of `A` lies below
    a member of `F` (erased on both sides) or of `G` (the residual index). -/
def LftCovers (Γ : LftCtx) (A F G : LftSet) : Prop :=
  ∀ a ∈ A, LftSubsumed Γ F a ∨ LftSubsumed Γ G a

/-- Shared-loan erasure `𝒟, Γ ⊢ x ⇝_F x'` (proof-only). -/
inductive SnapErasure (D : DeclCtx) (Γ : LftCtx) : LftSet → Value → Value → Prop where
  | refl : ∀ {F : LftSet} {x : Value}, SnapErasure D Γ F x x
  | tuple : ∀ {F : LftSet} {xs xs' : List Value} (hlen : xs.length = xs'.length),
      (∀ i (hi : i < xs.length), SnapErasure D Γ F xs[i] xs'[i]) →
      SnapErasure D Γ F (.tuple xs) (.tuple xs')
  | mutBorrow : ∀ {F : LftSet} {α : Option Lifetime} {p c c' : Value},
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' →
      SnapErasure D Γ F (.mutBorrow α p c) (.mutBorrow α p c')
  | mutLoan : ∀ {F : LftSet} {α : Option Lifetime} {τ τ' : Value},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.mutLoan α τ) (.mutLoan α τ')
  | shrLoanKeep : ∀ {F : LftSet} {δ : Option Lifetime} {τ τ' : Value},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.shrLoan δ τ) (.shrLoan δ τ')
  | shrLoanDrop : ∀ {F : LftSet} {δ : Option Lifetime} {τ τ' : Value},
      LftSubsumed Γ F δ →
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.shrLoan δ τ) τ'
  | resBorrow : ∀ {F : LftSet} {α β : Option Lifetime} {p p' f : Value},
      SnapErasure D Γ (LftSet.filterLe Γ β F) p p' →
      SnapErasure D Γ F (.resBorrow α p β f) (.resBorrow α p' β f)
  | resLoan : ∀ {F : LftSet} {α β : Option Lifetime} {p c c' f f' : Value},
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' →
      SnapErasure D Γ F f f' →
      SnapErasure D Γ F (.resLoan α p c β f) (.resLoan α p c' β f')
  | box : ∀ {F : LftSet} {τ τ' : Value},
      SnapErasure D Γ F τ τ' →
      SnapErasure D Γ F (.box τ) (.box τ')
  | unfold : ∀ {F : LftSet} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs υs : List Value},
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      αs.length = T_d.lifetimes.length →
      (hlen : (T_d.fieldTypes 0 αs τs).length = υs.length) →
      (∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SnapErasure D Γ F (T_d.fieldTypes 0 αs τs)[k] υs[k]) →
      SnapErasure D Γ F (.adt T αs τs) (.cons T 0 τs υs)
  | cons : ∀ {F : LftSet} {T : String} {n : Nat} {τs υs υs' : List Value}
      (hlen : υs.length = υs'.length),
      (∀ k (hk : k < υs.length), SnapErasure D Γ F υs[k] υs'[k]) →
      SnapErasure D Γ F (.cons T n τs υs) (.cons T n τs υs')
  | ifThenElse : ∀ {F : LftSet} {s : SymbolId} {τ₀ τ₁ τ₀' τ₁' : Value},
      SnapErasure D Γ F τ₀ τ₀' →
      SnapErasure D Γ F τ₁ τ₁' →
      SnapErasure D Γ F (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ₀' τ₁')

namespace SnapErasure

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **Soundness**: an erasure is a subtyping at the erased index. -/
theorem sound {Γ : LftCtx} {F : LftSet} {x x' : Value} (h : SnapErasure D Γ F x x') :
    Subtype D Δ Γ F x x' := by
  induction h with
  | refl => exact .refl rfl
  | tuple hlen _ ih => exact .tuple rfl rfl hlen ih
  | mutBorrow _ ih => exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) ih
  | mutLoan _ ih => exact .mutLoan rfl rfl (.refl rfl) ih
  | shrLoanKeep _ ih =>
      exact .shrLoan rfl rfl (.refl rfl) (ih.mono_alpha (Finset.subset_insert _ _))
  | shrLoanDrop hs _ ih =>
      obtain ⟨γ, hγ, hle⟩ := hs
      exact .shrLoanSubsumed rfl rfl hγ hle ih
  | resBorrow _ ih => exact .resBorrow rfl rfl (.refl rfl) (.refl rfl) ih (.refl rfl)
  | resLoan _ _ ihc ihf =>
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) ihc ihf
  | box _ ih => exact .box rfl rfl ih
  | unfold hd hone hlenα hlen _ ih =>
      exact .adtStruct rfl rfl hd hlenα hone rfl (fun _ _ => .refl rfl) rfl hlen ih
  | cons hlen _ ih => exact .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen ih
  | ifThenElse _ _ ih₀ ih₁ => exact .ifThenElse rfl rfl ih₀ ih₁

/-- An erasure is below the erased value, at any context and index. -/
theorem le {Γ : LftCtx} {F : LftSet} {x x' : Value} (h : SnapErasure D Γ F x x') :
    ∀ (Γ' : LftCtx) (G : LftSet), Subtype D Δ Γ' G x' x := by
  induction h with
  | refl => exact fun _ _ => .refl rfl
  | tuple hlen _ ih =>
      exact fun Γ' G => .tuple rfl rfl hlen.symm (fun i hi => ih i (by omega) Γ' G)
  | mutBorrow _ ih =>
      exact fun Γ' G => .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih Γ' _)
  | mutLoan _ ih => exact fun Γ' G => .mutLoan rfl rfl (.refl rfl) (ih Γ' G)
  | shrLoanKeep _ ih => exact fun Γ' G => .shrLoan rfl rfl (.refl rfl) (ih Γ' _)
  | shrLoanDrop _ _ ih => exact fun Γ' G => .shrLoanRight rfl rfl (ih Γ' _)
  | resBorrow _ ih =>
      exact fun Γ' G => .resBorrow rfl rfl (.refl rfl) (.refl rfl) (ih Γ' _) (.refl rfl)
  | resLoan _ _ ihc ihf =>
      exact fun Γ' G =>
        .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (ihc Γ' _) (ihf Γ' G)
  | box _ ih => exact fun Γ' G => .box rfl rfl (ih Γ' G)
  | unfold hd hone hlenα hlen _ ih =>
      exact fun Γ' G => .consAdt rfl rfl hd hlenα rfl (fun _ _ => .refl rfl)
        (by omega) rfl hlen.symm (fun k hk => ih k (by omega) Γ' G)
  | cons hlen _ ih =>
      exact fun Γ' G => .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen.symm
        (fun k hk => ih k (by omega) Γ' G)
  | ifThenElse _ _ ih₀ ih₁ => exact fun Γ' G => .ifThenElse rfl rfl (ih₀ Γ' G) (ih₁ Γ' G)

/-- An erasure is a shared subtype of the erased value, at any context. -/
theorem shared {Γ : LftCtx} {F : LftSet} {x x' : Value} (h : SnapErasure D Γ F x x') :
    ∀ Γ' : LftCtx, SharedSubtype D Δ Γ' x' x := by
  induction h with
  | refl => exact fun _ => .refl rfl
  | tuple hlen _ ih =>
      exact fun Γ' => .tuple rfl rfl hlen.symm (fun i hi => ih i (by omega) Γ')
  | mutBorrow _ ih =>
      exact fun Γ' => .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (ih Γ')
  | mutLoan _ ih => exact fun Γ' => .mutLoan rfl rfl (.refl rfl) (ih Γ')
  | shrLoanKeep _ ih => exact fun Γ' => .shrLoan rfl rfl (ih Γ')
  | shrLoanDrop _ _ ih => exact fun Γ' => .shrLoanRight rfl rfl (ih Γ')
  | resBorrow _ ih =>
      exact fun Γ' => .resBorrow rfl rfl (.refl rfl) (.refl rfl) (ih Γ') (.refl rfl)
  | resLoan _ _ ihc ihf =>
      exact fun Γ' => .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (ihc Γ') (ihf Γ')
  | box _ ih => exact fun Γ' => .box rfl rfl (ih Γ')
  | unfold hd hone hlenα hlen _ ih =>
      exact fun Γ' => .consAdt rfl rfl hd hlenα rfl (fun _ _ => .refl rfl)
        (by omega) rfl hlen.symm (fun k hk => ih k (by omega) Γ')
  | cons hlen _ ih =>
      exact fun Γ' => .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen.symm
        (fun k hk => ih k (by omega) Γ')
  | ifThenElse _ _ ih₀ ih₁ => exact fun Γ' => .ifThenElse rfl rfl (ih₀ Γ') (ih₁ Γ')

/-- An erasure of a well-formed value is compatible with it. -/
theorem compat (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hx : x.WellFormed D Δ) : Compat D x x' :=
  (h.sound (Δ := Δ)).toCompat hD hx

/-- An erasure of a well-formed value is well formed. -/
theorem wellFormed (hD : D.WellFormed) {Γ : LftCtx} {F : LftSet} {x x' : Value}
    (h : SnapErasure D Γ F x x') (hx : x.WellFormed D Δ) : x'.WellFormed D Δ :=
  ((h.sound (Δ := Δ)).wellFormed_iff hD).mp hx


/-! ### Index helpers -/

/-- A finite family of existentials yields a list of witnesses. -/
theorem exists_list {n : Nat} {P : Nat → Value → Prop} (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List Value, ys.length = n ∧ ∀ i (hi : i < ys.length), P i ys[i] := by
  refine ⟨List.ofFn (fun i : Fin n => Classical.choose (h i i.2)), by simp, ?_⟩
  intro i hi
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i (by simpa using hi))

/-- Filtering below a longer lifetime preserves subsumption. -/
theorem filterLe_subsumed {Γ : LftCtx} {μ₁ μ₂ : Option Lifetime} {F₁ F₂ : LftSet}
    (hμ : LftLe Γ μ₁ μ₂) (h : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) :
    ∀ a ∈ LftSet.filterLe Γ μ₁ F₁, LftSubsumed Γ (LftSet.filterLe Γ μ₂ F₂) a := by
  intro a ha
  obtain ⟨hv, hle, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
  obtain ⟨c, hc, hbc⟩ := h b hb
  exact ⟨a, LftSet.mem_filterLe.mpr ⟨hv, .trans hle hμ, c, hc, .trans hab hbc⟩, .refl rfl⟩

theorem subsumed_self {Γ : LftCtx} {F : LftSet} : ∀ a ∈ F, LftSubsumed Γ F a :=
  fun a ha => ⟨a, ha, .refl rfl⟩

end SnapErasure

theorem LftCovers.filterLe {Γ : LftCtx} {A F G : LftSet} (μ : Option Lifetime)
    (h : LftCovers Γ A F G) :
    LftCovers Γ (LftSet.filterLe Γ μ A) (LftSet.filterLe Γ μ F)
      (LftSet.filterLe Γ μ G) := by
  intro a ha
  obtain ⟨hv, hle, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
  rcases h b hb with ⟨c, hc, hbc⟩ | ⟨c, hc, hbc⟩
  · exact Or.inl ⟨a, LftSet.mem_filterLe.mpr ⟨hv, hle, c, hc, .trans hab hbc⟩, .refl rfl⟩
  · exact Or.inr ⟨a, LftSet.mem_filterLe.mpr ⟨hv, hle, c, hc, .trans hab hbc⟩, .refl rfl⟩

theorem LftCovers.insert_keep {Γ : LftCtx} {A F G : LftSet} (β : Option Lifetime)
    (h : LftCovers Γ A F G) : LftCovers Γ (insert β A) F (insert β G) := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Or.inr ⟨a, Finset.mem_insert_self _ _, .refl rfl⟩
  · rcases h a ha with hF | ⟨c, hc, hac⟩
    · exact Or.inl hF
    · exact Or.inr ⟨c, Finset.mem_insert_of_mem hc, hac⟩

theorem LftCovers.insert_drop {Γ : LftCtx} {A F G : LftSet} {β : Option Lifetime}
    (hβ : LftSubsumed Γ F β) (h : LftCovers Γ A F G) : LftCovers Γ (insert β A) F G := by
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact Or.inl hβ
  · exact h a ha

theorem LftCovers.empty {Γ : LftCtx} {F G : LftSet} : LftCovers Γ ∅ F G := by
  intro a ha
  simp at ha

theorem LftCovers.kill {Γ : LftCtx} {A F G : LftSet} (α : Option Lifetime)
    (h : LftCovers Γ A F G) : LftCovers (Γ.kill α) A F G := by
  intro a ha
  rcases h a ha with ⟨c, hc, hac⟩ | ⟨c, hc, hac⟩
  · exact Or.inl ⟨c, hc, hac.kill_mono α⟩
  · exact Or.inr ⟨c, hc, hac.kill_mono α⟩

theorem LftLe.kill_live_inv {Γ : LftCtx} {α a b : Option Lifetime}
    (h : LftLe (Γ.kill α) a b) (hlive : LftLiveNonempty (Γ.kill α) a) : LftLe Γ a b := by
  cases α with
  | none => exact h
  | some α => exact h.killSet_live_inv hlive

theorem LftLiveNonempty.of_kill {Γ : LftCtx} {α a : Option Lifetime}
    (h : LftLiveNonempty (Γ.kill α) a) : LftLiveNonempty Γ a := by
  cases a with
  | none => exact h.elim
  | some a =>
      cases α with
      | none => exact h
      | some α => exact (LftLive.kill_some_iff.mp h).1

namespace SnapErasure

variable {D : DeclCtx} {Δ : TyVarCtx}

/-! ### Monotonicity in the erased index -/

/-- Erasing at `F₁` is erasing at any `F₂` subsuming `F₁`, with the same result. -/
theorem mono {Γ : LftCtx} {F₁ : LftSet} {x y : Value} (h : SnapErasure D Γ F₁ x y) :
    ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ F₂ a) → SnapErasure D Γ F₂ x y := by
  induction h with
  | refl => exact fun _ => .refl
  | tuple hlen _ ih => exact fun hF => .tuple hlen (fun i hi => ih i hi hF)
  | mutBorrow _ ih => exact fun hF => .mutBorrow (ih (filterLe_subsumed (.refl rfl) hF))
  | mutLoan _ ih => exact fun hF => .mutLoan (ih hF)
  | shrLoanKeep _ ih => exact fun hF => .shrLoanKeep (ih hF)
  | shrLoanDrop hs _ ih =>
      intro F₂ hF
      obtain ⟨γ, hγ, hle⟩ := hs
      obtain ⟨c, hc, hγc⟩ := hF γ hγ
      exact .shrLoanDrop ⟨c, hc, .trans hle hγc⟩ (ih hF)
  | resBorrow _ ih => exact fun hF => .resBorrow (ih (filterLe_subsumed (.refl rfl) hF))
  | resLoan _ _ ihc ihf =>
      exact fun hF => .resLoan (ihc (filterLe_subsumed (.refl rfl) hF)) (ihf hF)
  | box _ ih => exact fun hF => .box (ih hF)
  | unfold hd hone hlenα hlen _ ih =>
      exact fun hF => .unfold hd hone hlenα hlen (fun k hk => ih k hk hF)
  | cons hlen _ ih => exact fun hF => .cons hlen (fun k hk => ih k hk hF)
  | ifThenElse _ _ ih₀ ih₁ => exact fun hF => .ifThenElse (ih₀ hF) (ih₁ hF)

/-- Lifting an erasure below a shorter lifetime to a longer one. -/
theorem lift {Γ : LftCtx} {F : LftSet} {μ₁ μ₂ : Option Lifetime} {x y : Value}
    (hμ : LftLe Γ μ₁ μ₂) (h : SnapErasure D Γ (LftSet.filterLe Γ μ₁ F) x y) :
    SnapErasure D Γ (LftSet.filterLe Γ μ₂ F) x y :=
  h.mono (filterLe_subsumed hμ subsumed_self)

/-- Enlarging the erased index. -/
theorem union_left {Γ : LftCtx} {F G : LftSet} {x y : Value} (h : SnapErasure D Γ F x y) :
    SnapErasure D Γ (F ∪ G) x y :=
  h.mono fun a ha => ⟨a, Finset.mem_union_left _ ha, .refl rfl⟩

/-- Enlarging the erased index. -/
theorem union_right {Γ : LftCtx} {F G : LftSet} {x y : Value} (h : SnapErasure D Γ G x y) :
    SnapErasure D Γ (F ∪ G) x y :=
  h.mono fun a ha => ⟨a, Finset.mem_union_right _ ha, .refl rfl⟩

private theorem filterLe_union {Γ : LftCtx} {μ : Option Lifetime} {F G : LftSet} {x y : Value}
    (h : SnapErasure D Γ (LftSet.filterLe Γ μ F ∪ LftSet.filterLe Γ μ G) x y) :
    SnapErasure D Γ (LftSet.filterLe Γ μ (F ∪ G)) x y := by
  refine h.mono fun a ha => ⟨a, ?_, .refl rfl⟩
  rcases Finset.mem_union.mp ha with ha | ha
  · exact LftSet.filterLe_mono Finset.subset_union_left ha
  · exact LftSet.filterLe_mono Finset.subset_union_right ha

/-- Two successive erasures compose into one erasure at the union index. -/
theorem trans {Γ : LftCtx} {F : LftSet} {x y : Value} (h₁ : SnapErasure D Γ F x y) :
    ∀ {G : LftSet} {z : Value}, SnapErasure D Γ G y z → SnapErasure D Γ (F ∪ G) x z := by
  induction h₁ with
  | refl => exact fun h₂ => h₂.union_right
  | tuple hlen _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .tuple hlen fun i hi => ih i hi .refl
      | tuple hlen₂ h₂ =>
          exact .tuple (hlen.trans hlen₂) fun i hi => ih i hi (h₂ i (by omega))
  | mutBorrow _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .mutBorrow (filterLe_union (ih .refl))
      | mutBorrow h₂ => exact .mutBorrow (filterLe_union (ih h₂))
  | mutLoan _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .mutLoan (ih .refl)
      | mutLoan h₂ => exact .mutLoan (ih h₂)
  | shrLoanKeep _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .shrLoanKeep (ih .refl)
      | shrLoanKeep h₂ => exact .shrLoanKeep (ih h₂)
      | shrLoanDrop hs h₂ =>
          obtain ⟨γ, hγ, hle⟩ := hs
          exact .shrLoanDrop ⟨γ, Finset.mem_union_right _ hγ, hle⟩ (ih h₂)
  | shrLoanDrop hs _ ih =>
      intro G z h₂
      obtain ⟨γ, hγ, hle⟩ := hs
      exact .shrLoanDrop ⟨γ, Finset.mem_union_left _ hγ, hle⟩ (ih h₂)
  | resBorrow _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .resBorrow (filterLe_union (ih .refl))
      | resBorrow h₂ => exact .resBorrow (filterLe_union (ih h₂))
  | resLoan _ _ ihc ihf =>
      intro G z h₂
      cases h₂ with
      | refl => exact .resLoan (filterLe_union (ihc .refl)) (ihf .refl)
      | resLoan hc₂ hf₂ => exact .resLoan (filterLe_union (ihc hc₂)) (ihf hf₂)
  | box _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .box (ih .refl)
      | box h₂ => exact .box (ih h₂)
  | unfold hd hone hlenα hlen _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .unfold hd hone hlenα hlen fun k hk => ih k hk .refl
      | cons hlen₂ h₂ =>
          exact .unfold hd hone hlenα (hlen.trans hlen₂) fun k hk => ih k hk (h₂ k (by omega))
  | cons hlen _ ih =>
      intro G z h₂
      cases h₂ with
      | refl => exact .cons hlen fun k hk => ih k hk .refl
      | cons hlen₂ h₂ => exact .cons (hlen.trans hlen₂) fun k hk => ih k hk (h₂ k (by omega))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro G z h₂
      cases h₂ with
      | refl => exact .ifThenElse (ih₀ .refl) (ih₁ .refl)
      | ifThenElse h₀ h₁ => exact .ifThenElse (ih₀ h₀) (ih₁ h₁)

/-! ### Inversion on the head of the erased value -/

theorem inv_lit {Γ : LftCtx} {F : LftSet} {t : Literal.Ty} {y : Value}
    (h : SnapErasure D Γ F (.lit t) y) : y = .lit t := by
  cases h with
  | refl => rfl

theorem inv_fnPtr {Γ : LftCtx} {F : LftSet} {τs : List Value} {τ y : Value}
    (h : SnapErasure D Γ F (.fnPtr τs τ) y) : y = .fnPtr τs τ := by
  cases h with
  | refl => rfl

theorem inv_symbolic {Γ : LftCtx} {F : LftSet} {s : SymbolId} {t : Literal.Ty} {y : Value}
    (h : SnapErasure D Γ F (.symbolic s t) y) : y = .symbolic s t := by
  cases h with
  | refl => rfl

theorem inv_shrBorrow {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {τ y : Value}
    (h : SnapErasure D Γ F (.shrBorrow α τ) y) : y = .shrBorrow α τ := by
  cases h with
  | refl => rfl

theorem inv_bot {Γ : LftCtx} {F : LftSet} {τ y : Value}
    (h : SnapErasure D Γ F (.bot τ) y) : y = .bot τ := by
  cases h with
  | refl => rfl

theorem inv_mutBorrow {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {p c y : Value}
    (h : SnapErasure D Γ F (.mutBorrow α p c) y) :
    ∃ c', y = .mutBorrow α p c' ∧ SnapErasure D Γ (LftSet.filterLe Γ α F) c c' := by
  cases h with
  | refl => exact ⟨c, rfl, .refl⟩
  | mutBorrow h => exact ⟨_, rfl, h⟩

theorem inv_mutLoan {Γ : LftCtx} {F : LftSet} {α : Option Lifetime} {τ y : Value}
    (h : SnapErasure D Γ F (.mutLoan α τ) y) :
    ∃ τ', y = .mutLoan α τ' ∧ SnapErasure D Γ F τ τ' := by
  cases h with
  | refl => exact ⟨τ, rfl, .refl⟩
  | mutLoan h => exact ⟨_, rfl, h⟩

theorem inv_box {Γ : LftCtx} {F : LftSet} {τ y : Value}
    (h : SnapErasure D Γ F (.box τ) y) : ∃ τ', y = .box τ' ∧ SnapErasure D Γ F τ τ' := by
  cases h with
  | refl => exact ⟨τ, rfl, .refl⟩
  | box h => exact ⟨_, rfl, h⟩

theorem inv_shrLoan {Γ : LftCtx} {F : LftSet} {δ : Option Lifetime} {τ y : Value}
    (h : SnapErasure D Γ F (.shrLoan δ τ) y) :
    (∃ τ', y = .shrLoan δ τ' ∧ SnapErasure D Γ F τ τ') ∨
      (LftSubsumed Γ F δ ∧ SnapErasure D Γ F τ y) := by
  cases h with
  | refl => exact Or.inl ⟨τ, rfl, .refl⟩
  | shrLoanKeep h => exact Or.inl ⟨_, rfl, h⟩
  | shrLoanDrop hs h => exact Or.inr ⟨hs, h⟩

theorem inv_resBorrow {Γ : LftCtx} {F : LftSet} {α β : Option Lifetime} {p f y : Value}
    (h : SnapErasure D Γ F (.resBorrow α p β f) y) :
    ∃ p', y = .resBorrow α p' β f ∧ SnapErasure D Γ (LftSet.filterLe Γ β F) p p' := by
  cases h with
  | refl => exact ⟨p, rfl, .refl⟩
  | resBorrow h => exact ⟨_, rfl, h⟩

theorem inv_resLoan {Γ : LftCtx} {F : LftSet} {α β : Option Lifetime} {p c f y : Value}
    (h : SnapErasure D Γ F (.resLoan α p c β f) y) :
    ∃ c' f', y = .resLoan α p c' β f' ∧
      SnapErasure D Γ (LftSet.filterLe Γ α F) c c' ∧ SnapErasure D Γ F f f' := by
  cases h with
  | refl => exact ⟨c, f, rfl, .refl, .refl⟩
  | resLoan hc hf => exact ⟨_, _, rfl, hc, hf⟩

theorem inv_ifThenElse {Γ : LftCtx} {F : LftSet} {s : SymbolId} {τ₀ τ₁ y : Value}
    (h : SnapErasure D Γ F (.ifThenElse s τ₀ τ₁) y) :
    ∃ τ₀' τ₁', y = .ifThenElse s τ₀' τ₁' ∧
      SnapErasure D Γ F τ₀ τ₀' ∧ SnapErasure D Γ F τ₁ τ₁' := by
  cases h with
  | refl => exact ⟨τ₀, τ₁, rfl, .refl, .refl⟩
  | ifThenElse h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

theorem inv_tuple {Γ : LftCtx} {F : LftSet} {xs : List Value} {y : Value}
    (h : SnapErasure D Γ F (.tuple xs) y) :
    ∃ xs', y = .tuple xs' ∧ ∃ hlen : xs.length = xs'.length,
      ∀ i (hi : i < xs.length), SnapErasure D Γ F xs[i] xs'[i] := by
  cases h with
  | refl => exact ⟨xs, rfl, rfl, fun _ _ => .refl⟩
  | tuple hlen h => exact ⟨_, rfl, hlen, h⟩

theorem inv_cons {Γ : LftCtx} {F : LftSet} {T : String} {n : Nat} {τs υs : List Value}
    {y : Value} (h : SnapErasure D Γ F (.cons T n τs υs) y) :
    ∃ υs', y = .cons T n τs υs' ∧ ∃ hlen : υs.length = υs'.length,
      ∀ k (hk : k < υs.length), SnapErasure D Γ F υs[k] υs'[k] := by
  cases h with
  | refl => exact ⟨υs, rfl, rfl, fun _ _ => .refl⟩
  | cons hlen h => exact ⟨_, rfl, hlen, h⟩

theorem inv_adt {Γ : LftCtx} {F : LftSet} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} {y : Value} (h : SnapErasure D Γ F (.adt T αs τs) y) :
    y = .adt T αs τs ∨
      ∃ T_d υs, D.HasTypeDecl T T_d ∧ T_d.constructors.length = 1 ∧
        αs.length = T_d.lifetimes.length ∧ y = .cons T 0 τs υs ∧
        ∃ hlen : (T_d.fieldTypes 0 αs τs).length = υs.length,
          ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
            SnapErasure D Γ F (T_d.fieldTypes 0 αs τs)[k] υs[k] := by
  cases h with
  | refl => exact Or.inl rfl
  | unfold hd hone hlenα hlen h => exact Or.inr ⟨_, _, hd, hone, hlenα, rfl, hlen, h⟩

/-! ### Transfer across a change of lifetime context -/

/-- **Re-erasure.** An erasure in `Γ₁` is matched by an erasure in `Γ₂` that keeps
    every shared loan whose lifetime is dead in `Γ'`; at `Γ'` the latter is below
    the former. -/
theorem transfer {Γ₁ Γ₂ Γ' : LftCtx}
    (hle : ∀ {a b : Option Lifetime}, LftLe Γ₁ a b → ¬ LftDead Γ' a → LftLe Γ₂ a b)
    (hdead : ∀ {a b : Option Lifetime}, LftLe Γ₁ a b → LftDead Γ' b → LftDead Γ' a)
    (hlive : ∀ {a : Option Lifetime}, ¬ LftDead Γ' a → LftLiveNonempty Γ₂ a)
    {F₁ : LftSet} {x y : Value} (h : SnapErasure D Γ₁ F₁ x y) :
    ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ₂ F₂ a ∨ LftDead Γ' a) →
      ∃ y', SnapErasure D Γ₂ F₂ x y' ∧ ∀ G, Subtype D Δ Γ' G y' y := by
  have hfl : ∀ {μ : Option Lifetime} {F₁ F₂ : LftSet},
      (∀ a ∈ F₁, LftSubsumed Γ₂ F₂ a ∨ LftDead Γ' a) →
      ∀ a ∈ LftSet.filterLe Γ₁ μ F₁,
        LftSubsumed Γ₂ (LftSet.filterLe Γ₂ μ F₂) a ∨ LftDead Γ' a := by
    intro μ F₁ F₂ hF a ha
    obtain ⟨_, hμ, b, hb, hab⟩ := LftSet.mem_filterLe.mp ha
    by_cases hda : LftDead Γ' a
    · exact Or.inr hda
    · rcases hF b hb with ⟨c, hc, hbc⟩ | hdb
      · exact Or.inl ⟨a, LftSet.mem_filterLe.mpr ⟨hlive hda, hle hμ hda, c, hc,
          .trans (hle hab hda) hbc⟩, .refl rfl⟩
      · exact (hda (hdead hab hdb)).elim
  induction h with
  | refl => exact fun _ => ⟨_, .refl, fun _ => .refl rfl⟩
  | @tuple F xs xs' hlen _ ih =>
      intro F₂ hF
      obtain ⟨ys, hys, hP⟩ := exists_list (n := xs.length)
        (P := fun i y => ∀ hi : i < xs.length, SnapErasure D Γ₂ F₂ xs[i] y ∧
          ∀ G, Subtype D Δ Γ' G y (xs'[i]'(by omega)))
        (fun i hi => by
          obtain ⟨y, hy, hs⟩ := ih i hi hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.tuple ys, .tuple hys.symm (fun i hi => (hP i (by omega) hi).1),
        fun G => .tuple rfl rfl (by omega) (fun i hi => (hP i hi (by omega)).2 G)⟩
  | mutBorrow _ ih =>
      intro F₂ hF
      obtain ⟨c, hc, hs⟩ := ih (hfl hF)
      exact ⟨_, .mutBorrow hc, fun G => .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (hs _)⟩
  | mutLoan _ ih =>
      intro F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih hF
      exact ⟨_, .mutLoan hτ, fun G => .mutLoan rfl rfl (.refl rfl) (hs G)⟩
  | shrLoanKeep _ ih =>
      intro F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih hF
      exact ⟨_, .shrLoanKeep hτ, fun G => .shrLoan rfl rfl (.refl rfl) (hs _)⟩
  | @shrLoanDrop F δ τ τ' hδ _ ih =>
      intro F₂ hF
      obtain ⟨τ₂, hτ, hs⟩ := ih hF
      by_cases hd : LftDead Γ' δ
      · exact ⟨_, .shrLoanKeep hτ, fun G => .shrLoanDeadLeft rfl rfl hd (hs G)⟩
      · obtain ⟨γ, hγ, hδγ⟩ := hδ
        rcases hF γ hγ with ⟨c, hc, hγc⟩ | hdγ
        · exact ⟨τ₂, .shrLoanDrop ⟨c, hc, .trans (hle hδγ hd) hγc⟩ hτ, hs⟩
        · exact (hd (hdead hδγ hdγ)).elim
  | resBorrow _ ih =>
      intro F₂ hF
      obtain ⟨p, hp, hs⟩ := ih (hfl hF)
      exact ⟨_, .resBorrow hp,
        fun G => .resBorrow rfl rfl (.refl rfl) (.refl rfl) (hs _) (.refl rfl)⟩
  | resLoan _ _ ihc ihf =>
      intro F₂ hF
      obtain ⟨c, hc, hsc⟩ := ihc (hfl hF)
      obtain ⟨f, hf, hsf⟩ := ihf hF
      exact ⟨_, .resLoan hc hf,
        fun G => .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (hsc _) (hsf G)⟩
  | box _ ih =>
      intro F₂ hF
      obtain ⟨τ, hτ, hs⟩ := ih hF
      exact ⟨_, .box hτ, fun G => .box rfl rfl (hs G)⟩
  | @unfold F T T_d αs τs υs hd hone hlenα hlen _ ih =>
      intro F₂ hF
      obtain ⟨ys, hys, hP⟩ := exists_list (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D Γ₂ F₂ (T_d.fieldTypes 0 αs τs)[k] y ∧
          ∀ G, Subtype D Δ Γ' G y (υs[k]'(by omega)))
        (fun k hk => by
          obtain ⟨y, hy, hs⟩ := ih k hk hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.cons T 0 τs ys,
        .unfold hd hone hlenα hys.symm (fun k hk => (hP k (by omega) hk).1),
        fun G => .cons rfl rfl rfl (fun _ _ => .refl rfl) (by omega)
          (fun k hk => (hP k hk (by omega)).2 G)⟩
  | @cons F T n τs υs υs' hlen _ ih =>
      intro F₂ hF
      obtain ⟨ys, hys, hP⟩ := exists_list (n := υs.length)
        (P := fun k y => ∀ hk : k < υs.length, SnapErasure D Γ₂ F₂ υs[k] y ∧
          ∀ G, Subtype D Δ Γ' G y (υs'[k]'(by omega)))
        (fun k hk => by
          obtain ⟨y, hy, hs⟩ := ih k hk hF
          exact ⟨y, fun _ => ⟨hy, hs⟩⟩)
      exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hP k (by omega) hk).1),
        fun G => .cons rfl rfl rfl (fun _ _ => .refl rfl) (by omega)
          (fun k hk => (hP k hk (by omega)).2 G)⟩
  | ifThenElse _ _ ih₀ ih₁ =>
      intro F₂ hF
      obtain ⟨τ₀, h₀, hs₀⟩ := ih₀ hF
      obtain ⟨τ₁, h₁, hs₁⟩ := ih₁ hF
      exact ⟨_, .ifThenElse h₀ h₁, fun G => .ifThenElse rfl rfl (hs₀ G) (hs₁ G)⟩

/-- Re-erasure into a killed context. -/
theorem transfer_kill {Γ : LftCtx} (α : Option Lifetime) {F : LftSet} {x y : Value}
    (h : SnapErasure D Γ F x y) :
    ∃ y', SnapErasure D (Γ.kill α) F x y' ∧ ∀ G, Subtype D Δ (Γ.kill α) G y' y :=
  h.transfer (fun hab _ => hab.kill_mono α) (fun hab hdb => hdb.leDead (hab.kill_mono α))
    LftLiveNonempty.of_not_dead (fun a ha => Or.inl (subsumed_self a ha))

/-- Re-erasure out of a killed context. -/
theorem transfer_unkill {Γ : LftCtx} (α : Option Lifetime) {F : LftSet} {x y : Value}
    (h : SnapErasure D (Γ.kill α) F x y) :
    ∃ y', SnapErasure D Γ F x y' ∧ ∀ G, Subtype D Δ (Γ.kill α) G y' y :=
  h.transfer (fun hab hd => hab.kill_live_inv (LftLiveNonempty.of_not_dead hd))
    (fun hab hdb => hdb.leDead hab) (fun hd => (LftLiveNonempty.of_not_dead hd).of_kill)
    (fun a ha => Or.inl (subsumed_self a ha))

end SnapErasure

/-! ### Forgettable values erase to forgettable values -/

/-- **FT.** A value forgettable at `A` erases, at `F`, to a value forgettable at the
    residual `G`, when `A` is covered by `F ∪ G`. -/
theorem Forgettable.snapErasure {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {A : LftSet}
    {ins : Bool} {x : Value} (h : Forgettable D Δ Γ A ins x) {F G : LftSet}
    (hc : LftCovers Γ A F G) :
    ∃ x', SnapErasure D Γ F x x' ∧ Forgettable D Δ Γ G ins x' := by
  refine Forgettable.recSub
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ A ins x _ => ∀ F G : LftSet, LftCovers Γ A F G →
      ∃ x', SnapErasure D Γ F x x' ∧ Forgettable D Δ Γ G ins x')
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h F G hc
  case refl => intros; trivial
  case transRule => intros; trivial
  case literalValue => intros; trivial
  case mutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case shrLoan => intros; trivial
  case resBorrow => intros; trivial
  case resBorrowActivate => intros; trivial
  case resBorrowRight => intros; trivial
  case resLoan => intros; trivial
  case resLoanActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fVar =>
      intros; rename_i hv hcon F G _
      exact ⟨_, .refl, .var hv hcon⟩
  case fBox =>
      intros; rename_i hv hf _ F G _
      exact ⟨_, .refl, .box hv hf.change_alpha_inside⟩
  case fTuple =>
      intros; rename_i τs hv _ ih F G hc
      subst hv
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := τs.length)
        (P := fun i y => ∀ hi : i < τs.length, SnapErasure D _ F τs[i] y ∧
          Forgettable D Δ _ G _ y)
        (fun i hi => by
          obtain ⟨y, hy, hf⟩ := ih i hi F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      exact ⟨.tuple ys, .tuple hys.symm (fun i hi => (hP i (by omega) hi).1),
        .tuple rfl (fun i hi => (hP i hi (by omega)).2)⟩
  case fLit =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .lit hv⟩
  case fMutBorrow =>
      intros; rename_i hv hsub hinner _ _ F G _
      exact ⟨_, .refl, .mutBorrow hv hsub hinner⟩
  case fShrBorrow =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .shrBorrow hv⟩
  case fMutLoan =>
      intros; rename_i hv _ hallow ih F G hc
      subst hv
      obtain ⟨τ', hτ, hf⟩ := ih F G hc
      exact ⟨_, .mutLoan hτ, .mutLoan rfl hf hallow⟩
  case fShrLoan =>
      intros; rename_i hv _ hallow ih F G hc
      subst hv
      obtain ⟨τ', hτ, hf⟩ := ih F G hc
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hf (Or.inl hins)⟩
      · exact ⟨_, .shrLoanKeep hτ, .shrLoan rfl hf (Or.inr (Or.inl hdead))⟩
      · rcases hc γ hγ with ⟨c, hc', hγc⟩ | ⟨c, hc', hγc⟩
        · exact ⟨τ', .shrLoanDrop ⟨c, hc', .trans hle hγc⟩ hτ, hf⟩
        · exact ⟨_, .shrLoanKeep hτ,
            .shrLoan rfl hf (Or.inr (Or.inr ⟨c, hc', .trans hle hγc⟩))⟩
  case fResBorrow =>
      intros; rename_i hv _ ih F G hc
      subst hv
      obtain ⟨m, hm, hf⟩ := ih F G hc
      obtain ⟨p', rfl, hp⟩ := hm.inv_mutBorrow
      exact ⟨_, .resBorrow hp, .resBorrow rfl hf⟩
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf F G hc
      subst hv
      obtain ⟨m, hm, hfm⟩ := ihc F G hc
      obtain ⟨c', rfl, hc'⟩ := hm.inv_mutBorrow
      obtain ⟨l, hl, hfl⟩ := ihf F G hc
      obtain ⟨f', rfl, hf'⟩ := hl.inv_mutLoan
      exact ⟨_, .resLoan hc' hf', .resLoan rfl hfm hfl⟩
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft hfields _ F G _
      exact ⟨_, .refl, .adt hv hd hlenα hlenτ hlft hfields⟩
  case fCons =>
      intros; rename_i T T_d n τs υs hv hd hlenτ hn hlenυ _ ih F G hc
      subst hv
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k y => ∀ hk : k < υs.length, SnapErasure D _ F υs[k] y ∧
          Forgettable D Δ _ G _ y)
        (fun k hk => by
          obtain ⟨y, hy, hf⟩ := ih k hk F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      exact ⟨.cons T n τs ys, .cons hys.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl hd hlenτ hn (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fStruct =>
      intros; rename_i T T_d αs τs τf hv hd hlenα hlenτ hone hτf _ ih F G hc
      subst hv hτf
      obtain ⟨ys, hys, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k y => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D _ F (T_d.fieldTypes 0 αs τs)[k] y ∧ Forgettable D Δ _ G _ y)
        (fun k hk => by
          obtain ⟨y, hy, hf⟩ := ih k hk F G hc
          exact ⟨y, fun _ => ⟨hy, hf⟩⟩)
      have hlf : (T_d.fieldTypes 0 αs τs).length = (T_d.ctor 0).fields.length := by
        simp [TypeDecl.fieldTypes]
      exact ⟨.cons T 0 τs ys,
        .unfold hd hone hlenα.symm hys.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl hd hlenτ (by omega) (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case fBot =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .bot hv⟩
  case fSymbolic =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .symbolic hv⟩
  case fnPtr => intros; trivial
  case fFnPtr =>
      intros; rename_i hv F G _
      exact ⟨_, .refl, .fnPtr hv⟩
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁ F G hc
      subst hv
      obtain ⟨τ₀, h₀, hf₀⟩ := ih₀ F G hc
      obtain ⟨τ₁, h₁, hf₁⟩ := ih₁ F G hc
      exact ⟨_, .ifThenElse h₀ h₁, .ifThenElse rfl hf₀ hf₁⟩

/-! ### Erasure inside a declared field type

The `Subtype-Adt` case of the pullback compares two instantiations of the same
declared field types. An erasure of the target instantiation follows the shape
of the declared type (erasure never enters a contravariant position), except at
a type variable, where it is an erasure of the corresponding target argument,
and at a nested single-constructor ADT, where it unfolds into the nested
declaration. The induction is therefore on the erasure, not on the type. -/

/-- The instantiated field types of a nested declaration commute with an outer
    instantiation, read positionally. -/
theorem TypeDecl.fieldTypes_substDecl_getElem {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d) (hυ : U_d.typeVars.length ≤ υs.length)
    {k : Nat} (hk : k < (U_d.fieldTypes n βs υs).length) :
    ((U_d.fieldTypes n βs υs)[k]).substDecl T_d αs τs =
      (U_d.fieldTypes n (βs.map (fun β => β.bind (T_d.lftArg αs)))
        (υs.map (Value.substDecl T_d αs τs)))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk) := by
  simp only [← TypeDecl.fieldTypes_substDecl (T_d := T_d) (αs := αs) (τs := τs) hD hd hυ,
    List.getElem_map]

/-- The type-variable case of `SnapErasure.pullback_substDecl`. -/
theorem SnapErasure.pullback_var {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t')
    {i : Nat} (hi : i < T_d.typeVars.length) (hle : .covariant ≤ (T_d.typeVars[i]).variance)
    (hf : (Value.var (T_d.typeVars[i]).name).substDecl T_d αs' τs' = t)
    {F₂ : LftSet} (hF : ∀ a ∈ F₁, LftSubsumed Γ F₂ a) (G : LftSet) :
    ∃ e, SnapErasure D Γ F₂ ((Value.var (T_d.typeVars[i]).name).substDecl T_d αs τs) e ∧
      Subtype D Δ Γ G e t' := by
  subst hf
  simp only [tyD] at hargs
  simp only [Value.substDecl] at E ⊢
  obtain ⟨a', ha, hs⟩ := hargs i hi hle F₁ G t' E
  exact ⟨a', ha.mono hF, hs⟩

/-- **Erasure pullback inside a declared type (SP).** Given the header comparison
    of two instantiations `(αs, τs)` and `(αs', τs')` of `T_d` and a pullback for
    the covariantly used type arguments, an erasure of the target instantiation
    of a declared type `f` lifts to an erasure of its source instantiation. -/
theorem SnapErasure.pullback_substDecl {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
      SubtypeV D Δ Γ p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs'))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
      ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b')
    {F₁ : LftSet} {t t' : Value} (E : SnapErasure D Γ F₁ t t') :
    ∀ {f : Value}, f.substDecl T_d αs' τs' = t → WfDeclTy D false .covariant T_d f →
      ∀ {F₂ : LftSet}, (∀ a ∈ F₁, LftSubsumed Γ F₂ a) → ∀ (G : LftSet),
      ∃ e, SnapErasure D Γ F₂ (f.substDecl T_d αs τs) e ∧ Subtype D Δ Γ G e t' := by
  induction E with
  | refl =>
      intro f hf hv F₂ _ G
      subst hf
      exact ⟨_, .refl, (hsub hv).out_cov.of_empty_alpha⟩
  | @tuple F₁ xs xs' hlen h ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.tuple hlen h) hi hle hf hF G
      | @tuple _ _ _ _ fs heq hfs =>
          subst heq
          simp only [Value.substDecl, Value.tuple.injEq] at hf
          subst hf
          have hw := Value.WellFormed.tuple_iff.mp hv.wf
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d αs τs) e ∧
              Subtype D Δ Γ G e (xs'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                ⟨hfs k hk, hw _ (List.getElem_mem hk)⟩ hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Value.substDecl]
          refine ⟨.tuple es, .tuple (by simpa using hes.symm) (fun k hk => ?_),
            .tuple rfl rfl (by simp at hlen; omega) (fun k hk => ?_)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · exact (hP k (by omega) (by omega)).2
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @mutBorrow F₁ αt pt ct ct' hc ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.mutBorrow hc) hi hle hf hF G
      | @mutBorrow _ _ _ _ a fp fc i hi heq hname hle hfp hfc =>
          subst heq hname
          simp only [Value.substDecl, Option.bind_some, Value.mutBorrow.injEq] at hf
          obtain ⟨rfl, rfl, rfl⟩ := hf
          have hw := Value.WellFormed.mutBorrow_iff.mp hv.wf
          have hα : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          obtain ⟨e, he, hs⟩ := ih rfl ⟨hfc, hw.2.2⟩ (SnapErasure.filterLe_subsumed hα hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, Option.bind_some]
          exact ⟨_, .mutBorrow he,
            .mutBorrow rfl rfl hα (hsub ⟨hfp, hw.2.1⟩).out_contra hs⟩
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @mutLoan F₁ αt τt τt' h ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.mutLoan h) hi hle hf hF G
      | @mutLoan _ _ _ _ a f₀ i hi heq hname hle hf₀ =>
          subst heq hname
          simp only [Value.substDecl, Option.bind_some, Value.mutLoan.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          have hw := Value.WellFormed.mutLoan_iff.mp hv.wf
          obtain ⟨e, he, hs⟩ := ih rfl ⟨hf₀, hw⟩ hF G
          simp only [Value.substDecl, Option.bind_some]
          exact ⟨_, .mutLoan he, .mutLoan rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @shrLoanKeep F₁ δt τt τt' h ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.shrLoanKeep h) hi hle hf hF G
      | @shrLoanRegular _ _ _ a f₀ i hi heq hname hle hf₀ =>
          subst heq hname
          simp only [Value.substDecl, Option.bind_some, Value.shrLoan.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          have hw := Value.WellFormed.shrLoan_iff.mp hv.wf
          obtain ⟨e, he, hs⟩ := ih rfl ⟨hf₀, hw⟩ hF
            (insert (T_d.lftArg αs' (T_d.lifetimes[i]).name) G)
          simp only [Value.substDecl, Option.bind_some]
          exact ⟨_, .shrLoanKeep he, .shrLoan rfl rfl (LftComp.of_le hle (hlft i hi)) hs⟩
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @shrLoanDrop F₁ δt τt τt' hδ h ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.shrLoanDrop hδ h) hi hle hf hF G
      | @shrLoanRegular _ _ _ a f₀ i hi heq hname hle hf₀ =>
          subst heq hname
          simp only [Value.substDecl, Option.bind_some, Value.shrLoan.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          have hw := Value.WellFormed.shrLoan_iff.mp hv.wf
          obtain ⟨e, he, hs⟩ := ih rfl ⟨hf₀, hw⟩ hF G
          obtain ⟨γ, hγ, hδγ⟩ := hδ
          obtain ⟨γ', hγ', hγγ'⟩ := hF γ hγ
          have hle' : LftLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name)
              (T_d.lftArg αs' (T_d.lifetimes[i]).name) := LftComp.of_le hle (hlft i hi)
          simp only [Value.substDecl, Option.bind_some]
          exact ⟨e, .shrLoanDrop ⟨γ', hγ', (hle'.trans hδγ).trans hγγ'⟩ he, hs⟩
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @resBorrow F₁ αt βt pt pt' ft hp ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.resBorrow hp) hi hle hf hF G
      | @resBorrow _ _ _ _ a b fp ff i j hi hj heq hαn hβn hαle hβle hfp hff =>
          subst heq hαn hβn
          simp only [Value.substDecl, Option.bind_some, Value.resBorrow.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
          have hw := Value.WellFormed.resBorrow_iff.mp hv.wf
          have hβ : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[j]).name)
              (T_d.lftArg αs (T_d.lifetimes[j]).name) := LftComp.of_le hβle (hlft j hj)
          obtain ⟨e, he, hs⟩ := ih rfl ⟨hfp, hw.2.1⟩ (SnapErasure.filterLe_subsumed hβ hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[j]).name) G)
          simp only [Value.substDecl, Option.bind_some]
          exact ⟨_, .resBorrow he, .resBorrow rfl rfl (LftComp.of_le hαle (hlft i hi)) hβ hs
            (hsub ⟨hff, hw.2.2⟩).out_contra⟩
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @resLoan F₁ αt βt pt ct ct' ft ft' hc hf' ihc ihf =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.resLoan hc hf') hi hle hf hF G
      | @resLoan _ _ _ _ a b fp fc ff i j hi hj heq hαn hβn hαle hβle hfp hfc hff =>
          subst heq hαn hβn
          simp only [Value.substDecl, Option.bind_some, Value.resLoan.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hf
          have hw := Value.WellFormed.resLoan_iff.mp hv.wf
          have hα : LftLe Γ (T_d.lftArg αs' (T_d.lifetimes[i]).name)
              (T_d.lftArg αs (T_d.lifetimes[i]).name) := LftComp.of_le hαle (hlft i hi)
          obtain ⟨ec, hec, hsc⟩ := ihc rfl ⟨hfc, hw.2.2.2.1⟩
            (SnapErasure.filterLe_subsumed hα hF)
            (LftSet.filterLe Γ (T_d.lftArg αs (T_d.lifetimes[i]).name) G)
          obtain ⟨ef, hef, hsf⟩ := ihf rfl ⟨hff, hw.2.2.2.2⟩ hF G
          simp only [Value.substDecl, Option.bind_some]
          exact ⟨_, .resLoan hec hef, .resLoan rfl rfl hα (LftComp.of_le hβle (hlft j hj))
            (hsub ⟨hfp rfl, hw.2.2.1⟩).out_contra hsc hsf⟩
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @box F₁ τt τt' h ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.box h) hi hle hf hF G
      | @box _ _ _ _ f₀ heq hf₀ =>
          subst heq
          simp only [Value.substDecl, Value.box.injEq] at hf
          subst hf
          have hw := Value.WellFormed.box_iff.mp hv.wf
          obtain ⟨e, he, hs⟩ := ih rfl ⟨hf₀, hw⟩ hF G
          simp only [Value.substDecl]
          exact ⟨_, .box he, .box rfl rfl hs⟩
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @unfold F₁ U U_d βt υt ws hd hone hlenα hlen h ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.unfold hd hone hlenα hlen h) hi hle hf hF G
      | @adt _ _ _ _ U₀ U_d₀ βs₀ υs₀ heq hd₀ hlenα₀ _ hlenτ₀ _ =>
          subst heq
          simp only [Value.substDecl, Value.adt.injEq] at hf
          obtain ⟨rfl, rfl, rfl⟩ := hf
          obtain rfl := hd.unique hd₀
          have hυ : U_d.typeVars.length ≤ υs₀.length := by omega
          have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
              (U_d.fieldTypes 0 βs υs).length = (U_d.ctor 0).fields.length := by
            simp [TypeDecl.fieldTypes]
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list
            (n := (U_d.fieldTypes 0 βs₀ υs₀).length)
            (P := fun k e => ∀ hk : k < (U_d.fieldTypes 0 βs₀ υs₀).length,
              SnapErasure D Γ F₂ ((U_d.fieldTypes 0 βs₀ υs₀)[k].substDecl T_d αs τs) e ∧
              Subtype D Δ Γ G e (ws[k]'(by rw [← hlen, hlf]; rw [hlf] at hk; exact hk)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by rw [hlf]; rw [hlf] at hk; exact hk)
                (TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk)
                (WfDeclTy.fieldType_false hD hd hv hk) hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          have hwα := Value.WellFormed.adt_iff.mp hv.wf
          simp only [Value.substDecl]
          refine ⟨.cons U₀ 0 (υs₀.map (Value.substDecl T_d αs τs)) es,
            .unfold hd hone (by simp only [List.length_map]; exact hlenα₀)
              (by simp only [hes, hlf]) (fun k hk => ?_),
            .cons rfl rfl (by simp) (fun j hj => ?_) (by simp only [hes, hlf, ← hlen])
              (fun k hk => (hP k (by omega) (by omega)).2)⟩
          · have hk' : k < (U_d.fieldTypes 0 βs₀ υs₀).length := by
              rw [hlf]; rw [hlf] at hk; exact hk
            rw [← TypeDecl.fieldTypes_substDecl_getElem hD hd hυ hk']
            exact (hP k (by omega) hk').1
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            have hwj := hwα.2 _ (List.getElem_mem hj)
            exact Value.compat_substDecl hok hwj (Value.WellFormed.arityOk hwj)
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @cons F₁ U n υt ws ws' hlen h ih =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.cons hlen h) hi hle hf hF G
      | @cons _ _ _ _ U₀ n₀ us fs heq hfs =>
          subst heq
          simp only [Value.substDecl, Value.cons.injEq] at hf
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
          have hw := Value.WellFormed.cons_iff.mp hv.wf
          obtain ⟨es, hes, hP⟩ := SnapErasure.exists_list (n := fs.length)
            (P := fun k e => ∀ hk : k < fs.length,
              SnapErasure D Γ F₂ (fs[k].substDecl T_d αs τs) e ∧
              Subtype D Δ Γ G e (ws'[k]'(by simp at hlen; omega)))
            (fun k hk => by
              obtain ⟨e, he, hs⟩ := ih k (by simpa using hk) (List.getElem_map ..).symm
                ⟨hfs k hk, hw.2.2 _ (List.getElem_mem hk)⟩ hF G
              exact ⟨e, fun _ => ⟨he, hs⟩⟩)
          simp only [Value.substDecl]
          refine ⟨.cons U₀ n₀ (us.map (Value.substDecl T_d αs τs)) es,
            .cons (by simpa using hes.symm) (fun k hk => ?_),
            .cons rfl rfl (by simp) (fun j hj => ?_) (by simp at hlen; omega)
              (fun k hk => (hP k (by omega) (by omega)).2)⟩
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (hP k (by omega) hk).1
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            have hwj := hw.1 _ (List.getElem_mem hj)
            exact Value.compat_substDecl hok hwj (Value.WellFormed.arityOk hwj)
      | _ => subst_vars; simp [Value.substDecl] at hf
  | @ifThenElse F₁ s τ₀ τ₁ τ₀' τ₁' h₀ h₁ _ _ =>
      intro f hf hv F₂ hF G
      have hvv := hv.variance
      cases hvv with
      | var hi heq hname hle =>
          subst heq hname
          exact SnapErasure.pullback_var hargs (.ifThenElse h₀ h₁) hi hle hf hF G
      | _ => subst_vars; simp [Value.substDecl] at hf

/-! ### The pullback -/

/-- **Erasure pullback (Q).** Along `x ≤_A y`, an erasure of the target at `F` lifts
    to an erasure of the source at `F`, the two erasures being related at the
    residual index `G` whenever `A` is covered by `F ∪ G`. -/
theorem Subtype.erasure_pullback {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {A : LftSet} {x y : Value} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormed D Δ) {F G : LftSet} {y' : Value} (hc : LftCovers Γ A F G)
    (hE : SnapErasure D Γ F y y') :
    ∃ x', SnapErasure D Γ F x x' ∧ Subtype D Δ Γ G x' y' := by
  refine Subtype.recSub
    (motive_1 := fun Γ A x y _ => x.WellFormed D Δ → ∀ (F G : LftSet) (y' : Value),
      LftCovers Γ A F G → SnapErasure D Γ F y y' →
      ∃ x', SnapErasure D Γ F x x' ∧ Subtype D Δ Γ G x' y')
    (motive_2 := fun Γ q a b _ => q ≠ .contravariant → a.WellFormed D Δ →
      ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F b b' →
      ∃ a', SnapErasure D Γ F a a' ∧ Subtype D Δ Γ G a' b')
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h hw F G y' hc hE
  case refl =>
      intros; rename_i he _ F G y' _ hE
      subst he
      exact ⟨y', hE, .refl rfl⟩
  case transRule =>
      intro _ _ _ _ _ hs₀ _ ih₀ ih₁ hw F G y' hc hE
      have hwm := (hs₀.wellFormed_iff hD).mp hw
      obtain ⟨m', hm, hs₂⟩ := ih₁ hwm F G y' hc hE
      obtain ⟨x', hx, hs₁⟩ := ih₀ hw F G m' hc hm
      exact ⟨x', hx, .transRule hs₁ hs₂⟩
  case literalValue =>
      intros; rename_i he₀ he₁ _ F G y' _ hE
      subst he₁
      rw [hE.inv_lit]
      exact ⟨_, .refl, .literalValue he₀ rfl⟩
  case mutBorrow =>
      intros; rename_i he0 he1 hle hp _ _ ihc hw F G y' hc hE
      subst he0 he1
      obtain ⟨c'', rfl, hc''⟩ := hE.inv_mutBorrow
      obtain ⟨cx, hcx, hs⟩ := ihc (Value.WellFormed.mutBorrow_iff.mp hw).2.2 _ _ c''
        (hc.filterLe _) (hc''.lift hle)
      exact ⟨_, .mutBorrow hcx, .mutBorrow rfl rfl hle hp hs⟩
  case shrBorrow =>
      intros; rename_i he0 he1 hle hss _ F G y' _ hE
      subst he1
      rw [hE.inv_shrBorrow]
      exact ⟨_, .refl, .shrBorrow he0 rfl hle hss⟩
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih hw F G y' hc hE
      subst he0 he1
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormed.mutLoan_iff.mp hw) F G τ'' hc he
      exact ⟨_, .mutLoan hx, .mutLoan rfl rfl hle hs⟩
  case shrLoan =>
      intros; rename_i he0 he1 hle _ ih hw F G y' hc hE
      subst he0 he1
      have hw' := Value.WellFormed.shrLoan_iff.mp hw
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hw' F _ τ'' (hc.insert_keep _) he
        exact ⟨_, .shrLoanKeep hx, .shrLoan rfl rfl hle hs⟩
      · obtain ⟨x', hx, hs⟩ := ih hw' F G y' (hc.insert_drop hsub) he
        obtain ⟨γ, hγ, hβγ⟩ := hsub
        exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle hβγ⟩ hx, hs⟩
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf ihp _ hw F G y' hc hE
      subst he₀ he₁
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      obtain ⟨px, hpx, hs⟩ := ihp (Value.WellFormed.resBorrow_iff.mp hw).2.1 _ _ p''
        (hc.filterLe _) (hp''.lift hβ)
      exact ⟨_, .resBorrow hpx, .resBorrow rfl rfl hα hβ hs hf⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd _ F G y' _ hE
      subst he₀ he₁
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_mutBorrow
      exact ⟨_, .resBorrow hp'', .resBorrowActivate rfl rfl hd⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ F G y' _ hE
      subst he₀ he₁
      obtain ⟨p'', rfl, hp''⟩ := hE.inv_resBorrow
      exact ⟨_, .mutBorrow hp'', .resBorrowRight rfl rfl⟩
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf hw F G y' hc hE
      subst he₀ he₁
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
      obtain ⟨cx, hcx, hsc⟩ := ihc hw'.2.2.2.1 _ _ c'' (hc.filterLe _) (hc''.lift hα)
      obtain ⟨fx, hfx, hsf⟩ := ihf hw'.2.2.2.2 F G f'' hc hf''
      exact ⟨_, .resLoan hcx hfx, .resLoan rfl rfl hα hβ hp hsc hsf⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hfg _ hw F G y' _ hE
      subst he₀ he₁
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨f'', rfl, hf''⟩ := hE.inv_mutLoan
      exact ⟨_, .resLoan .refl hf'',
        .resLoanActivate rfl rfl hd (hcf.trans (hf''.compat hD hw'.2.2.2.2)) hfg⟩
  case resLoanDeadRight =>
      intros; rename_i A' _ _ _ _ τ_p τ_c τ_f he₀ he₁ hd hpc hcf hw F G y' _ hE
      subst he₀ he₁
      have hwy := ((Subtype.resLoanDeadRight (Α := A') rfl rfl hd hpc hcf :
        Subtype D Δ _ A' (.mutLoan _ τ_f) (.resLoan _ τ_p τ_c _ τ_f)).wellFormed_iff hD).mp hw
      have hw' := Value.WellFormed.resLoan_iff.mp hwy
      obtain ⟨c'', f'', rfl, hc'', hf''⟩ := hE.inv_resLoan
      have hcc := hc''.compat hD hw'.2.2.2.1
      exact ⟨_, .mutLoan hf'', .resLoanDeadRight rfl rfl hd (hpc.trans hcc)
        (hcc.symm.trans (hcf.trans (hf''.compat hD hw'.2.2.2.2)))⟩
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 hβ hle _ ih hw F G y' hc hE
      subst he0 he1
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormed.shrLoan_iff.mp hw) F G y' hc hE
      rcases hc _ hβ with ⟨γ, hγ, hβγ⟩ | ⟨γ, hγ, hβγ⟩
      · exact ⟨x', .shrLoanDrop ⟨γ, hγ, .trans hle hβγ⟩ hx, hs⟩
      · exact ⟨_, .shrLoanKeep hx, .shrLoanSubsumed rfl rfl hγ (.trans hle hβγ) hs⟩
  case box =>
      intros; rename_i he0 he1 _ ih hw F G y' hc hE
      subst he0 he1
      obtain ⟨τ'', rfl, he⟩ := hE.inv_box
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormed.box_iff.mp hw) F G τ'' hc he
      exact ⟨_, .box hx, .box rfl rfl hs⟩
  case tuple =>
      intros; rename_i τs τs' he0 he1 hlen _ ih hw F G y' hc hE
      subst he0 he1
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_tuple
      have hw' := Value.WellFormed.tuple_iff.mp hw
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := τs.length)
        (P := fun i x => ∀ hi : i < τs.length, SnapErasure D _ F τs[i] x ∧
          Subtype D Δ _ G x (ys[i]'(by omega)))
        (fun i hi => by
          obtain ⟨x, hx, hs⟩ := ih i hi (hw' _ (List.getElem_mem hi)) F G _ hc
            (he i (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.tuple xs, .tuple hxs.symm (fun i hi => (hP i (by omega) hi).1),
        .tuple rfl rfl (by omega) (fun i hi => (hP i hi (by omega)).2)⟩
  case bot =>
      intros; rename_i he0 he1 hfg hcomp _ hw F G y' hc hE
      subst he0 he1
      rw [hE.inv_bot]
      obtain ⟨x', hx, hfx⟩ := hfg.snapErasure hc
      exact ⟨x', hx, .bot rfl rfl hfx (hcomp.trans (hx.compat hD hw))⟩
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih hw F G y' hc hE
      subst he0 he1
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormed.mutLoan_iff.mp hw) F G y' hc hE
      exact ⟨_, .mutLoan hx, .mutLoanDeadLeft rfl rfl hdead hs⟩
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih hw F G y' hc hE
      subst he0 he1
      obtain ⟨x', hx, hs⟩ := ih (Value.WellFormed.shrLoan_iff.mp hw) F G y' hc hE
      exact ⟨_, .shrLoanKeep hx, .shrLoanDeadLeft rfl rfl hdead hs⟩
  case mutLoanRight =>
      /- Re-erase the target in the killed context, pull back there, and re-erase
         the result back into `Γ`; the shared loans killed by `α` that the first
         erasure dropped are kept, and dropped again by Dead-Left. -/
      intros; rename_i Γ' A' _ _ α τ τ' he0 he1 _ hfg ih _ hw F G y' hc hE
      subst he0 he1
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨τ₁, he₁, hs₁⟩ := he.transfer_kill (Δ := Δ) α
      obtain ⟨x₁, hx₁, hs⟩ := ih hw F G τ₁ (hc.kill α) he₁
      obtain ⟨x', hx', hs'⟩ := hx₁.transfer_unkill (Δ := Δ) α
      have hfx : Forgettable D Δ Γ' G true x' :=
        Forgettable.of_subtype hD (hx'.wellFormed hD hw) (hx'.le Γ' G)
          hfg.change_alpha_inside
      exact ⟨x', hx', .mutLoanRight rfl rfl ((hs' G).transRule (hs.transRule (hs₁ G))) hfx⟩
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih hw F G y' hc hE
      subst he0 he1
      obtain ⟨τ'', rfl, he⟩ := hE.inv_mutLoan
      obtain ⟨x', hx, hs⟩ := ih hw F G τ'' hc he
      exact ⟨x', hx, .mutLoanSame rfl rfl hs⟩
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih hw F G y' hc hE
      subst he0 he1
      rcases hE.inv_shrLoan with ⟨τ'', rfl, he⟩ | ⟨hsub, he⟩
      · obtain ⟨x', hx, hs⟩ := ih hw F _ τ'' (hc.insert_keep _) he
        exact ⟨x', hx, .shrLoanRight rfl rfl hs⟩
      · exact ih hw F G y' (hc.insert_drop hsub) he
  case adt =>
      intros
      rename_i Γ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα hlft hlenτ hargs ihargs hw F G y' hc
        hE
      subst he0 he1
      rcases hE.inv_adt with rfl | ⟨T_d', υs, hd', hone, hlenα', rfl, hlen, he⟩
      · exact ⟨_, .refl, .adt rfl rfl hd hlenα hlft hlenτ hargs⟩
      · obtain rfl := hd.unique hd'
        have hsrc : Subtype D Δ Γ _ (.adt T αs τs) (.adt T αs' τs') :=
          .adt (Α := ∅) rfl rfl hd hlenα hlft hlenτ hargs
        have hw' := (hsrc.wellFormed_iff hD).mp hw
        have hwa := Value.WellFormed.adt_iff.mp hw
        have hwa' := Value.WellFormed.adt_iff.mp hw'
        obtain ⟨T_d₁, hd₁, _, hlenτd⟩ := hwa.1
        obtain rfl := hd.unique hd₁
        have hcons := hD.consistent hd
        have hshape : τs.map Value.shape = τs'.map Value.shape := by
          refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
          simp only [List.getElem_map]
          exact (hargs j (by simpa using hj)).toShape
        have hok : SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenτd, by omega, hwa.2, hwa'.2, hshape⟩
        have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hlft
        have hsub : ∀ {p : Variance} {f : Value}, WfDeclTy D false p T_d f →
            SubtypeV D Δ Γ p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
          fun hv => hv.variance.substDecl hshape hlftB
            (TypeDecl.tyArg_bridge hcons.2.2.2.2.1 hlenτ hargs)
            (TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.1 hlenτ (fun j hj =>
              (hargs j hj).toShared hok.decls (hok.args _ (List.getElem_mem hj))))
            rfl hok hv.wf hv.arity
        have hargsD : ∀ j (hj : j < T_d.typeVars.length),
            .covariant ≤ (T_d.typeVars[j]).variance →
            ∀ (F G : LftSet) (b' : Value), SnapErasure D Γ F (tyD T_d τs' j hj) b' →
            ∃ a', SnapErasure D Γ F (tyD T_d τs j hj) a' ∧ Subtype D Δ Γ G a' b' := by
          intro j hj hle F G b' hE
          simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.1 hj,
            List.getElem?_eq_getElem (show j < τs.length by omega),
            List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some] at hE ⊢
          refine ihargs j (by omega) (fun hq => ?_) (hwa.2 _ (List.getElem_mem _)) F G b' hE
          rw [TypeDecl.tyVarVariance_getElem hj] at hq
          rw [hq] at hle
          exact (Variance.le_elim hle).elim (fun h => nomatch h) (fun h => nomatch h)
        have hn : 0 < T_d.constructors.length := by omega
        have hlf : ∀ (βs : List (Option Lifetime)) (υs : List Value),
            (T_d.fieldTypes 0 βs υs).length = (T_d.ctor 0).fields.length := by
          simp [TypeDecl.fieldTypes]
        obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := (T_d.ctor 0).fields.length)
          (P := fun k x => ∀ hk : k < (T_d.ctor 0).fields.length,
            SnapErasure D Γ F (((T_d.ctor 0).fields[k]).substDecl T_d αs τs) x ∧
            Subtype D Δ Γ G x (υs[k]'(by rw [← hlen, hlf]; exact hk)))
          (fun k hk => by
            have hv : WfDeclTy D false .covariant T_d ((T_d.ctor 0).fields[k]) :=
              ⟨hD.wfVarianceCond hd _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk),
                hD.ctor_wellFormed hd 0 (List.getElem_mem hk)⟩
            obtain ⟨x, hx, hs⟩ := SnapErasure.pullback_substDecl hD hok hlftB hsub hargsD
              (he k (by rw [hlf]; exact hk)) (by simp [TypeDecl.fieldTypes]) hv
              SnapErasure.subsumed_self G
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        refine ⟨.cons T 0 τs xs, .unfold hd hone (by omega) (by rw [hxs, hlf])
          (fun k hk => ?_), .cons rfl rfl hlenτ (fun j hj => ?_)
            (by rw [hxs, ← hlen, hlf]) (fun k hk => (hP k hk (by omega)).2)⟩
        · rw [hlf] at hk
          simp only [TypeDecl.fieldTypes, List.getElem_map]
          exact (hP k (by omega) hk).1
        · exact Compat.ofShape (hwa.2 _ (List.getElem_mem hj))
            (hwa'.2 _ (List.getElem_mem _)) (hargs j hj).toShape
  case cons =>
      intros; rename_i T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihυ hw F G y' hc hE
      subst he0 he1
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      have hw' := (Value.WellFormed.cons_iff.mp hw).2.2
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
        (P := fun k x => ∀ hk : k < υs.length, SnapErasure D _ F υs[k] x ∧
          Subtype D Δ _ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (hw' _ (List.getElem_mem hk)) F G _ hc
            (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case consAdt =>
      intros
      rename_i T T_d n αs' τs τs' υs τf he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ
        hw F G y' hc hE
      subst he0 he1 hfields
      have hw' := (Value.WellFormed.cons_iff.mp hw).2.2
      rcases hE.inv_adt with rfl | ⟨T_d', ys, hd', hone, hlenα', rfl, hlen, he⟩
      · obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
          (P := fun k x => ∀ hk : k < υs.length, SnapErasure D _ F υs[k] x ∧
            Subtype D Δ _ G x ((T_d.fieldTypes n αs' τs')[k]'(by omega)))
          (fun k hk => by
            obtain ⟨x, hx, hs⟩ := ihυ k hk (hw' _ (List.getElem_mem hk)) F G _ hc .refl
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        exact ⟨.cons T n τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
          .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl (by omega)
            (fun k hk => (hP k hk (by omega)).2)⟩
      · obtain rfl := hd.unique hd'
        obtain rfl : n = 0 := by omega
        obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list (n := υs.length)
          (P := fun k x => ∀ hk : k < υs.length, SnapErasure D _ F υs[k] x ∧
            Subtype D Δ _ G x (ys[k]'(by omega)))
          (fun k hk => by
            obtain ⟨x, hx, hs⟩ := ihυ k hk (hw' _ (List.getElem_mem hk)) F G _ hc
              (he k (by omega))
            exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
        exact ⟨.cons T 0 τs xs, .cons hxs.symm (fun k hk => (hP k (by omega) hk).1),
          .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case adtStruct =>
      intros
      rename_i T T_d αs τs τs' υs τf he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ
        hw F G y' hc hE
      subst he0 he1 hf
      obtain ⟨ys, rfl, hlen', he⟩ := hE.inv_cons
      obtain ⟨xs, hxs, hP⟩ := SnapErasure.exists_list
        (n := (T_d.fieldTypes 0 αs τs).length)
        (P := fun k x => ∀ hk : k < (T_d.fieldTypes 0 αs τs).length,
          SnapErasure D _ F (T_d.fieldTypes 0 αs τs)[k] x ∧
          Subtype D Δ _ G x (ys[k]'(by omega)))
        (fun k hk => by
          obtain ⟨x, hx, hs⟩ := ihυ k hk (TypeDecl.fieldTypes_wellFormed hD hd hw k hk)
            F G _ hc (he k (by omega))
          exact ⟨x, fun _ => ⟨hx, hs⟩⟩)
      exact ⟨.cons T 0 τs xs,
        .unfold hd hone hlenα hxs.symm (fun k hk => (hP k (by omega) hk).1),
        .cons rfl rfl hlenτ hargs (by omega) (fun k hk => (hP k hk (by omega)).2)⟩
  case symbolicElim =>
      intros; rename_i he₀ he₁ _ F G y' _ hE
      subst he₁
      rw [hE.inv_lit]
      exact ⟨_, .refl, .symbolicElim he₀ rfl⟩
  case fnPtr =>
      intros; rename_i he₀ he₁ hlen hs h _ _ _ F G y' _ hE
      subst he₁
      rw [hE.inv_fnPtr]
      exact ⟨_, .refl, .fnPtr he₀ rfl hlen hs h⟩
  case fFnPtr => intros; trivial
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ _ ih _ F G y' hc hE
      subst he₁
      rw [hE.inv_symbolic]
      obtain ⟨l, hl, hs⟩ := ih (by simp) F G _ hc .refl
      rw [hl.inv_lit] at hs
      exact ⟨_, .refl, .symbolicSubtype he₀ rfl hs⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw F G y' hc hE
      subst he₀ he₁
      have hw' := Value.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨τ₀, τ₁, rfl, h₀, h₁⟩ := hE.inv_ifThenElse
      obtain ⟨x₀, hx₀, hs₀⟩ := ih₀ hw'.2.1 F G _ hc h₀
      obtain ⟨x₁, hx₁, hs₁⟩ := ih₁ hw'.2.2 F G _ hc h₁
      exact ⟨_, .ifThenElse hx₀ hx₁, .ifThenElse rfl rfl hs₀ hs₁⟩
  case covariant =>
      intros; rename_i _ ih _ hw F G b' hE
      exact ih hw F G b' LftCovers.empty hE
  case contravariant =>
      intros; rename_i _ _ hq _ _ _ _ _
      exact absurd rfl hq
  case invariant =>
      intros; rename_i _ _ ih _ _ hw F G b' hE
      exact ih hw F G b' LftCovers.empty hE
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-! ### Validity of lifetimes -/

theorem Values.allValidLifetimes_iff {Γ : LftCtx} {τs : List Value} :
    Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ := by
  induction τs with
  | nil => simp [Values.AllValidLifetimes]
  | cons τ τs ih => simp [Values.AllValidLifetimes, ih]

/-- Pointwise transport of `Values.AllValidLifetimes` between two lists of equal
    length. -/
theorem Values.allValidLifetimes_of_getElem {Γ : LftCtx} {xs ys : List Value}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), xs[i].AllValidLifetimes Γ →
      (ys[i]'(by omega)).AllValidLifetimes Γ)
    (hx : Values.AllValidLifetimes Γ xs) : Values.AllValidLifetimes Γ ys := by
  rw [Values.allValidLifetimes_iff] at hx ⊢
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  exact h i (by omega) (hx _ (List.getElem_mem _))

/-- An erasure mentions no lifetime the erased value does not: it only drops
    shared loans and unfolds ADTs, whose instantiated field types are live
    whenever the ADT is. -/
theorem SnapErasure.allValidLifetimes {D : DeclCtx} {Γ : LftCtx} {F : LftSet}
    {x x' : Value} (h : SnapErasure D Γ F x x') :
    ∀ Γ' : LftCtx, x.AllValidLifetimes Γ' → x'.AllValidLifetimes Γ' := by
  induction h with
  | refl => exact fun _ hv => hv
  | tuple hlen _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact Values.allValidLifetimes_of_getElem hlen (fun i hi => ih i hi Γ') hv
  | mutBorrow _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hv.1, hv.2.1, ih Γ' hv.2.2⟩
  | mutLoan _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hv.1, ih Γ' hv.2⟩
  | shrLoanKeep _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hv.1, ih Γ' hv.2⟩
  | shrLoanDrop _ _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv
      exact ih Γ' hv.2
  | resBorrow _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hv.1, hv.2.1, ih Γ' hv.2.2.1, hv.2.2.2⟩
  | resLoan _ _ ihc ihf =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨hv.1, hv.2.1, hv.2.2.1, ihc Γ' hv.2.2.2.1, ihf Γ' hv.2.2.2.2⟩
  | box _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ih Γ' hv
  | unfold _ _ _ hlen _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      rw [Values.allValidLifetimes_iff]
      intro y hy
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
      exact ih k (by omega) Γ'
        (TypeDecl.fieldTypes_allLive hv.1 hv.2 0 (List.getElem_mem _))
  | cons hlen _ ih =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact Values.allValidLifetimes_of_getElem hlen (fun i hi => ih i hi Γ') hv
  | ifThenElse _ _ ih₀ ih₁ =>
      intro Γ' hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨ih₀ Γ' hv.1, ih₁ Γ' hv.2⟩

/-! ### The common form of L and GL, and its two readings -/

/-- **Guided erasure.** A subtyping at `A` factors, for any split of `A` between an
    erased index `F` and a residual index `G`, through an erasure of its source
    at `F` that lies below its target at `G`. This is `Subtype.erasure_pullback`
    read at the trivial erasure of the target. -/
theorem Subtype.guidedErasure {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {A F G : LftSet} {x y : Value} (h : Subtype D Δ Γ A x y)
    (hw : x.WellFormed D Δ) (hc : LftCovers Γ A F G) :
    ∃ e, SnapErasure D Γ F x e ∧ Subtype D Δ Γ G e y :=
  h.erasure_pullback hD hw hc .refl

/-- The instance of `Subtype.guidedErasure` that erases the whole index. -/
theorem Subtype.guidedErasure_self {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {F : LftSet} {x y : Value} (h : Subtype D Δ Γ F x y)
    (hw : x.WellFormed D Δ) :
    ∃ e, SnapErasure D Γ F x e ∧ Subtype D Δ Γ ∅ e y :=
  h.guidedErasure hD hw (fun a ha => Or.inl (SnapErasure.subsumed_self a ha))

/-- **Rollback view (L).** A subtyping at `F` factors through an erasure of its
    source at `F`, which is below the target at the empty index and a shared
    subtype of the source. -/
theorem Subtype.rollback_view {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {F : LftSet} {x y : Value} (h : Subtype D Δ Γ F x y)
    (hw : x.WellFormed D Δ) :
    ∃ r, Subtype D Δ Γ F x r ∧ Subtype D Δ Γ ∅ r y ∧ SharedSubtype D Δ Γ r x := by
  obtain ⟨r, hr, hs⟩ := h.guidedErasure_self hD hw
  exact ⟨r, hr.sound, hs, hr.shared Γ⟩

/-- **Guided erasure (GL)**, in the form the reserved-loan transport consumes: a
    content relaxation `τ ≤_F σ` factors through an erasure `e` of `τ` with
    `e ≤_∅ σ`, and `e` mentions no lifetime `τ` does not. -/
theorem Subtype.guidedErase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {F : LftSet}
    {τ σ : Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ)
    (h : Subtype D Δ Γ F τ σ) :
    ∃ e, Subtype D Δ Γ F τ e ∧ Subtype D Δ Γ ∅ e σ ∧
      ∀ Γ' : LftCtx, τ.AllValidLifetimes Γ' → e.AllValidLifetimes Γ' := by
  obtain ⟨e, he, hs⟩ := h.guidedErasure_self hD hw
  exact ⟨e, he.sound, hs, he.allValidLifetimes⟩

/-- **Erasure oracle.** One function erasing, at any index, any source towards any
    target: its result is always an erasure of the source, and lies below the
    target at `∅` whenever the source lies below it at the index. -/
theorem SnapErasure.exists_oracle {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx)
    (Γ : LftCtx) :
    ∃ E : LftSet → Value → Value → Value,
      (∀ F x y, SnapErasure D Γ F x (E F x y)) ∧
      ∀ F x y, Subtype D Δ Γ F x y → x.WellFormed D Δ →
        Subtype D Δ Γ ∅ (E F x y) y := by
  classical
  have h : ∀ (F : LftSet) (x y : Value), ∃ e, SnapErasure D Γ F x e ∧
      (Subtype D Δ Γ F x y → x.WellFormed D Δ → Subtype D Δ Γ ∅ e y) := by
    intro F x y
    by_cases hs : Subtype D Δ Γ F x y ∧ x.WellFormed D Δ
    · obtain ⟨e, he, hle⟩ := hs.1.guidedErasure_self hD hs.2
      exact ⟨e, he, fun _ _ => hle⟩
    · exact ⟨x, .refl, fun h₁ h₂ => (hs ⟨h₁, h₂⟩).elim⟩
  choose E hE using h
  exact ⟨E, fun F x y => (hE F x y).1, fun F x y => (hE F x y).2⟩

end BorrowCheck.BC

end
