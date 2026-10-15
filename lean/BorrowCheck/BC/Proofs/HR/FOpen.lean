/-
  BorrowCheck.BC.Proofs.HR.FOpen — inversion of (shared) subtyping between
  function-pointer types ("F-open").

  A derivation of `fn<n>{C}(τ⃗) → τ ≤ fn<n'>{C'}(τ⃗') → τ'` may route through
  `Subtype-Trans` / `SharedSubtype-Trans` and through intermediate types wrapped
  in loans (`*-MutableLoan-Right`, `*-MutableLoan-Dead-Left`,
  `*-SharedLoan-Left/Right`, the reserved-loan rules, …). This file shows that
  the endpoints are nevertheless either equal, or related by the premises of
  `SharedSubtype-FnPtr` (resp. `Subtype-FnPtr`): the same arity, cofinitely many
  fresh `β⃗`, `Γ ∪ {β⃗, open C'} ⊢ open C`, contravariant inputs and a covariant
  output, all in the opened context. The same inversion covers the shared-borrow
  head (`*-SharedBorrow`), which the pointer-call counterexamples need for the
  opened obligations.

  The induction runs on the derivation, for every target that *peels* to a
  head (a function pointer or a shared borrow) by removing the loan wrappers
  that a left rule could remove (`HeadPeelS`, `HeadPeelT`), and concludes that
  the source peels to a head related to it (`HeadRelS`, `HeadRelT`).
  Transitivity of the related heads uses the monotonicity of `extend` under
  entailed constraints (`LftCtx.extend_ctxLe_of_satisfies`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.HR.LCv

@[expose] public section

namespace BorrowCheck.BC

/-! ### Opening is monotone in the opened constraints -/

open Classical in
/-- **Opening a binder is monotone in entailed constraints.** If
    `Γ ∪ {β⃗, C₂} ⊢ C₁`, then `Γ ∪ {β⃗, C₂}` weakens `Γ ∪ {β⃗, C₁}`. -/
theorem LftCtx.extend_ctxLe_of_satisfies {Γ : LftCtx} {βs : List Lifetime}
    {C₁ C₂ : List LftVarConstraint} (hsat : (Γ.extend βs C₂).SatisfiesList C₁) :
    Ctx.Le (Γ.extend βs C₁) (Γ.extend βs C₂) := by
  have hE₂ := LftCtx.extend_eq_killSet Γ βs C₂
  have hlive : ∀ x, x ∈ (Γ.extendPre βs C₁).live → x ∈ (Γ.extendPre βs C₂).live := by
    intro x hx
    rw [LftCtx.mem_extendPre_live] at hx ⊢
    exact hx
  have hdP : ∀ x, x ∉ (Γ.extendPre βs C₁).live →
      LftDead (Γ.extend βs C₂) (some (.free x)) := by
    intro x hx
    rw [hE₂]
    refine LftDead.killSet_mono _ (.mem fun h => hx ?_)
    rw [LftCtx.mem_extendPre_live] at h ⊢
    exact h
  have hedge : ∀ u v, (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C₁).constraints →
      LftLe (Γ.extend βs C₂) (some (.free u)) (some (.free v)) := by
    intro u v huv
    rcases LftCtx.mem_extendPre_constraints huv with hΓ | ⟨⟨c, hcC, hcs, hcl⟩, _, _⟩
    · rw [hE₂]
      exact (LftLe.assum (Finset.mem_union_left _ hΓ)).killSet_mono _
    · have h := hsat c hcC
      rw [hcs, hcl] at h
      exact h
  have hlift : ∀ {a b : Option LftVar}, LftLe (Γ.extendPre βs C₁) a b →
      LftLe (Γ.extend βs C₂) a b := by
    intro a b h
    induction h with
    | refl heq => exact .refl heq
    | assum hc => exact hedge _ _ hc
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        cases hd with
        | mem hn => exact .deadLe (hdP _ hn)
        | empty => exact .deadLe .empty
  have hkilled : ∀ k ∈ Γ.extendKilled βs C₁, LftDead (Γ.extend βs C₂) (some (.free k)) := by
    intro k hk
    obtain ⟨_, c, hcC, hcs, hcl⟩ := LftCtx.mem_extendKilled.mp hk
    have hle := hsat c hcC
    rw [hcs] at hle
    refine LftDead.leDead ?_ hle
    generalize c.longer = l at hcl
    cases hcl with
    | mem hn => exact hdP _ hn
    | empty => exact .empty
  rw [LftCtx.extend_eq_killSet Γ βs C₁]
  refine ⟨fun c hcm => hedge _ _ (Finset.mem_filter.mp hcm).1, fun x hx => ?_⟩
  by_cases hxP : x ∈ (Γ.extendPre βs C₁).live
  · have hk : ∃ k ∈ Γ.extendKilled βs C₁,
        LftLe (Γ.extendPre βs C₁) (some (.free x)) (some (.free k)) :=
      Classical.byContradiction fun hn => hx (Finset.mem_filter.mpr ⟨hxP, hn⟩)
    obtain ⟨k, hkK, hle⟩ := hk
    exact LftDead.leDead (hkilled k hkK) (hlift hle)
  · exact hdP x hxP

/-! ### Peeling loan wrappers off a head -/

/-- The loan wrappers that a *left* rule of shared subtyping removes, peeled
    off down to a head (a function pointer or a shared borrow): a mutable loan
    of a dead lifetime (`SharedSubtype-MutableLoan-Dead-Left`), any shared loan
    (`SharedSubtype-SharedLoan-Left`), and a reserved loan whose loan lifetime
    is dead (shortened to `∅`, activated, and dropped). Proof-only. -/
def HeadPeelS (Γ : LftCtx) : Value → Value → Prop
  | .fnPtr n C τs τ, g => g = .fnPtr n C τs τ
  | .shrBorrow α τ, g => g = .shrBorrow α τ
  | .mutLoan α w, g => LftDead Γ α ∧ HeadPeelS Γ w g
  | .shrLoan _ w, g => HeadPeelS Γ w g
  | .resLoan _ _ _ β f, g => LftDead Γ β ∧ HeadPeelS Γ f g
  | _, _ => False

/-- `HeadPeelS` for regular subtyping at the shared-loan index `Α`: a shared
    loan is removed only if its lifetime is dead
    (`Subtype-SharedLoan-Dead-Left`) or below a member of `Α`
    (`Subtype-SharedLoan-Subsumed`). Proof-only. -/
def HeadPeelT (Γ : LftCtx) (Α : LftSet) : Value → Value → Prop
  | .fnPtr n C τs τ, g => g = .fnPtr n C τs τ
  | .shrBorrow α τ, g => g = .shrBorrow α τ
  | .mutLoan α w, g => LftDead Γ α ∧ HeadPeelT Γ Α w g
  | .shrLoan α w, g => (LftDead Γ α ∨ ∃ β ∈ Α, LftLe Γ α β) ∧ HeadPeelT Γ Α w g
  | .resLoan _ _ _ β f, g => LftDead Γ β ∧ HeadPeelT Γ Α f g
  | _, _ => False

theorem HeadPeelS.mono {Γ Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ') :
    ∀ {w g : Value}, HeadPeelS Γ w g → HeadPeelS Γ' w g
  | .fnPtr .., _, h => h
  | .shrBorrow .., _, h => h
  | .mutLoan _ w, _, h => ⟨hΓ.lftDead h.1, HeadPeelS.mono hΓ (w := w) h.2⟩
  | .shrLoan _ w, _, h => HeadPeelS.mono hΓ (w := w) h
  | .resLoan _ _ _ _ f, _, h => ⟨hΓ.lftDead h.1, HeadPeelS.mono hΓ (w := f) h.2⟩
  | .lit _, _, h | .var _, _, h | .tuple _, _, h | .mutBorrow .., _, h | .box _, _, h
  | .resBorrow .., _, h | .adt .., _, h | .cons .., _, h | .bot _, _, h
  | .symbolic .., _, h | .ifThenElse .., _, h => h.elim

theorem HeadPeelT.mono {Γ Γ' : LftCtx} {Α : LftSet} (hΓ : Ctx.Le Γ Γ') :
    ∀ {w g : Value}, HeadPeelT Γ Α w g → HeadPeelT Γ' Α w g
  | .fnPtr .., _, h => h
  | .shrBorrow .., _, h => h
  | .mutLoan _ w, _, h => ⟨hΓ.lftDead h.1, HeadPeelT.mono hΓ (w := w) h.2⟩
  | .shrLoan _ w, _, h =>
      ⟨h.1.imp hΓ.lftDead (fun ⟨β, hβ, hle⟩ => ⟨β, hβ, hΓ.lftLe hle⟩),
        HeadPeelT.mono hΓ (w := w) h.2⟩
  | .resLoan _ _ _ _ f, _, h => ⟨hΓ.lftDead h.1, HeadPeelT.mono hΓ (w := f) h.2⟩
  | .lit _, _, h | .var _, _, h | .tuple _, _, h | .mutBorrow .., _, h | .box _, _, h
  | .resBorrow .., _, h | .adt .., _, h | .cons .., _, h | .bot _, _, h
  | .symbolic .., _, h | .ifThenElse .., _, h => h.elim

theorem HeadPeelT.mono_alpha {Γ : LftCtx} {Α Α' : LftSet} (hΑ : Α ⊆ Α') :
    ∀ {w g : Value}, HeadPeelT Γ Α w g → HeadPeelT Γ Α' w g
  | .fnPtr .., _, h => h
  | .shrBorrow .., _, h => h
  | .mutLoan _ w, _, h => ⟨h.1, HeadPeelT.mono_alpha hΑ (w := w) h.2⟩
  | .shrLoan _ w, _, h =>
      ⟨h.1.imp id (fun ⟨β, hβ, hle⟩ => ⟨β, hΑ hβ, hle⟩), HeadPeelT.mono_alpha hΑ (w := w) h.2⟩
  | .resLoan _ _ _ _ f, _, h => ⟨h.1, HeadPeelT.mono_alpha hΑ (w := f) h.2⟩
  | .lit _, _, h | .var _, _, h | .tuple _, _, h | .mutBorrow .., _, h | .box _, _, h
  | .resBorrow .., _, h | .adt .., _, h | .cons .., _, h | .bot _, _, h
  | .symbolic .., _, h | .ifThenElse .., _, h => h.elim

/-- A shared loan of the target that is itself removable may be dropped from
    the index. -/
theorem HeadPeelT.of_insert {Γ : LftCtx} {Α : LftSet} {β : Option LftVar}
    (hβ : LftDead Γ β ∨ ∃ β' ∈ Α, LftLe Γ β β') :
    ∀ {w g : Value}, HeadPeelT Γ (insert β Α) w g → HeadPeelT Γ Α w g
  | .fnPtr .., _, h => h
  | .shrBorrow .., _, h => h
  | .mutLoan _ w, _, h => ⟨h.1, HeadPeelT.of_insert hβ (w := w) h.2⟩
  | .shrLoan α w, _, h => by
      refine ⟨?_, HeadPeelT.of_insert hβ (w := w) h.2⟩
      rcases h.1 with hd | ⟨γ, hγ, hle⟩
      · exact .inl hd
      · rcases Finset.mem_insert.mp hγ with rfl | hγ
        · rcases hβ with hd | ⟨β', hβ', hle'⟩
          · exact .inl (hd.leDead hle)
          · exact .inr ⟨β', hβ', .trans hle hle'⟩
        · exact .inr ⟨γ, hγ, hle⟩
  | .resLoan _ _ _ _ f, _, h => ⟨h.1, HeadPeelT.of_insert hβ (w := f) h.2⟩
  | .lit _, _, h | .var _, _, h | .tuple _, _, h | .mutBorrow .., _, h | .box _, _, h
  | .resBorrow .., _, h | .adt .., _, h | .cons .., _, h | .bot _, _, h
  | .symbolic .., _, h | .ifThenElse .., _, h => h.elim

/-! ### The premises of the function-pointer rules -/

/-- The premises of `SharedSubtype-FnPtr` for
    `fn<n>{C}(τ⃗) → τ ≤ fn<n>{C'}(τ⃗') → τ'`. Proof-only. -/
def FnPtrPremS (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (C : List LftVarConstraint) (τs : List Value) (τ : Value)
    (C' : List LftVarConstraint) (τs' : List Value) (τ' : Value) : Prop :=
  ∃ (hlen : τs.length = τs'.length) (L : Finset Lifetime),
    (∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openBody (βs.map some) C)) ∧
    (∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      ∀ k (hk : k < τs.length),
        SharedSubtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C'))
          (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some))) ∧
    (∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      SharedSubtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C'))
        (τ.openBody (βs.map some)) (τ'.openBody (βs.map some)))

/-- The premises of `Subtype-FnPtr` (the opened comparisons are regular
    subtyping at `∅`). Proof-only. -/
def FnPtrPremT (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (C : List LftVarConstraint) (τs : List Value) (τ : Value)
    (C' : List LftVarConstraint) (τs' : List Value) (τ' : Value) : Prop :=
  ∃ (hlen : τs.length = τs'.length) (L : Finset Lifetime),
    (∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openBody (βs.map some) C)) ∧
    (∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      ∀ k (hk : k < τs.length),
        Subtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C')) ∅
          (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some))) ∧
    (∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L) →
      Subtype D Δ (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C')) ∅
        (τ.openBody (βs.map some)) (τ'.openBody (βs.map some)))

/-- Two heads related by shared subtyping: equal, or two function pointers
    related by the premises of `SharedSubtype-FnPtr`, or two shared borrows
    related by the premises of `SharedSubtype-SharedBorrow`. Proof-only. -/
def HeadRelS (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (f g : Value) : Prop :=
  f = g ∨
    (∃ n C τs τ C' τs' τ', f = .fnPtr n C τs τ ∧ g = .fnPtr n C' τs' τ' ∧
      FnPtrPremS D Δ Γ n C τs τ C' τs' τ') ∨
    (∃ α β τ τ', f = .shrBorrow α τ ∧ g = .shrBorrow β τ' ∧ LftGe Γ α β ∧
      SharedSubtype D Δ Γ τ τ')

/-- `HeadRelS` for regular subtyping (`Subtype-FnPtr`; `Subtype-SharedBorrow`
    has a shared premise). Proof-only. -/
def HeadRelT (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (f g : Value) : Prop :=
  f = g ∨
    (∃ n C τs τ C' τs' τ', f = .fnPtr n C τs τ ∧ g = .fnPtr n C' τs' τ' ∧
      FnPtrPremT D Δ Γ n C τs τ C' τs' τ') ∨
    (∃ α β τ τ', f = .shrBorrow α τ ∧ g = .shrBorrow β τ' ∧ LftGe Γ α β ∧
      SharedSubtype D Δ Γ τ τ')

section Prem

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- Fresh lifetimes outside `L ∪ Γ.live` are outside `L` and fresh in `Γ`. -/
private theorem fresh_union {Γ : LftCtx} {L : Finset Lifetime} {βs : List Lifetime}
    (h : ∀ β ∈ βs, β ∉ L ∪ Γ.live) : (∀ β ∈ βs, β ∉ L) ∧ (∀ β ∈ βs, β ∉ Γ.live) :=
  ⟨fun β hβ hL => h β hβ (Finset.mem_union_left _ hL),
    fun β hβ hΓ => h β hβ (Finset.mem_union_right _ hΓ)⟩

/-- Fresh lifetimes outside `L₁ ∪ L₂` are outside both. -/
private theorem fresh_union₂ {L₁ L₂ : Finset Lifetime} {βs : List Lifetime}
    (h : ∀ β ∈ βs, β ∉ L₁ ∪ L₂) : (∀ β ∈ βs, β ∉ L₁) ∧ (∀ β ∈ βs, β ∉ L₂) :=
  ⟨fun β hβ hL => h β hβ (Finset.mem_union_left _ hL),
    fun β hβ hL => h β hβ (Finset.mem_union_right _ hL)⟩

theorem FnPtrPremS.mono {Γ Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ') {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : FnPtrPremS D Δ Γ n C τs τ C' τs' τ') : FnPtrPremS D Δ Γ' n C τs τ C' τs' τ' := by
  obtain ⟨hlen, L, hC, hargs, hres⟩ := h
  have hext : ∀ βs : List Lifetime, (∀ β ∈ βs, β ∉ L ∪ Γ.live) →
      Ctx.Le (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C'))
        (Γ'.extend βs (LftVarConstraint.openBody (βs.map some) C')) :=
    fun βs hβ => LftCtx.extend_le hΓ.1 hΓ.2 (fresh_union hβ).2
  refine ⟨hlen, L ∪ Γ.live, fun βs hl hnd hβ c hc => ?_, fun βs hl hnd hβ k hk => ?_,
    fun βs hl hnd hβ => ?_⟩
  · exact (hext βs hβ).lftLe (hC βs hl hnd (fresh_union hβ).1 c hc)
  · exact (hargs βs hl hnd (fresh_union hβ).1 k hk).mono (hext βs hβ)
  · exact (hres βs hl hnd (fresh_union hβ).1).mono (hext βs hβ)

theorem FnPtrPremT.mono {Γ Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ') {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    (h : FnPtrPremT D Δ Γ n C τs τ C' τs' τ') : FnPtrPremT D Δ Γ' n C τs τ C' τs' τ' := by
  obtain ⟨hlen, L, hC, hargs, hres⟩ := h
  have hext : ∀ βs : List Lifetime, (∀ β ∈ βs, β ∉ L ∪ Γ.live) →
      Ctx.Le (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C'))
        (Γ'.extend βs (LftVarConstraint.openBody (βs.map some) C')) :=
    fun βs hβ => LftCtx.extend_le hΓ.1 hΓ.2 (fresh_union hβ).2
  refine ⟨hlen, L ∪ Γ.live, fun βs hl hnd hβ c hc => ?_, fun βs hl hnd hβ k hk => ?_,
    fun βs hl hnd hβ => ?_⟩
  · exact (hext βs hβ).lftLe (hC βs hl hnd (fresh_union hβ).1 c hc)
  · exact (hargs βs hl hnd (fresh_union hβ).1 k hk).mono (hext βs hβ)
  · exact (hres βs hl hnd (fresh_union hβ).1).mono (hext βs hβ)

theorem FnPtrPremS.trans {Γ : LftCtx} {n : Nat}
    {C₁ C₂ C₃ : List LftVarConstraint} {τs₁ τs₂ τs₃ : List Value} {τ₁ τ₂ τ₃ : Value}
    (h₁ : FnPtrPremS D Δ Γ n C₁ τs₁ τ₁ C₂ τs₂ τ₂)
    (h₂ : FnPtrPremS D Δ Γ n C₂ τs₂ τ₂ C₃ τs₃ τ₃) :
    FnPtrPremS D Δ Γ n C₁ τs₁ τ₁ C₃ τs₃ τ₃ := by
  obtain ⟨hlen₁, L₁, hC₁, hargs₁, hres₁⟩ := h₁
  obtain ⟨hlen₂, L₂, hC₂, hargs₂, hres₂⟩ := h₂
  have hle : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L₁ ∪ L₂) →
      Ctx.Le (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C₂))
        (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C₃)) :=
    fun βs hl hnd hβ => LftCtx.extend_ctxLe_of_satisfies (hC₂ βs hl hnd (fresh_union₂ hβ).2)
  refine ⟨hlen₁.trans hlen₂, L₁ ∪ L₂, fun βs hl hnd hβ c hc => ?_,
    fun βs hl hnd hβ k hk => ?_, fun βs hl hnd hβ => ?_⟩
  · exact (hle βs hl hnd hβ).lftLe (hC₁ βs hl hnd (fresh_union₂ hβ).1 c hc)
  · exact .transRule (hargs₂ βs hl hnd (fresh_union₂ hβ).2 k (hlen₁ ▸ hk))
      ((hargs₁ βs hl hnd (fresh_union₂ hβ).1 k hk).mono (hle βs hl hnd hβ))
  · exact .transRule ((hres₁ βs hl hnd (fresh_union₂ hβ).1).mono (hle βs hl hnd hβ))
      (hres₂ βs hl hnd (fresh_union₂ hβ).2)

theorem FnPtrPremT.trans {Γ : LftCtx} {n : Nat}
    {C₁ C₂ C₃ : List LftVarConstraint} {τs₁ τs₂ τs₃ : List Value} {τ₁ τ₂ τ₃ : Value}
    (h₁ : FnPtrPremT D Δ Γ n C₁ τs₁ τ₁ C₂ τs₂ τ₂)
    (h₂ : FnPtrPremT D Δ Γ n C₂ τs₂ τ₂ C₃ τs₃ τ₃) :
    FnPtrPremT D Δ Γ n C₁ τs₁ τ₁ C₃ τs₃ τ₃ := by
  obtain ⟨hlen₁, L₁, hC₁, hargs₁, hres₁⟩ := h₁
  obtain ⟨hlen₂, L₂, hC₂, hargs₂, hres₂⟩ := h₂
  have hle : ∀ βs : List Lifetime, βs.length = n → βs.Nodup → (∀ β ∈ βs, β ∉ L₁ ∪ L₂) →
      Ctx.Le (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C₂))
        (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C₃)) :=
    fun βs hl hnd hβ => LftCtx.extend_ctxLe_of_satisfies (hC₂ βs hl hnd (fresh_union₂ hβ).2)
  refine ⟨hlen₁.trans hlen₂, L₁ ∪ L₂, fun βs hl hnd hβ c hc => ?_,
    fun βs hl hnd hβ k hk => ?_, fun βs hl hnd hβ => ?_⟩
  · exact (hle βs hl hnd hβ).lftLe (hC₁ βs hl hnd (fresh_union₂ hβ).1 c hc)
  · exact .transRule (hargs₂ βs hl hnd (fresh_union₂ hβ).2 k (hlen₁ ▸ hk))
      ((hargs₁ βs hl hnd (fresh_union₂ hβ).1 k hk).mono (hle βs hl hnd hβ))
  · exact .transRule ((hres₁ βs hl hnd (fresh_union₂ hβ).1).mono (hle βs hl hnd hβ))
      (hres₂ βs hl hnd (fresh_union₂ hβ).2)

theorem HeadRelS.mono {Γ Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ') {f g : Value}
    (h : HeadRelS D Δ Γ f g) : HeadRelS D Δ Γ' f g := by
  rcases h with h | ⟨n, C, τs, τ, C', τs', τ', hf, hg, hp⟩ | ⟨α, β, τ, τ', hf, hg, hle, hs⟩
  · exact .inl h
  · exact .inr (.inl ⟨n, C, τs, τ, C', τs', τ', hf, hg, hp.mono hΓ⟩)
  · exact .inr (.inr ⟨α, β, τ, τ', hf, hg, hΓ.lftLe hle, hs.mono hΓ⟩)

theorem HeadRelT.mono {Γ Γ' : LftCtx} (hΓ : Ctx.Le Γ Γ') {f g : Value}
    (h : HeadRelT D Δ Γ f g) : HeadRelT D Δ Γ' f g := by
  rcases h with h | ⟨n, C, τs, τ, C', τs', τ', hf, hg, hp⟩ | ⟨α, β, τ, τ', hf, hg, hle, hs⟩
  · exact .inl h
  · exact .inr (.inl ⟨n, C, τs, τ, C', τs', τ', hf, hg, hp.mono hΓ⟩)
  · exact .inr (.inr ⟨α, β, τ, τ', hf, hg, hΓ.lftLe hle, hs.mono hΓ⟩)

theorem HeadRelS.trans {Γ : LftCtx} {f h g : Value}
    (h₁ : HeadRelS D Δ Γ f h) (h₂ : HeadRelS D Δ Γ h g) : HeadRelS D Δ Γ f g := by
  rcases h₁ with rfl | ⟨n, C, τs, τ, C', τs', τ', rfl, rfl, hp⟩ |
      ⟨α, β, τ, τ', rfl, rfl, hle, hs⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨n₂, C₂, τs₂, τ₂, C₃, τs₃, τ₃, he, rfl, hp₂⟩ |
        ⟨_, _, _, _, he, _, _, _⟩
    · exact .inr (.inl ⟨n, C, τs, τ, C', τs', τ', rfl, rfl, hp⟩)
    · simp only [Value.fnPtr.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact .inr (.inl ⟨n, C, τs, τ, C₃, τs₃, τ₃, rfl, rfl, hp.trans hp₂⟩)
    · cases he
  · rcases h₂ with rfl | ⟨_, _, _, _, _, _, _, he, _, _⟩ |
        ⟨α₂, β₂, τ₂, τ₃, he, rfl, hle₂, hs₂⟩
    · exact .inr (.inr ⟨α, β, τ, τ', rfl, rfl, hle, hs⟩)
    · cases he
    · simp only [Value.shrBorrow.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inr ⟨α, β₂, τ, τ₃, rfl, rfl, LftLe.trans hle₂ hle, .transRule hs hs₂⟩)

theorem HeadRelT.trans {Γ : LftCtx} {f h g : Value}
    (h₁ : HeadRelT D Δ Γ f h) (h₂ : HeadRelT D Δ Γ h g) : HeadRelT D Δ Γ f g := by
  rcases h₁ with rfl | ⟨n, C, τs, τ, C', τs', τ', rfl, rfl, hp⟩ |
      ⟨α, β, τ, τ', rfl, rfl, hle, hs⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨n₂, C₂, τs₂, τ₂, C₃, τs₃, τ₃, he, rfl, hp₂⟩ |
        ⟨_, _, _, _, he, _, _, _⟩
    · exact .inr (.inl ⟨n, C, τs, τ, C', τs', τ', rfl, rfl, hp⟩)
    · simp only [Value.fnPtr.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact .inr (.inl ⟨n, C, τs, τ, C₃, τs₃, τ₃, rfl, rfl, hp.trans hp₂⟩)
    · cases he
  · rcases h₂ with rfl | ⟨_, _, _, _, _, _, _, he, _, _⟩ |
        ⟨α₂, β₂, τ₂, τ₃, he, rfl, hle₂, hs₂⟩
    · exact .inr (.inr ⟨α, β, τ, τ', rfl, rfl, hle, hs⟩)
    · cases he
    · simp only [Value.shrBorrow.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inr (.inr ⟨α, β₂, τ, τ₃, rfl, rfl, LftLe.trans hle₂ hle, .transRule hs hs₂⟩)

end Prem

/-! ### The inversion -/

set_option hygiene false in
/-- A target that does not peel to a head: the claim is vacuous. -/
local macro "head_vacuous" : tactic => `(tactic| (
    intro g hg
    subst_vars
    simp only [HeadPeelS, HeadPeelT] at hg))

/-- **Inversion of shared subtyping at a head.** If the target peels to a head
    `g`, the source peels to a head `f` related to `g` by `HeadRelS`. -/
theorem SharedSubtype.headRel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {x y : Value}
    (h : SharedSubtype D Δ Γ x y) :
    ∀ g, HeadPeelS Γ y g → ∃ f, HeadPeelS Γ x f ∧ HeadRelS D Δ Γ f g := by
  induction h using SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | covariant => trivial
  | contravariant => trivial
  | invariant => trivial
  | fnPtr hsource htarget hlen L hC hargs hres =>
      intro g hg
      subst hsource htarget
      simp only [HeadPeelS] at hg
      subst hg
      exact ⟨_, rfl, .inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, hlen, L, hC, hargs, hres⟩)⟩
  | transRule _ _ ih₀₁ ih₁₂ =>
      intro g hg
      obtain ⟨m, hm, hr₂⟩ := ih₁₂ g hg
      obtain ⟨f, hf, hr₁⟩ := ih₀₁ m hm
      exact ⟨f, hf, hr₁.trans hr₂⟩
  | refl heq =>
      intro g hg
      subst heq
      exact ⟨g, hg, .inl rfl⟩
  | literalValue =>
      intro g hg
      subst_vars
      simp only [Literal.Val.toType, HeadPeelS] at hg
  | symbolicElim => head_vacuous
  | symbolicSubtype => head_vacuous
  | ifThenElse => head_vacuous
  | bot => head_vacuous
  | mutLoanRight hsource htarget _ ihInner =>
      intro g hg
      subst hsource htarget
      obtain ⟨hd, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihInner g (hg.mono (Ctx.Le.kill_self _ _))
      exact ⟨f, hf.mono (Ctx.Le.kill_dead hd), hr.mono (Ctx.Le.kill_dead hd)⟩
  | shrLoanRight hsource htarget _ ihInner =>
      intro g hg
      subst hsource htarget
      exact ihInner g hg
  | resLoanDeadRight hsource htarget =>
      intro g hg
      subst hsource htarget
      exact ⟨g, hg, .inl rfl⟩
  | resBorrowRight => head_vacuous
  | resLoan hsource htarget _ hb _ _ _ _ ihF =>
      intro g hg
      subst hsource htarget
      obtain ⟨hd, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihF g hg
      exact ⟨f, ⟨hd.leDead hb, hf⟩, hr⟩
  | resBorrow => head_vacuous
  | resLoanActivate hsource htarget =>
      intro g hg
      subst hsource htarget
      exact ⟨g, hg, .inl rfl⟩
  | resBorrowActivate => head_vacuous
  | mutBorrow => head_vacuous
  | shrBorrow hsource htarget hα hcurrent =>
      intro g hg
      subst hsource htarget
      simp only [HeadPeelS] at hg
      subst hg
      exact ⟨_, rfl, .inr (.inr ⟨_, _, _, _, rfl, rfl, hα, hcurrent⟩)⟩
  | mutLoan hsource htarget hα _ ihCurrent =>
      intro g hg
      subst hsource htarget
      obtain ⟨hd, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihCurrent g hg
      exact ⟨f, ⟨hd.leDead hα, hf⟩, hr⟩
  | shrLoan hsource htarget _ ihCurrent =>
      intro g hg
      subst hsource htarget
      exact ihCurrent g hg
  | box => head_vacuous
  | tuple => head_vacuous
  | mutLoanDeadLeft hsource htarget hdead _ ihCurrent =>
      intro g hg
      subst hsource htarget
      obtain ⟨f, hf, hr⟩ := ihCurrent g hg
      exact ⟨f, ⟨hdead, hf⟩, hr⟩
  | shrLoanLeft hsource htarget _ ihCurrent =>
      intro g hg
      subst hsource htarget
      exact ihCurrent g hg
  | adt => head_vacuous
  | cons => head_vacuous
  | consAdt => head_vacuous
  | adtStruct => head_vacuous

/-- **Inversion of subtyping at a head.** If the target peels to a head `g`
    (at the shared-loan index `Α`), the source peels to a head `f` related to
    `g` by `HeadRelT`. -/
theorem Subtype.headRel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {x y : Value} (h : Subtype D Δ Γ Α x y) :
    ∀ g, HeadPeelT Γ Α y g → ∃ f, HeadPeelT Γ Α x f ∧ HeadRelT D Δ Γ f g := by
  induction h using Subtype.recSub (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True) with
  | covariant => trivial
  | contravariant => trivial
  | invariant => trivial
  | fVar => trivial
  | fBox => trivial
  | fTuple => trivial
  | fLit => trivial
  | fMutBorrow => trivial
  | fShrBorrow => trivial
  | fMutLoan => trivial
  | fShrLoan => trivial
  | fResBorrow => trivial
  | fResLoan => trivial
  | fAdt => trivial
  | fCons => trivial
  | fStruct => trivial
  | fBot => trivial
  | fFnPtr => trivial
  | fSymbolic => trivial
  | fIfThenElse => trivial
  | fnPtr hsource htarget hlen L hC hargs hres =>
      intro g hg
      subst hsource htarget
      simp only [HeadPeelT] at hg
      subst hg
      exact ⟨_, rfl, .inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, hlen, L, hC, hargs, hres⟩)⟩
  | transRule _ _ ih₀₁ ih₁₂ =>
      intro g hg
      obtain ⟨m, hm, hr₂⟩ := ih₁₂ g hg
      obtain ⟨f, hf, hr₁⟩ := ih₀₁ m hm
      exact ⟨f, hf, hr₁.trans hr₂⟩
  | refl heq =>
      intro g hg
      subst heq
      exact ⟨g, hg, .inl rfl⟩
  | literalValue =>
      intro g hg
      subst_vars
      simp only [Literal.Val.toType, HeadPeelT] at hg
  | symbolicElim => head_vacuous
  | symbolicSubtype => head_vacuous
  | ifThenElse => head_vacuous
  | bot => head_vacuous
  | mutLoanRight hsource htarget _ _ ihInner =>
      intro g hg
      subst hsource htarget
      obtain ⟨hd, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihInner g (hg.mono (Ctx.Le.kill_self _ _))
      exact ⟨f, hf.mono (Ctx.Le.kill_dead hd), hr.mono (Ctx.Le.kill_dead hd)⟩
  | mutLoanSame hsource htarget _ ihInner =>
      intro g hg
      subst hsource htarget
      exact ihInner g hg.2
  | shrLoanRight hsource htarget _ ihInner =>
      intro g hg
      subst hsource htarget
      obtain ⟨hα, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihInner g (hg.mono_alpha (Finset.subset_insert _ _))
      exact ⟨f, hf.of_insert hα, hr⟩
  | resLoanDeadRight hsource htarget =>
      intro g hg
      subst hsource htarget
      exact ⟨g, hg, .inl rfl⟩
  | resBorrowRight => head_vacuous
  | resLoan hsource htarget _ hb _ _ _ _ _ ihF =>
      intro g hg
      subst hsource htarget
      obtain ⟨hd, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihF g hg
      exact ⟨f, ⟨hd.leDead hb, hf⟩, hr⟩
  | resBorrow => head_vacuous
  | resLoanActivate hsource htarget =>
      intro g hg
      subst hsource htarget
      exact ⟨g, hg, .inl rfl⟩
  | resBorrowActivate => head_vacuous
  | shrLoanSubsumed hsource htarget hβ hle _ ihCurrent =>
      intro g hg
      subst hsource htarget
      obtain ⟨f, hf, hr⟩ := ihCurrent g hg
      exact ⟨f, ⟨.inr ⟨_, hβ, hle⟩, hf⟩, hr⟩
  | mutBorrow => head_vacuous
  | shrBorrow hsource htarget hα hcurrent =>
      intro g hg
      subst hsource htarget
      simp only [HeadPeelT] at hg
      subst hg
      exact ⟨_, rfl, .inr (.inr ⟨_, _, _, _, rfl, rfl, hα, hcurrent⟩)⟩
  | mutLoan hsource htarget hα _ ihCurrent =>
      intro g hg
      subst hsource htarget
      obtain ⟨hd, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihCurrent g hg
      exact ⟨f, ⟨hd.leDead hα, hf⟩, hr⟩
  | shrLoan hsource htarget hα _ ihCurrent =>
      intro g hg
      subst hsource htarget
      obtain ⟨hβ, hg⟩ := hg
      obtain ⟨f, hf, hr⟩ := ihCurrent g (hg.mono_alpha (Finset.subset_insert _ _))
      refine ⟨f, ⟨?_, hf.of_insert hβ⟩, hr⟩
      rcases hβ with hd | ⟨β', hβ', hle⟩
      · exact .inl (hd.leDead hα)
      · exact .inr ⟨β', hβ', .trans hα hle⟩
  | box => head_vacuous
  | tuple => head_vacuous
  | mutLoanDeadLeft hsource htarget hdead _ ihCurrent =>
      intro g hg
      subst hsource htarget
      obtain ⟨f, hf, hr⟩ := ihCurrent g hg
      exact ⟨f, ⟨hdead, hf⟩, hr⟩
  | shrLoanDeadLeft hsource htarget hdead _ ihCurrent =>
      intro g hg
      subst hsource htarget
      obtain ⟨f, hf, hr⟩ := ihCurrent g hg
      exact ⟨f, ⟨.inl hdead, hf⟩, hr⟩
  | adt => head_vacuous
  | cons => head_vacuous
  | consAdt => head_vacuous
  | adtStruct => head_vacuous

/-! ### F-open: function pointers and shared borrows -/

section Open

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **F-open (shared).** Shared subtyping between two function pointers,
    through any derivation, relates equal pointers or satisfies the premises of
    `SharedSubtype-FnPtr`. -/
theorem SharedSubtype.fnPtr_open {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      n = n' ∧ FnPtrPremS D Δ Γ n C τs τ C' τs' τ' := by
  obtain ⟨f, hf, hr⟩ := h.headRel _ rfl
  simp only [HeadPeelS] at hf
  subst hf
  rcases hr with he | ⟨_, _, _, _, _, _, _, hf, hg, hp⟩ | ⟨_, _, _, _, hf, _, _, _⟩
  · exact .inl he
  · simp only [Value.fnPtr.injEq] at hf hg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hg
    exact .inr ⟨rfl, hp⟩
  · cases hf

/-- **F-open (regular).** Subtyping between two function pointers, through any
    derivation and at any shared-loan index, relates equal pointers or
    satisfies the premises of `Subtype-FnPtr`. -/
theorem Subtype.fnPtr_open {Α : LftSet} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    Value.fnPtr n C τs τ = .fnPtr n' C' τs' τ' ∨
      n = n' ∧ FnPtrPremT D Δ Γ n C τs τ C' τs' τ' := by
  obtain ⟨f, hf, hr⟩ := h.headRel _ rfl
  simp only [HeadPeelT] at hf
  subst hf
  rcases hr with he | ⟨_, _, _, _, _, _, _, hf, hg, hp⟩ | ⟨_, _, _, _, hf, _, _, _⟩
  · exact .inl he
  · simp only [Value.fnPtr.injEq] at hf hg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hg
    exact .inr ⟨rfl, hp⟩
  · cases hf

/-- The premises of `SharedSubtype-FnPtr` hold reflexively between a function
    pointer closed outside its layout annotations and itself. -/
theorem FnPtrPremS.refl {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (hl : (Value.fnPtr n C τs τ).LCv []) : FnPtrPremS D Δ Γ n C τs τ C τs τ :=
  ⟨rfl, ∅, fun _ hlen _ _ => LftCtx.extend_satisfiesList_openBody Γ hl.1 hlen,
    fun _ _ _ _ _ _ => .refl rfl, fun _ _ _ _ => .refl rfl⟩

/-- The premises of `Subtype-FnPtr` hold reflexively between a function
    pointer closed outside its layout annotations and itself. -/
theorem FnPtrPremT.refl {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (hl : (Value.fnPtr n C τs τ).LCv []) : FnPtrPremT D Δ Γ n C τs τ C τs τ :=
  ⟨rfl, ∅, fun _ hlen _ _ => LftCtx.extend_satisfiesList_openBody Γ hl.1 hlen,
    fun _ _ _ _ _ _ => .refl rfl, fun _ _ _ _ => .refl rfl⟩

/-- **F-open (shared), closed source.** Between function pointers whose source
    is closed outside its layout annotations, shared subtyping holds exactly
    when the premises of `SharedSubtype-FnPtr` do. -/
theorem SharedSubtype.fnPtr_open_of_LCv {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} (hl : (Value.fnPtr n C τs τ).LCv [])
    (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    n = n' ∧ FnPtrPremS D Δ Γ n C τs τ C' τs' τ' := by
  rcases h.fnPtr_open with he | h
  · simp only [Value.fnPtr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨rfl, .refl hl⟩
  · exact h

/-- **F-open (regular), closed source.** -/
theorem Subtype.fnPtr_open_of_LCv {Α : LftSet} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} (hl : (Value.fnPtr n C τs τ).LCv [])
    (h : Subtype D Δ Γ Α (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ')) :
    n = n' ∧ FnPtrPremT D Δ Γ n C τs τ C' τs' τ' := by
  rcases h.fnPtr_open with he | h
  · simp only [Value.fnPtr.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨rfl, .refl hl⟩
  · exact h

/-- Inversion of shared subtyping between shared borrows, through any
    derivation: `SharedSubtype-SharedBorrow`'s premises. -/
theorem SharedSubtype.shrBorrow_open {α β : Option LftVar} {τ τ' : Value}
    (h : SharedSubtype D Δ Γ (.shrBorrow α τ) (.shrBorrow β τ')) :
    LftGe Γ α β ∧ SharedSubtype D Δ Γ τ τ' := by
  obtain ⟨f, hf, hr⟩ := h.headRel _ rfl
  simp only [HeadPeelS] at hf
  subst hf
  rcases hr with he | ⟨_, _, _, _, _, _, _, hf, _, _⟩ | ⟨_, _, _, _, hf, hg, hle, hs⟩
  · simp only [Value.shrBorrow.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨.refl rfl, .refl rfl⟩
  · cases hf
  · simp only [Value.shrBorrow.injEq] at hf hg
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨hle, hs⟩

/-- Inversion of subtyping between shared borrows, through any derivation and
    at any shared-loan index: `Subtype-SharedBorrow`'s premises. -/
theorem Subtype.shrBorrow_open {Α : LftSet} {α β : Option LftVar} {τ τ' : Value}
    (h : Subtype D Δ Γ Α (.shrBorrow α τ) (.shrBorrow β τ')) :
    LftGe Γ α β ∧ SharedSubtype D Δ Γ τ τ' := by
  obtain ⟨f, hf, hr⟩ := h.headRel _ rfl
  simp only [HeadPeelT] at hf
  subst hf
  rcases hr with he | ⟨_, _, _, _, _, _, _, hf, _, _⟩ | ⟨_, _, _, _, hf, hg, hle, hs⟩
  · simp only [Value.shrBorrow.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨.refl rfl, .refl rfl⟩
  · cases hf
  · simp only [Value.shrBorrow.injEq] at hf hg
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨hle, hs⟩

end Open

end BorrowCheck.BC

end
