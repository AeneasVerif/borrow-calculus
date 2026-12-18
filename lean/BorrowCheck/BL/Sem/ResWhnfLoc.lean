module

public import BorrowCheck.BL.Sem.ResLawsLoc

@[expose] public section

/-! L4: head-normality through an unfolding. UNF-FLAT's `Res.whnf` fails at a head-normal source (a dead owner
    over a silent continuation whose dead claim has a silent promise: `res_whnf_fails`); it holds at a deeply
    normal source with no pin on top (`ResLaws.whnf_dnf`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

open Islands2 (Codes Laws)

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- The core's `Res` does not keep head-normality: `σ` is head-normal, not a loan on top and stripped, its
    unfolding through a logged dead claim is not head-normal. -/
theorem res_whnf_fails (k : K) (C P : Share CAtom K B) (e t : Slot) (ℓ : Loc) :
    let d : CAtom → Bool := fun _ => true
    let σ : Share CAtom K B := .life (.edit C P) e (.life .none t (.none (Share.val (A := CAtom) (B := B) k).layout))
    let R : Share CAtom K B := .life (.edit C P) e (.val k)
    Res (fun s c => s = t ∧ c = (.val k, ℓ)) (fun _ => True) (σ, ℓ) R ∧
      σ.Whnf d ∧ ¬ σ.LoanTop d ∧ RawI.stripD d σ = σ.unpin ∧ ¬ R.Whnf d := by
  refine ⟨.editD trivial .keep (.claim trivial ⟨rfl, rfl⟩ rfl (by simp) rfl .keep), ?_, ?_, ?_, ?_⟩
  · simp [Share.Whnf, Share.silent, Share.OwnerGap]
  · simp [Share.LoanTop, Share.unpin]
  · simp [RawI.stripD, Share.silent, Share.unpin]
  · simp [Share.Whnf, Share.Surface, Share.silent]

theorem unpin_of_not_pin {σ : Share CAtom K B} (hp : ∀ x τ, σ ≠ .pin x τ) : σ.unpin = σ := by
  cases σ with
  | pin x τ => exact absurd rfl (hp x τ)
  | _ => rfl

namespace ResLaws

variable {unf : UnfR Loc K B} [ResLaws unf] {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem dnf_not_loanTop {d : CAtom → Bool} {σ : Share CAtom K B} (hp : ∀ x τ, σ ≠ .pin x τ)
    (hn : σ.dnf d = true) : ¬ σ.LoanTop d := by
  cases σ with
  | pin x τ => exact absurd rfl (hp x τ)
  | life π a κ =>
    cases π <;> simp_all [Share.LoanTop, Share.unpin, Share.dnf]
  | _ => simp [Share.LoanTop, Share.unpin]

theorem dnf_stripped {d : CAtom → Bool} {σ : Share CAtom K B} (hp : ∀ x τ, σ ≠ .pin x τ)
    (hn : σ.dnf d = true) : RawI.stripD d σ = σ := by
  cases σ with
  | pin x τ => exact absurd rfl (hp x τ)
  | life π a κ =>
    cases π with
    | edit C P =>
      cases κ with
      | none L₀ => simp [RawI.stripD, Share.silent]
      | _ => simp_all [RawI.stripD, Share.dnf]
    | _ => rfl
  | _ => rfl

/-- UNF-FLAT's `Res.whnf`, at a deeply normal source with no pin on top. -/
theorem whnf_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {R : Share CAtom K B × Loc} (hp : ∀ x τ, σ ≠ .pin x τ) (hn : σ.dnf d = true) (hw : σ.Whnf d)
    (h : unf L D (σ, ℓ) R) : R.1.Whnf d := by
  have hs := srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h
  cases σ with
  | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ => rw [show R.1 = _ from hs]; exact hw
  | pin x τ => exact absurd rfl (hp x τ)
  | ex ats σ' =>
    rcases hs with e | ⟨_, _, _, _, _, e, -⟩ <;> rw [e]
    · exact hw
    · simp [Share.Whnf, Share.Surface, Share.OwnerGap]
  | tuple σs =>
    obtain ⟨ρs, e, -⟩ := hs; rw [e]; simp [Share.Whnf, Share.Surface, Share.OwnerGap]
  | variant b alts =>
    rcases hs with e | ⟨_, _, _, _, e, -⟩ <;> rw [e] <;> simp [Share.Whnf, Share.Surface, Share.OwnerGap]
  | ptr b X =>
    rcases inv_ptr h with e | ⟨_, _, _, _, _, _, e, _⟩ <;> rw [e] <;> simp [Share.Whnf, Share.Surface, Share.OwnerGap]
  | life π a κ =>
    cases π with
    | none => rw [hs.2]; exact hw
    | «show» =>
      obtain ⟨ha, ρ, e, -⟩ := hs; rw [e]; simp [Share.Whnf, Share.Surface, Share.OwnerGap, ha]
    | edit C P =>
      rcases hs with ⟨ha, R_C, e, -⟩ | ⟨ha, -, R_C, R_κ, e, -, hκ⟩
      · rw [e]
        simp only [Share.Whnf, Share.Surface, Share.OwnerGap, ha] at hw ⊢
        exact hw
      · cases κ with
        | none L₀ =>
          have := inv_noneLeaf hκ; simp only [Prod.mk.injEq] at this; rw [e, this.1]; exact hw
        | _ => simp_all [Share.dnf]
    | read ρ =>
      rcases hs with e | ⟨ρ', L₀, rfl, e, -⟩ <;> rw [e]
      · exact hw
      · simp [Share.Whnf, Share.Surface, Share.OwnerGap, Share.silent] at hw ⊢

theorem dnf_unpinU {d : CAtom → Bool} : ∀ σ : Share CAtom K B, σ.unpin.dnf d = σ.dnf d
  | .pin x σ => by simp only [Share.unpin, Share.dnf]; exact dnf_unpinU σ
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => rfl

theorem dnf_not_loanTopU {d : CAtom → Bool} {σ : Share CAtom K B} (hn : σ.dnf d = true) : ¬ σ.LoanTop d :=
  fun h => dnf_not_loanTop (unpin_not_pin σ) ((dnf_unpinU σ).trans hn) (loanTop_unpin.mpr h)

/-- A void unfolding comes from a void deeply normal source. -/
theorem void_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {R : Share CAtom K B × Loc} (hp : ∀ x τ, σ ≠ .pin x τ) (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) R)
    (hv : R.1.Void) : σ.Void := by
  have hs := srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h
  cases σ with
  | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ => rw [show R.1 = _ from hs] at hv; exact hv
  | pin x τ => exact absurd rfl (hp x τ)
  | ex ats σ' =>
    rcases hs with e | ⟨_, _, _, _, _, e, -⟩ <;> rw [e] at hv
    · exact hv
    · exact hv.elim
  | tuple σs => obtain ⟨ρs, e, -⟩ := hs; rw [e] at hv; exact hv.elim
  | variant b alts =>
    rcases hs with e | ⟨_, _, _, -, e, -⟩ <;> rw [e] at hv
    · exact hv
    · exact hv.elim
  | ptr b X =>
    rcases inv_ptr h with e | ⟨_, _, _, _, _, _, e, _⟩ <;> rw [e] at hv <;> exact hv.elim
  | life π a κ =>
    cases π with
    | none => rw [hs.2] at hv; exact hv
    | «show» => obtain ⟨-, ρ, e, -⟩ := hs; rw [e] at hv; exact hv.elim
    | edit C P =>
      rcases hs with ⟨-, R_C, e, -⟩ | ⟨-, -, R_C, R_κ, e, -⟩ <;> rw [e] at hv <;> exact hv.elim
    | read ρ =>
      rcases hs with e | ⟨ρ', L₀, rfl, e, -⟩ <;> rw [e] at hv
      · exact hv
      · exact hv.elim

/-- A value-leaf unfolding comes from the same value leaf. -/
theorem val_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {k : K} (hp : ∀ x τ, σ ≠ .pin x τ) (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) (.val k, ℓ)) : σ = .val k := by
  have hs := srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h
  cases σ with
  | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ => exact (show (Share.val k : Share CAtom K B) = _ from hs).symm
  | pin x τ => exact absurd rfl (hp x τ)
  | ex ats σ' => rcases hs with e | ⟨_, _, _, _, _, e, -⟩ <;> cases e
  | tuple σs => obtain ⟨ρs, e, -⟩ := hs; cases e
  | variant b alts => rcases hs with e | ⟨_, _, _, -, e, -⟩ <;> cases e
  | ptr b X => rcases inv_ptr h with e | ⟨_, _, _, _, _, _, e, _⟩ <;> cases e
  | life π a κ =>
    cases π with
    | none => cases hs.2
    | «show» => obtain ⟨-, ρ, e, -⟩ := hs; cases e
    | edit C P => rcases hs with ⟨-, R_C, e, -⟩ | ⟨-, -, R_C, R_κ, e, -⟩ <;> cases e
    | read ρ => rcases hs with e | ⟨ρ', L₀, rfl, e, -⟩ <;> cases e

/-- A variant unfolding comes from a variant with the same shape. -/
theorem variant_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {b : B} {alts : List (Nat × List (Share CAtom K B))} {R : Share CAtom K B × Loc} (hp : ∀ x τ, σ ≠ .pin x τ)
    (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) R) (hR : R.1 = .variant b alts) : ∃ alts', σ = .variant b alts' := by
  have hs := srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h
  cases σ with
  | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ =>
    rw [show R.1 = _ from hs] at hR; cases hR
  | pin x τ => exact absurd rfl (hp x τ)
  | ex ats σ' => rcases hs with e | ⟨_, _, _, _, _, e, -⟩ <;> rw [e] at hR <;> cases hR
  | tuple σs => obtain ⟨ρs, e, -⟩ := hs; rw [e] at hR; cases hR
  | variant b' alts' =>
    rcases hs with e | ⟨_, _, _, -, e, -⟩ <;> rw [e] at hR <;> cases hR <;> exact ⟨_, rfl⟩
  | ptr b X => rcases inv_ptr h with e | ⟨_, _, _, _, _, _, e, _⟩ <;> rw [e] at hR <;> cases hR
  | life π a κ =>
    cases π with
    | none => rw [hs.2] at hR; cases hR
    | «show» => obtain ⟨-, ρ, e, -⟩ := hs; rw [e] at hR; cases hR
    | edit C P => rcases hs with ⟨-, R_C, e, -⟩ | ⟨-, -, R_C, R_κ, e, -⟩ <;> rw [e] at hR <;> cases hR
    | read ρ => rcases hs with e | ⟨ρ', L₀, rfl, e, -⟩ <;> rw [e] at hR <;> cases hR

/-- An existential-packing unfolding comes from an existential packing with the same witness atoms. -/
theorem ex_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {ats : List CAtom} {τ : Share CAtom K B} {R : Share CAtom K B × Loc} (hp : ∀ x υ, σ ≠ .pin x υ)
    (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) R) (hR : R.1 = .ex ats τ) : ∃ τ', σ = .ex ats τ' := by
  have hs := srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h
  cases σ with
  | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ =>
    rw [show R.1 = _ from hs] at hR; cases hR
  | pin x υ => exact absurd rfl (hp x υ)
  | tuple σs => obtain ⟨ρs, e, -⟩ := hs; rw [e] at hR; cases hR
  | variant b' alts' => rcases hs with e | ⟨_, _, _, -, e, -⟩ <;> rw [e] at hR <;> cases hR
  | ptr b X => rcases inv_ptr h with e | ⟨_, _, _, _, _, _, e, _⟩ <;> rw [e] at hR <;> cases hR
  | ex ats' σ' =>
    rcases hs with e | ⟨_, _, _, _, _, e, -⟩ <;> rw [e] at hR <;> cases hR <;> exact ⟨_, rfl⟩
  | life π a κ =>
    cases π with
    | none => rw [hs.2] at hR; cases hR
    | «show» => obtain ⟨-, ρ, e, -⟩ := hs; rw [e] at hR; cases hR
    | edit C P => rcases hs with ⟨-, R_C, e, -⟩ | ⟨-, -, R_C, R_κ, e, -⟩ <;> rw [e] at hR <;> cases hR
    | read ρ => rcases hs with e | ⟨ρ', L₀, rfl, e, -⟩ <;> rw [e] at hR <;> cases hR

/-- An existential-variant unfolding comes from an existential variant with the same witnesses and shape. -/
theorem ex_variant_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {ats : List CAtom} {b : B} {alts : List (Nat × List (Share CAtom K B))} {R : Share CAtom K B × Loc}
    (hp : ∀ x υ, σ ≠ .pin x υ) (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) R)
    (hR : R.1 = .ex ats (.variant b alts)) : ∃ alts', σ = .ex ats (.variant b alts') := by
  obtain ⟨τ', rfl⟩ := ex_dnf hD hp hn h hR
  rcases inv_ex h with e | ⟨b', n, σs, ρs, rfl, e, -⟩
  · rw [e] at hR; cases hR; exact ⟨alts, rfl⟩
  · rw [e] at hR; cases hR; exact ⟨[(n, σs)], rfl⟩

/-- A pointer unfolding comes from a pointer with the same kind. -/
theorem ptr_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {b : B} {X' : Share CAtom K B} {R : Share CAtom K B × Loc} (hp : ∀ x τ, σ ≠ .pin x τ)
    (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) R) (hR : R.1 = .ptr b X') : ∃ X, σ = .ptr b X := by
  have hs := srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h
  cases σ with
  | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ =>
    rw [show R.1 = _ from hs] at hR; cases hR
  | pin x τ => exact absurd rfl (hp x τ)
  | ex ats σ' => rcases hs with e | ⟨_, _, _, _, _, e, -⟩ <;> rw [e] at hR <;> cases hR
  | tuple σs => obtain ⟨ρs, e, -⟩ := hs; rw [e] at hR; cases hR
  | variant b' alts' => rcases hs with e | ⟨_, _, _, -, e, -⟩ <;> rw [e] at hR <;> cases hR
  | ptr b' X => rcases inv_ptr h with e | ⟨_, _, _, _, _, _, e, _⟩ <;> rw [e] at hR <;> cases hR <;> exact ⟨_, rfl⟩
  | life π a κ =>
    cases π with
    | none => rw [hs.2] at hR; cases hR
    | «show» => obtain ⟨-, ρ, e, -⟩ := hs; rw [e] at hR; cases hR
    | edit C P => rcases hs with ⟨-, R_C, e, -⟩ | ⟨-, -, R_C, R_κ, e, -⟩ <;> rw [e] at hR <;> cases hR
    | read ρ => rcases hs with e | ⟨ρ', L₀, rfl, e, -⟩ <;> rw [e] at hR <;> cases hR

/-- The pointee of a pointer unfolding: kept, or a pinned pointee unfolded at its address. -/
theorem ptr_pointee {b : B} {X X' : Share CAtom K B} {ℓ : Loc} (h : unf L D (.ptr b X, ℓ) (.ptr b X', ℓ)) :
    X.layout = X'.layout ∧ (X' = X ∨ ∃ y X₀ ρ, X = .pin y X₀ ∧ X' = .pin y ρ ∧
      ∀ ℓ', LocGeom.addr ℓ' = y → unf L D (X₀, ℓ') (ρ, ℓ')) := by
  rcases inv_ptr h with e | ⟨y, X₀, ℓ'', ρ, rfl, hy, e, h'⟩
  · simp only [Prod.mk.injEq, Share.ptr.injEq, true_and, and_true] at e
    subst e; exact ⟨rfl, .inl rfl⟩
  · simp only [Prod.mk.injEq, Share.ptr.injEq, true_and, and_true] at e
    subst e
    refine ⟨by simpa [Share.layout] using layout h', .inr ⟨y, X₀, ρ, rfl, rfl, fun ℓ' hy' => ?_⟩⟩
    obtain rfl := LocGeom.addr_inj (hy'.trans hy.symm)
    exact h'

/-- A tuple unfolding comes from a tuple. -/
theorem tuple_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {ρs : List (Share CAtom K B)} {R : Share CAtom K B × Loc} (hp : ∀ x τ, σ ≠ .pin x τ)
    (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) R) (hR : R.1 = .tuple ρs) : ∃ σs, σ = .tuple σs := by
  have hs := srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h
  cases σ with
  | val _ | empty _ | none _ | nom _ _ _ _ | fn _ _ _ =>
    rw [show R.1 = _ from hs] at hR; cases hR
  | pin x τ => exact absurd rfl (hp x τ)
  | ex ats σ' => rcases hs with e | ⟨_, _, _, _, _, e, -⟩ <;> rw [e] at hR <;> cases hR
  | tuple σs => exact ⟨σs, rfl⟩
  | variant b' alts' => rcases hs with e | ⟨_, _, _, -, e, -⟩ <;> rw [e] at hR <;> cases hR
  | ptr b' X => rcases inv_ptr h with e | ⟨_, _, _, _, _, _, e, _⟩ <;> rw [e] at hR <;> cases hR
  | life π a κ =>
    cases π with
    | none => rw [hs.2] at hR; cases hR
    | «show» => obtain ⟨-, ρ, e, -⟩ := hs; rw [e] at hR; cases hR
    | edit C P => rcases hs with ⟨-, R_C, e, -⟩ | ⟨-, -, R_C, R_κ, e, -⟩ <;> rw [e] at hR <;> cases hR
    | read ρ => rcases hs with e | ⟨ρ', L₀, rfl, e, -⟩ <;> rw [e] at hR <;> cases hR

theorem noClaimTop_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ : Share CAtom K B} {ℓ : Loc}
    {R : Share CAtom K B × Loc} (hp : ∀ x τ, σ ≠ .pin x τ) (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) R) :
    NoClaimTop σ R.1 := by
  rintro t P rfl
  exact (srcHeadU_of hD hp (dnf_not_loanTop hp hn) (dnf_stripped hp hn) h).2

/-- A live mutable borrow unfolding comes from the same borrow over the same continuation. -/
theorem edit_dnf {d : CAtom → Bool} (hD : ∀ e : Slot, D e.atom → d e = true) {σ C P κ : Share CAtom K B} {e : Slot}
    {ℓ : Loc} (hp : ∀ x τ, σ ≠ .pin x τ) (hn : σ.dnf d = true) (h : unf L D (σ, ℓ) (.life (.edit C P) e κ, ℓ))
    (he : ¬ D e.atom) : ∃ C₀, σ = .life (.edit C₀ P) e κ ∧ unf L D (C₀, ℓ) (C, ℓ) :=
  head_edit h (noClaimTop_dnf hD hp hn h) he

end ResLaws

end BorrowCheck.BL.ResCore
