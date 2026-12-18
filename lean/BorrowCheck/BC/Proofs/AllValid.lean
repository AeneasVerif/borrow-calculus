module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.RelocatedDefs

/-!
# Inversion of `valid`, `live` and `no_lifetime_for`

`Ty.ValidLifetimes` and `Ty.LiveLifetimes` are `∀ α? ∈ τ, P α?`
(`Ty.allLifetimes`), whose predicate ignores bound lifetimes
(`LftLiveOptV`, `LftLiveNonemptyV`). The lemmas below unfold them at each head
constructor, and restate the former constructors as lemmas.
`Ty.NoLifetimeFor` is an inductive judgement whose lifetime metavariables
are optional free lifetimes: a lifetime of the type must be free and valid
(`LftLiveOptF`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `Γ ⊢ valid(τ)` is `∀ α? ∈ τ, LftValidV Γ α?`. -/
theorem Ty.allValidLifetimes_iff {Γ : LftCtx} {τ : Ty} :
    Ty.ValidLifetimes Γ τ ↔ τ.allLifetimes (LftValidV Γ) := Iff.rfl

/-- `Γ ⊢ live(τ)` is `∀ α? ∈ τ, LftLiveOptV Γ α?`. -/
theorem Ty.allLiveLifetimes_iff {Γ : LftCtx} {τ : Ty} :
    Ty.LiveLifetimes Γ τ ↔ τ.allLifetimes (LftLiveOptV Γ) := Iff.rfl

/-- `∀ α? ∈ τ, P(α?)` is monotone in `P`. -/
theorem Ty.allLifetimes_mono {P Q : Option LftVar → Prop} (hPQ : ∀ α, P α → Q α) :
    ∀ τ : Ty, τ.allLifetimes P → τ.allLifetimes Q := by
  intro τ
  induction τ using Ty.induct with
  | lit => simp [Ty.allLifetimes]
  | var => simp [Ty.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hα, hp, hc⟩ => ⟨hPQ α hα, ihp hp, ihc hc⟩
  | mutLoan α τ ih =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrBorrow α τ ih =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrLoan α τ ih =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hα, hp, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, hPQ β hβ, ihf hf⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hα, hp, hc, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, ihc hc, hPQ β hβ, ihf hf⟩
  | box τ ih =>
      simp only [Ty.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [Ty.allLifetimes]
      exact fun h τ hτ => ih τ hτ (h τ hτ)
  | adt T αs τs ih =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hαs, hτs⟩ => ⟨fun α hα => hPQ α (hαs α hα), fun τ hτ => ih τ hτ (hτs τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      simp only [Ty.allLifetimes]
      exact fun h υ hυ => ihυ υ hυ (h υ hυ)
  | bot => simp [Ty.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.allLifetimes]
      exact fun ⟨hC, hτs, hτ⟩ =>
        ⟨fun c hc => ⟨hPQ _ (hC c hc).1, hPQ _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ'), ih hτ⟩
  | symbolic => simp [Ty.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.allLifetimes]
      exact fun ⟨h₀, h₁⟩ => ⟨ih₀ h₀, ih₁ h₁⟩
  | variants T τs V _ ihV =>
      simp only [Ty.allLifetimes]
      exact fun h υs hυs υ hυ => ihV υs hυs υ hυ (h υs hυs υ hυ)

/-- `∀ α? ∈ τ[σ], P(α?)` is `∀ α? ∈ τ, P(σ(α?))`. -/
theorem Ty.allLifetimes_substLifetimes {P : Option LftVar → Prop}
    (σ : Lifetime → Lifetime) :
    ∀ τ : Ty, (τ.substLifetimes σ).allLifetimes P ↔
      τ.allLifetimes (fun α => P (α.map (LftVar.rename σ))) := by
  intro τ
  induction τ using Ty.induct with
  | lit => simp [Ty.substLifetimes, Ty.allLifetimes]
  | var => simp [Ty.substLifetimes, Ty.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, ihp, ihc]
  | mutLoan α τ ih => simp only [Ty.substLifetimes, Ty.allLifetimes, ih]
  | shrBorrow α τ ih => simp only [Ty.substLifetimes, Ty.allLifetimes, ih]
  | shrLoan α τ ih => simp only [Ty.substLifetimes, Ty.allLifetimes, ih]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, ihp, ihf]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, ihp, ihc, ihf]
  | box τ ih => simp only [Ty.substLifetimes, Ty.allLifetimes, ih]
  | tuple τs ih =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, List.forall_mem_map]
      exact forall_congr' fun τ => imp_congr_right fun hτ => ih τ hτ
  | adt T αs τs ih =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, List.forall_mem_map]
      exact and_congr Iff.rfl (forall_congr' fun τ => imp_congr_right fun hτ => ih τ hτ)
  | cons T n τs υs _ ihυ =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, List.forall_mem_map]
      exact forall_congr' fun υ => imp_congr_right fun hυ => ihυ υ hυ
  | bot => simp [Ty.substLifetimes, Ty.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, List.forall_mem_map, ih]
      exact and_congr Iff.rfl
        (and_congr (forall_congr' fun τ' => imp_congr_right fun hτ' => ihs τ' hτ') Iff.rfl)
  | symbolic => simp [Ty.substLifetimes, Ty.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.substLifetimes, Ty.allLifetimes, ih₀, ih₁]
  | variants T τs V _ ihV =>
      simp only [Ty.substLifetimes_variants, Ty.allLifetimes, Variants.forall_mem_map_optMap]
      exact forall_congr' fun υs => imp_congr_right fun hυs =>
        forall_congr' fun υ => imp_congr_right fun hυ => ihV υs hυs υ hυ

/-- Opening a lifetime variable leaves it unchanged or yields one of the
    opening lifetimes. -/
theorem LftVar.bind_openLft_cases (k : Nat) (βs : List (Option Lifetime)) (α : Option LftVar) :
    α.bind (LftVar.open βs k) = α ∨
      ∃ β ∈ βs, α.bind (LftVar.open βs k) = LftVar.ofOpt β := by
  rcases α with _ | (a | ⟨d, i⟩)
  · simp
  · simp [LftVar.open]
  · by_cases hd : d = k
    · cases hβ : βs[i]? with
      | none =>
          left
          simp [LftVar.open, hd, hβ]
      | some β =>
          right
          exact ⟨β, List.mem_of_getElem? hβ, by simp [LftVar.open, hd, hβ]⟩
    · left
      simp [LftVar.open, hd]

/-- `∀ α? ∈ τ, P(α?)` survives opening `τ` at lifetimes satisfying `Q`, for any
    `Q` weaker than `P`. -/
theorem Ty.allLifetimes_openLft {P Q : Option LftVar → Prop} {βs : List (Option Lifetime)}
    (hPQ : ∀ α, P α → Q α) (hβ : ∀ β ∈ βs, Q (LftVar.ofOpt β)) :
    ∀ τ : Ty, τ.allLifetimes P → ∀ k, (τ.open βs k).allLifetimes Q := by
  have hα : ∀ k α, P α → Q (α.bind (LftVar.open βs k)) := by
    intro k α h
    rcases LftVar.bind_openLft_cases k βs α with he | ⟨β, hβm, he⟩
    · rw [he]
      exact hPQ α h
    · rw [he]
      exact hβ β hβm
  intro τ
  induction τ using Ty.induct with
  | lit => simp [Ty.open, Ty.allLifetimes]
  | var => simp [Ty.open, Ty.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.open, Ty.allLifetimes]
      exact fun ⟨hα', hp, hc⟩ k => ⟨hα k α hα', ihp hp k, ihc hc k⟩
  | mutLoan α τ ih =>
      simp only [Ty.open, Ty.allLifetimes]
      exact fun ⟨hα', h⟩ k => ⟨hα k α hα', ih h k⟩
  | shrBorrow α τ ih =>
      simp only [Ty.open, Ty.allLifetimes]
      exact fun ⟨hα', h⟩ k => ⟨hα k α hα', ih h k⟩
  | shrLoan α τ ih =>
      simp only [Ty.open, Ty.allLifetimes]
      exact fun ⟨hα', h⟩ k => ⟨hα k α hα', ih h k⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Ty.open, Ty.allLifetimes]
      exact fun ⟨hα', hp, hβ', hf⟩ k => ⟨hα k α hα', ihp hp k, hα k β hβ', ihf hf k⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Ty.open, Ty.allLifetimes]
      exact fun ⟨hα', hp, hc, hβ', hf⟩ k =>
        ⟨hα k α hα', ihp hp k, ihc hc k, hα k β hβ', ihf hf k⟩
  | box τ ih =>
      simp only [Ty.open, Ty.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [Ty.open, Ty.allLifetimes, List.forall_mem_map]
      exact fun h k τ hτ => ih τ hτ (h τ hτ) k
  | adt T αs τs ih =>
      simp only [Ty.open, Ty.allLifetimes, List.forall_mem_map]
      exact fun ⟨hαs, hτs⟩ k =>
        ⟨fun α' hα' => hα k α' (hαs α' hα'), fun τ hτ => ih τ hτ (hτs τ hτ) k⟩
  | cons T n τs υs _ ihυ =>
      simp only [Ty.open, Ty.allLifetimes, List.forall_mem_map]
      exact fun h k υ hυ => ihυ υ hυ (h υ hυ) k
  | bot => simp [Ty.open, Ty.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.open, Ty.allLifetimes, LftVarConstraint.open,
        List.forall_mem_map]
      exact fun ⟨hC, hτs, hτ⟩ k =>
        ⟨fun c hc => ⟨hα (k + 1) _ (hC c hc).1, hα (k + 1) _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ') (k + 1), ih hτ (k + 1)⟩
  | symbolic => simp [Ty.open, Ty.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.open, Ty.allLifetimes]
      exact fun ⟨h₀, h₁⟩ k => ⟨ih₀ h₀ k, ih₁ h₁ k⟩
  | variants T τs V _ ihV =>
      simp only [Ty.open_variants, Ty.allLifetimes, Variants.forall_mem_map_optMap]
      exact fun h k υs hυs υ hυ => ihV υs hυs υ hυ (h υs hυs υ hυ) k

@[simp] theorem Ty.ValidLifetimes_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Ty.ValidLifetimes Γ (Ty.lit τ_lit) ↔ True := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]

@[simp] theorem Ty.ValidLifetimes_var {Γ : LftCtx} {a : String} :
    Ty.ValidLifetimes Γ (Ty.var a) ↔ True := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]

@[simp] theorem Ty.ValidLifetimes_bot {Γ : LftCtx} {τ : Ty} :
    Ty.ValidLifetimes Γ (Ty.bot τ) ↔ True := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]

@[simp] theorem Ty.ValidLifetimes_symbolic {Γ : LftCtx} {s : SymbolicId} {τ_lit : Literal.Ty} :
    Ty.ValidLifetimes Γ (Ty.symbolic s τ_lit) ↔ True := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]

theorem Ty.ValidLifetimes_tuple {Γ : LftCtx} {τs : List Ty} :
    Ty.ValidLifetimes Γ (Ty.tuple τs) ↔ ∀ τ ∈ τs, Ty.ValidLifetimes Γ τ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Ty} :
    Ty.ValidLifetimes Γ (Ty.mutBorrow α τ_p τ_c) ↔
      LftValidV Γ α ∧ Ty.ValidLifetimes Γ τ_p ∧ Ty.ValidLifetimes Γ τ_c := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.ValidLifetimes Γ (Ty.shrBorrow α τ) ↔ LftValidV Γ α ∧ Ty.ValidLifetimes Γ τ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.ValidLifetimes Γ (Ty.mutLoan α τ) ↔ LftValidV Γ α ∧ Ty.ValidLifetimes Γ τ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.ValidLifetimes Γ (Ty.shrLoan α τ) ↔ LftValidV Γ α ∧ Ty.ValidLifetimes Γ τ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Ty} :
    Ty.ValidLifetimes Γ (Ty.resBorrow α τ_p β τ_f) ↔
      LftValidV Γ α ∧ LftValidV Γ β ∧ Ty.ValidLifetimes Γ τ_p ∧ Ty.ValidLifetimes Γ τ_f := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩⟩

theorem Ty.ValidLifetimes_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    Ty.ValidLifetimes Γ (Ty.resLoan α τ_p τ_c β τ_f) ↔
      LftValidV Γ α ∧ LftValidV Γ β ∧ Ty.ValidLifetimes Γ τ_p ∧ Ty.ValidLifetimes Γ τ_c ∧ Ty.ValidLifetimes Γ τ_f := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₄, h₂, h₃, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₃, h₄, h₂, h₅⟩⟩

theorem Ty.ValidLifetimes_box {Γ : LftCtx} {τ : Ty} :
    Ty.ValidLifetimes Γ (Ty.box τ) ↔ Ty.ValidLifetimes Γ τ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} :
    Ty.ValidLifetimes Γ (Ty.adt T αs τs) ↔
      (∀ α ∈ αs, LftValidV Γ α) ∧ ∀ τ ∈ τs, Ty.ValidLifetimes Γ τ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Ty} :
    Ty.ValidLifetimes Γ (Ty.cons T n τs υs) ↔ ∀ υ ∈ υs, Ty.ValidLifetimes Γ υ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_ifThenElse {Γ : LftCtx} {s : SymbolicId} {τ₀ τ₁ : Ty} :
    Ty.ValidLifetimes Γ (Ty.ifThenElse s τ₀ τ₁) ↔ Ty.ValidLifetimes Γ τ₀ ∧ Ty.ValidLifetimes Γ τ₁ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.ValidLifetimes_variants {Γ : LftCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} :
    Ty.ValidLifetimes Γ (Ty.variants T τs V) ↔
      ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.ValidLifetimes Γ υ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

/-- The binder of a function pointer is not opened: its bound lifetimes are
    ignored. -/
theorem Ty.ValidLifetimes_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} :
    Ty.ValidLifetimes Γ (Ty.fnPtr n C τs τ) ↔
      (∀ c ∈ C, LftValidV Γ c.shorter ∧ LftValidV Γ c.longer) ∧
        (∀ τ' ∈ τs, Ty.ValidLifetimes Γ τ') ∧ Ty.ValidLifetimes Γ τ := by
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

@[simp] theorem Ty.LiveLifetimes_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Ty.LiveLifetimes Γ (Ty.lit τ_lit) ↔ True := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]

@[simp] theorem Ty.LiveLifetimes_var {Γ : LftCtx} {a : String} :
    Ty.LiveLifetimes Γ (Ty.var a) ↔ True := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]

@[simp] theorem Ty.LiveLifetimes_bot {Γ : LftCtx} {τ : Ty} :
    Ty.LiveLifetimes Γ (Ty.bot τ) ↔ True := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]

@[simp] theorem Ty.LiveLifetimes_symbolic {Γ : LftCtx} {s : SymbolicId} {τ_lit : Literal.Ty} :
    Ty.LiveLifetimes Γ (Ty.symbolic s τ_lit) ↔ True := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]

theorem Ty.LiveLifetimes_tuple {Γ : LftCtx} {τs : List Ty} :
    Ty.LiveLifetimes Γ (Ty.tuple τs) ↔ ∀ τ ∈ τs, Ty.LiveLifetimes Γ τ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Ty} :
    Ty.LiveLifetimes Γ (Ty.mutBorrow α τ_p τ_c) ↔
      LftLiveOptV Γ α ∧ Ty.LiveLifetimes Γ τ_p ∧ Ty.LiveLifetimes Γ τ_c := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.LiveLifetimes Γ (Ty.shrBorrow α τ) ↔ LftLiveOptV Γ α ∧ Ty.LiveLifetimes Γ τ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.LiveLifetimes Γ (Ty.mutLoan α τ) ↔ LftLiveOptV Γ α ∧ Ty.LiveLifetimes Γ τ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.LiveLifetimes Γ (Ty.shrLoan α τ) ↔ LftLiveOptV Γ α ∧ Ty.LiveLifetimes Γ τ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Ty} :
    Ty.LiveLifetimes Γ (Ty.resBorrow α τ_p β τ_f) ↔
      LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Ty.LiveLifetimes Γ τ_p ∧ Ty.LiveLifetimes Γ τ_f := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩⟩

theorem Ty.LiveLifetimes_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    Ty.LiveLifetimes Γ (Ty.resLoan α τ_p τ_c β τ_f) ↔
      LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Ty.LiveLifetimes Γ τ_p ∧ Ty.LiveLifetimes Γ τ_c ∧ Ty.LiveLifetimes Γ τ_f := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₄, h₂, h₃, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₃, h₄, h₂, h₅⟩⟩

theorem Ty.LiveLifetimes_box {Γ : LftCtx} {τ : Ty} :
    Ty.LiveLifetimes Γ (Ty.box τ) ↔ Ty.LiveLifetimes Γ τ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} :
    Ty.LiveLifetimes Γ (Ty.adt T αs τs) ↔
      (∀ α ∈ αs, LftLiveOptV Γ α) ∧ ∀ τ ∈ τs, Ty.LiveLifetimes Γ τ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Ty} :
    Ty.LiveLifetimes Γ (Ty.cons T n τs υs) ↔ ∀ υ ∈ υs, Ty.LiveLifetimes Γ υ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_ifThenElse {Γ : LftCtx} {s : SymbolicId} {τ₀ τ₁ : Ty} :
    Ty.LiveLifetimes Γ (Ty.ifThenElse s τ₀ τ₁) ↔ Ty.LiveLifetimes Γ τ₀ ∧ Ty.LiveLifetimes Γ τ₁ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

theorem Ty.LiveLifetimes_variants {Γ : LftCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} :
    Ty.LiveLifetimes Γ (Ty.variants T τs V) ↔
      ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.LiveLifetimes Γ υ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

/-- The binder of a function pointer is not opened: its bound lifetimes are
    ignored. -/
theorem Ty.LiveLifetimes_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} :
    Ty.LiveLifetimes Γ (Ty.fnPtr n C τs τ) ↔
      (∀ c ∈ C, LftLiveOptV Γ c.shorter ∧ LftLiveOptV Γ c.longer) ∧
        (∀ τ' ∈ τs, Ty.LiveLifetimes Γ τ') ∧ Ty.LiveLifetimes Γ τ := by
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes]
  exact Iff.rfl

/-! ### The former constructors of `AllValidLifetimes`, as lemmas -/

theorem Ty.ValidLifetimes.lit {Γ : LftCtx} {v : Ty} {τ_lit : Literal.Ty}
    (h : v = .lit τ_lit) : Ty.ValidLifetimes Γ v := by
  subst h; simp

theorem Ty.ValidLifetimes.var {Γ : LftCtx} {v : Ty} {a : String}
    (h : v = .var a) : Ty.ValidLifetimes Γ v := by
  subst h; simp

theorem Ty.ValidLifetimes.bot {Γ : LftCtx} {v τ : Ty}
    (h : v = .bot τ) : Ty.ValidLifetimes Γ v := by
  subst h; simp

theorem Ty.ValidLifetimes.symbolic {Γ : LftCtx} {v : Ty} {s : SymbolicId}
    {τ_lit : Literal.Ty} (h : v = .symbolic s τ_lit) : Ty.ValidLifetimes Γ v := by
  subst h; simp

theorem Ty.ValidLifetimes.tuple {Γ : LftCtx} {v : Ty} {τs : List Ty}
    (h : v = .tuple τs) (hτs : ∀ i (hi : i < τs.length), Ty.ValidLifetimes Γ τs[i]) :
    Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_tuple.mpr (List.forall_mem_iff_forall_getElem.mpr hτs)

theorem Ty.ValidLifetimes.mutBorrow {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ_p τ_c : Ty} (h : v = .mutBorrow α τ_p τ_c) (hα : LftValid Γ α)
    (hp : Ty.ValidLifetimes Γ τ_p) (hc : Ty.ValidLifetimes Γ τ_c) : Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_mutBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hp, hc⟩

theorem Ty.ValidLifetimes.shrBorrow {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ : Ty} (h : v = .shrBorrow α τ) (hα : LftValid Γ α)
    (hτ : Ty.ValidLifetimes Γ τ) : Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_shrBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Ty.ValidLifetimes.resBorrow {Γ : LftCtx} {v : Ty} {α β : Option Lifetime}
    {τ_p τ_f : Ty} (h : v = .resBorrow α τ_p β τ_f) (hα : LftValid Γ α)
    (hβ : LftValid Γ β) (hp : Ty.ValidLifetimes Γ τ_p) (hf : Ty.ValidLifetimes Γ τ_f) :
    Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_resBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hf⟩

theorem Ty.ValidLifetimes.mutLoan {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ : Ty} (h : v = .mutLoan α τ) (hα : LftValid Γ α)
    (hτ : Ty.ValidLifetimes Γ τ) : Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_mutLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Ty.ValidLifetimes.shrLoan {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ : Ty} (h : v = .shrLoan α τ) (hα : LftValid Γ α)
    (hτ : Ty.ValidLifetimes Γ τ) : Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_shrLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Ty.ValidLifetimes.resLoan {Γ : LftCtx} {v : Ty} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Ty} (h : v = .resLoan α τ_p τ_c β τ_f) (hα : LftValid Γ α)
    (hβ : LftValid Γ β) (hp : Ty.ValidLifetimes Γ τ_p) (hc : Ty.ValidLifetimes Γ τ_c)
    (hf : Ty.ValidLifetimes Γ τ_f) : Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_resLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hc, hf⟩

theorem Ty.ValidLifetimes.box {Γ : LftCtx} {v τ : Ty} (h : v = .box τ)
    (hτ : Ty.ValidLifetimes Γ τ) : Ty.ValidLifetimes Γ v := by
  subst h; exact Ty.ValidLifetimes_box.mpr hτ

theorem Ty.ValidLifetimes.adt {Γ : LftCtx} {v : Ty} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (h : v = .adt T (αs.map LftVar.ofOpt) τs)
    (hαs : ∀ i (hi : i < αs.length), LftValid Γ αs[i])
    (hτs : ∀ j (hj : j < τs.length), Ty.ValidLifetimes Γ τs[j]) : Ty.ValidLifetimes Γ v := by
  subst h
  refine Ty.ValidLifetimes_adt.mpr ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
  intro α hα
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simpa using hαs i hi

theorem Ty.ValidLifetimes.cons {Γ : LftCtx} {v : Ty} {T : String} {n : Nat}
    {τs υs : List Ty} (h : v = .cons T n τs υs)
    (hυs : ∀ k (hk : k < υs.length), Ty.ValidLifetimes Γ υs[k]) : Ty.ValidLifetimes Γ v := by
  subst h
  exact Ty.ValidLifetimes_cons.mpr (List.forall_mem_iff_forall_getElem.mpr hυs)

theorem Ty.ValidLifetimes.ifThenElse {Γ : LftCtx} {v : Ty} {s : SymbolicId}
    {τ₀ τ₁ : Ty} (h : v = .ifThenElse s τ₀ τ₁) (h₀ : Ty.ValidLifetimes Γ τ₀)
    (h₁ : Ty.ValidLifetimes Γ τ₁) : Ty.ValidLifetimes Γ v := by
  subst h; exact Ty.ValidLifetimes_ifThenElse.mpr ⟨h₀, h₁⟩

/-! ### The former constructors of `AllLiveLifetimes`, as lemmas -/

theorem Ty.LiveLifetimes.lit {Γ : LftCtx} {v : Ty} {τ_lit : Literal.Ty}
    (h : v = .lit τ_lit) : Ty.LiveLifetimes Γ v := by
  subst h; simp

theorem Ty.LiveLifetimes.var {Γ : LftCtx} {v : Ty} {a : String}
    (h : v = .var a) : Ty.LiveLifetimes Γ v := by
  subst h; simp

theorem Ty.LiveLifetimes.bot {Γ : LftCtx} {v τ : Ty}
    (h : v = .bot τ) : Ty.LiveLifetimes Γ v := by
  subst h; simp

theorem Ty.LiveLifetimes.symbolic {Γ : LftCtx} {v : Ty} {s : SymbolicId}
    {τ_lit : Literal.Ty} (h : v = .symbolic s τ_lit) : Ty.LiveLifetimes Γ v := by
  subst h; simp

theorem Ty.LiveLifetimes.tuple {Γ : LftCtx} {v : Ty} {τs : List Ty}
    (h : v = .tuple τs) (hτs : ∀ i (hi : i < τs.length), Ty.LiveLifetimes Γ τs[i]) :
    Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_tuple.mpr (List.forall_mem_iff_forall_getElem.mpr hτs)

theorem Ty.LiveLifetimes.mutBorrow {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ_p τ_c : Ty} (h : v = .mutBorrow α τ_p τ_c) (hα : LftLiveOpt Γ α)
    (hp : Ty.LiveLifetimes Γ τ_p) (hc : Ty.LiveLifetimes Γ τ_c) : Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_mutBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hp, hc⟩

theorem Ty.LiveLifetimes.shrBorrow {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ : Ty} (h : v = .shrBorrow α τ) (hα : LftLiveOpt Γ α)
    (hτ : Ty.LiveLifetimes Γ τ) : Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_shrBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Ty.LiveLifetimes.resBorrow {Γ : LftCtx} {v : Ty} {α β : Option Lifetime}
    {τ_p τ_f : Ty} (h : v = .resBorrow α τ_p β τ_f) (hα : LftLiveOpt Γ α)
    (hβ : LftLiveOpt Γ β) (hp : Ty.LiveLifetimes Γ τ_p) (hf : Ty.LiveLifetimes Γ τ_f) :
    Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_resBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hf⟩

theorem Ty.LiveLifetimes.mutLoan {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ : Ty} (h : v = .mutLoan α τ) (hα : LftLiveOpt Γ α)
    (hτ : Ty.LiveLifetimes Γ τ) : Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_mutLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Ty.LiveLifetimes.shrLoan {Γ : LftCtx} {v : Ty} {α : Option Lifetime}
    {τ : Ty} (h : v = .shrLoan α τ) (hα : LftLiveOpt Γ α)
    (hτ : Ty.LiveLifetimes Γ τ) : Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_shrLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Ty.LiveLifetimes.resLoan {Γ : LftCtx} {v : Ty} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Ty} (h : v = .resLoan α τ_p τ_c β τ_f) (hα : LftLiveOpt Γ α)
    (hβ : LftLiveOpt Γ β) (hp : Ty.LiveLifetimes Γ τ_p) (hc : Ty.LiveLifetimes Γ τ_c)
    (hf : Ty.LiveLifetimes Γ τ_f) : Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_resLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hc, hf⟩

theorem Ty.LiveLifetimes.box {Γ : LftCtx} {v τ : Ty} (h : v = .box τ)
    (hτ : Ty.LiveLifetimes Γ τ) : Ty.LiveLifetimes Γ v := by
  subst h; exact Ty.LiveLifetimes_box.mpr hτ

theorem Ty.LiveLifetimes.adt {Γ : LftCtx} {v : Ty} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (h : v = .adt T (αs.map LftVar.ofOpt) τs)
    (hαs : ∀ i (hi : i < αs.length), LftLiveOpt Γ αs[i])
    (hτs : ∀ j (hj : j < τs.length), Ty.LiveLifetimes Γ τs[j]) : Ty.LiveLifetimes Γ v := by
  subst h
  refine Ty.LiveLifetimes_adt.mpr ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
  intro α hα
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simpa using hαs i hi

theorem Ty.LiveLifetimes.cons {Γ : LftCtx} {v : Ty} {T : String} {n : Nat}
    {τs υs : List Ty} (h : v = .cons T n τs υs)
    (hυs : ∀ k (hk : k < υs.length), Ty.LiveLifetimes Γ υs[k]) : Ty.LiveLifetimes Γ v := by
  subst h
  exact Ty.LiveLifetimes_cons.mpr (List.forall_mem_iff_forall_getElem.mpr hυs)

theorem Ty.LiveLifetimes.ifThenElse {Γ : LftCtx} {v : Ty} {s : SymbolicId}
    {τ₀ τ₁ : Ty} (h : v = .ifThenElse s τ₀ τ₁) (h₀ : Ty.LiveLifetimes Γ τ₀)
    (h₁ : Ty.LiveLifetimes Γ τ₁) : Ty.LiveLifetimes Γ v := by
  subst h; exact Ty.LiveLifetimes_ifThenElse.mpr ⟨h₀, h₁⟩

@[simp] theorem Ty.noLifetimeFor_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Ty.NoLifetimeFor Γ (Ty.lit τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .lit rfl⟩

@[simp] theorem Ty.noLifetimeFor_var {Γ : LftCtx} {a : String} :
    Ty.NoLifetimeFor Γ (Ty.var a) ↔ True :=
  ⟨fun _ => trivial, fun _ => .var rfl⟩

@[simp] theorem Ty.noLifetimeFor_bot {Γ : LftCtx} {τ : Ty} :
    Ty.NoLifetimeFor Γ (Ty.bot τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .bot rfl⟩

@[simp] theorem Ty.noLifetimeFor_symbolic {Γ : LftCtx} {s : SymbolicId} {τ_lit : Literal.Ty} :
    Ty.NoLifetimeFor Γ (Ty.symbolic s τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .symbolic rfl⟩

theorem Ty.noLifetimeFor_tuple {Γ : LftCtx} {τs : List Ty} :
    Ty.NoLifetimeFor Γ (Ty.tuple τs) ↔ ∀ τ ∈ τs, Ty.NoLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | tuple heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Ty.noLifetimeFor_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Ty} :
    Ty.NoLifetimeFor Γ (Ty.mutBorrow α τ_p τ_c) ↔ LftValidF Γ α ∧ Ty.NoLifetimeFor Γ τ_p ∧ Ty.NoLifetimeFor Γ τ_c := by
  constructor
  · intro h
    cases h with
    | mutBorrow heq hα hp hc =>
      cases heq
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hα⟩, hp, hc⟩
    | _ => cases ‹_ = _›
  · rintro ⟨⟨a, rfl, hα⟩, hp, hc⟩
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .mutBorrow rfl hα hp hc

theorem Ty.noLifetimeFor_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.NoLifetimeFor Γ (Ty.shrBorrow α τ) ↔ LftValidF Γ α ∧ Ty.NoLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | shrBorrow heq hα h =>
      cases heq
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨⟨a, rfl, hα⟩, h⟩
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .shrBorrow rfl hα h

theorem Ty.noLifetimeFor_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.NoLifetimeFor Γ (Ty.mutLoan α τ) ↔ LftValidF Γ α ∧ Ty.NoLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | mutLoan heq hα h =>
      cases heq
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨⟨a, rfl, hα⟩, h⟩
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .mutLoan rfl hα h

theorem Ty.noLifetimeFor_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Ty} :
    Ty.NoLifetimeFor Γ (Ty.shrLoan α τ) ↔ LftValidF Γ α ∧ Ty.NoLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | shrLoan heq hα h =>
      cases heq
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hα⟩, h⟩
    | _ => cases ‹_ = _›
  · rintro ⟨⟨a, rfl, hα⟩, h⟩
    rw [← LftVar.monadLift_eq_ofOpt]
    exact .shrLoan rfl hα h

theorem Ty.noLifetimeFor_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Ty} :
    Ty.NoLifetimeFor Γ (Ty.resBorrow α τ_p β τ_f) ↔ LftValidF Γ α ∧ LftValidF Γ β ∧ Ty.NoLifetimeFor Γ τ_p ∧ Ty.NoLifetimeFor Γ τ_f := by
  constructor
  · intro h
    cases h with
    | resBorrow heq hα hβ hp hf =>
      cases heq
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hα⟩, ⟨_, LftVar.monadLift_eq_ofOpt _, hβ⟩, hp, hf⟩
    | _ => cases ‹_ = _›
  · rintro ⟨⟨a, rfl, hα⟩, ⟨b, rfl, hβ⟩, hp, hf⟩
    rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
    exact .resBorrow rfl hα hβ hp hf

theorem Ty.noLifetimeFor_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    Ty.NoLifetimeFor Γ (Ty.resLoan α τ_p τ_c β τ_f) ↔ LftValidF Γ α ∧ LftValidF Γ β ∧ Ty.NoLifetimeFor Γ τ_p ∧ Ty.NoLifetimeFor Γ τ_c ∧ Ty.NoLifetimeFor Γ τ_f := by
  constructor
  · intro h
    cases h with
    | resLoan heq hα hβ hp hc hf =>
      cases heq
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hα⟩, ⟨_, LftVar.monadLift_eq_ofOpt _, hβ⟩, hp, hc, hf⟩
    | _ => cases ‹_ = _›
  · rintro ⟨⟨a, rfl, hα⟩, ⟨b, rfl, hβ⟩, hp, hc, hf⟩
    rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
    exact .resLoan rfl hα hβ hp hc hf

theorem Ty.noLifetimeFor_box {Γ : LftCtx} {τ : Ty} :
    Ty.NoLifetimeFor Γ (Ty.box τ) ↔ Ty.NoLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | box heq h => cases heq; exact h
    | _ => cases ‹_ = _›
  · exact fun h => .box rfl h

theorem Ty.noLifetimeFor_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)} {τs : List Ty} :
    Ty.NoLifetimeFor Γ (Ty.adt T αs τs) ↔ (∀ α ∈ αs, LftValidF Γ α) ∧ ∀ τ ∈ τs, Ty.NoLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | adt heq hαs hτs =>
      cases heq
      refine ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
      intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact LftValidF_ofOpt.mpr (hαs i hi)
    | _ => cases ‹_ = _›
  · rintro ⟨hαs, hτs⟩
    rw [← LftVar.map_ofOpt_toFree?_of_closed (fun α hα => (hαs α hα).closed)]
    refine .adt rfl (fun i hi => ?_) (List.forall_mem_iff_forall_getElem.mp hτs)
    have hi' : i < αs.length := by simpa using hi
    obtain ⟨a, ha, hlive⟩ := hαs _ (List.getElem_mem hi')
    simp only [List.getElem_map, ha, LftVar.toFree?_ofOpt]
    exact hlive

theorem Ty.noLifetimeFor_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Ty} :
    Ty.NoLifetimeFor Γ (Ty.cons T n τs υs) ↔ ∀ υ ∈ υs, Ty.NoLifetimeFor Γ υ := by
  constructor
  · intro h
    cases h with
    | cons heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .cons rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Ty.noLifetimeFor_ifThenElse {Γ : LftCtx} {s : SymbolicId} {τ₀ τ₁ : Ty} :
    Ty.NoLifetimeFor Γ (Ty.ifThenElse s τ₀ τ₁) ↔ Ty.NoLifetimeFor Γ τ₀ ∧ Ty.NoLifetimeFor Γ τ₁ := by
  constructor
  · intro h
    cases h with
    | ifThenElse heq h₀ h₁ => cases heq; exact ⟨h₀, h₁⟩
    | _ => cases ‹_ = _›
  · exact fun h => .ifThenElse rfl h.1 h.2

theorem Ty.noLifetimeFor_variants {Γ : LftCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} :
    Ty.NoLifetimeFor Γ (Ty.variants T τs V) ↔
      ∀ n υs, Variants.lookup V n = some υs → ∀ υ ∈ υs, Ty.NoLifetimeFor Γ υ := by
  constructor
  · intro h
    cases h with
    | variants heq h =>
      cases heq
      exact fun n υs hυs => List.forall_mem_iff_forall_getElem.mpr (h n υs hυs)
    | _ => cases ‹_ = _›
  · exact fun h => .variants rfl fun n υs hυs => List.forall_mem_iff_forall_getElem.mp (h n υs hυs)

theorem Ty.noLifetimeFor_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    Ty.NoLifetimeFor Γ (Ty.fnPtr n C τs τ) ↔ ∃ βs : List Lifetime, Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes) ∧
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.open (βs.map some) 0 C) ∧
      (∀ τ' ∈ τs, Ty.NoLifetimeFor (Γ.addLives βs) (τ'.open (βs.map some))) ∧
      Ty.NoLifetimeFor (Γ.addLives βs) (τ.open (βs.map some)) := by
  constructor
  · intro h
    cases h with
    | fnPtr heq hfr hC hτs hτ =>
      cases heq
      refine ⟨_, hfr, hC, fun τ' hτ' => ?_, hτ⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
      exact hτs i hi
    | _ => cases ‹_ = _›
  · rintro ⟨βs, hfr, hC, hτs, hτ⟩
    exact .fnPtr rfl hfr hC (fun i hi => hτs _ (List.getElem_mem hi)) hτ

end BorrowCheck.BC

end
