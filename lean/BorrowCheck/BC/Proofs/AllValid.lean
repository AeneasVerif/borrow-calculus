module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.LLBCA.Reorganization

/-!
# Inversion of `valid`, `live` and `no_lifetime_for`

`Value.AllValidLifetimes` and `Value.AllLiveLifetimes` are `∀ α? ∈ τ, P α?`
(`Value.allLifetimes`), whose predicate ignores bound lifetimes
(`LftLiveOptV`, `LftLiveNonemptyV`). The lemmas below unfold them at each head
constructor, and restate the former constructors as lemmas.
`Value.noLifetimeFor` is an inductive judgement whose lifetime metavariables
are optional free lifetimes: a lifetime of the type must be free and valid
(`LftLiveOptF`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `Γ ⊢ valid(τ)` is `∀ α? ∈ τ, LftLiveOptV Γ α?`. -/
theorem Value.allValidLifetimes_iff {Γ : LftCtx} {τ : Value} :
    Value.AllValidLifetimes Γ τ ↔ τ.allLifetimes (LftLiveOptV Γ) := Iff.rfl

/-- `Γ ⊢ live(τ)` is `∀ α? ∈ τ, LftLiveNonemptyV Γ α?`. -/
theorem Value.allLiveLifetimes_iff {Γ : LftCtx} {τ : Value} :
    Value.AllLiveLifetimes Γ τ ↔ τ.allLifetimes (LftLiveNonemptyV Γ) := Iff.rfl

/-- `∀ α? ∈ τ, P(α?)` is monotone in `P`. -/
theorem Value.allLifetimes_mono {P Q : Option LftVar → Prop} (hPQ : ∀ α, P α → Q α) :
    ∀ τ : Value, τ.allLifetimes P → τ.allLifetimes Q := by
  intro τ
  induction τ using Value.induct with
  | lit => simp [Value.allLifetimes]
  | var => simp [Value.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.allLifetimes]
      exact fun ⟨hα, hp, hc⟩ => ⟨hPQ α hα, ihp hp, ihc hc⟩
  | mutLoan α τ ih =>
      simp only [Value.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrBorrow α τ ih =>
      simp only [Value.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | shrLoan α τ ih =>
      simp only [Value.allLifetimes]
      exact fun ⟨hα, h⟩ => ⟨hPQ α hα, ih h⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.allLifetimes]
      exact fun ⟨hα, hp, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, hPQ β hβ, ihf hf⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.allLifetimes]
      exact fun ⟨hα, hp, hc, hβ, hf⟩ => ⟨hPQ α hα, ihp hp, ihc hc, hPQ β hβ, ihf hf⟩
  | box τ ih =>
      simp only [Value.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [Value.allLifetimes]
      exact fun h τ hτ => ih τ hτ (h τ hτ)
  | adt T αs τs ih =>
      simp only [Value.allLifetimes]
      exact fun ⟨hαs, hτs⟩ => ⟨fun α hα => hPQ α (hαs α hα), fun τ hτ => ih τ hτ (hτs τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      simp only [Value.allLifetimes]
      exact fun h υ hυ => ihυ υ hυ (h υ hυ)
  | bot => simp [Value.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.allLifetimes]
      exact fun ⟨hC, hτs, hτ⟩ =>
        ⟨fun c hc => ⟨hPQ _ (hC c hc).1, hPQ _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ'), ih hτ⟩
  | symbolic => simp [Value.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.allLifetimes]
      exact fun ⟨h₀, h₁⟩ => ⟨ih₀ h₀, ih₁ h₁⟩

/-- `∀ α? ∈ τ[σ], P(α?)` is `∀ α? ∈ τ, P(σ(α?))`. -/
theorem Value.allLifetimes_substLifetimes {P : Option LftVar → Prop}
    (σ : Lifetime → Lifetime) :
    ∀ τ : Value, (τ.substLifetimes σ).allLifetimes P ↔
      τ.allLifetimes (fun α => P (α.map (LftVar.rename σ))) := by
  intro τ
  induction τ using Value.induct with
  | lit => simp [Value.substLifetimes, Value.allLifetimes]
  | var => simp [Value.substLifetimes, Value.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.substLifetimes, Value.allLifetimes, ihp, ihc]
  | mutLoan α τ ih => simp only [Value.substLifetimes, Value.allLifetimes, ih]
  | shrBorrow α τ ih => simp only [Value.substLifetimes, Value.allLifetimes, ih]
  | shrLoan α τ ih => simp only [Value.substLifetimes, Value.allLifetimes, ih]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.substLifetimes, Value.allLifetimes, ihp, ihf]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.substLifetimes, Value.allLifetimes, ihp, ihc, ihf]
  | box τ ih => simp only [Value.substLifetimes, Value.allLifetimes, ih]
  | tuple τs ih =>
      simp only [Value.substLifetimes, Value.allLifetimes, List.forall_mem_map]
      exact forall_congr' fun τ => imp_congr_right fun hτ => ih τ hτ
  | adt T αs τs ih =>
      simp only [Value.substLifetimes, Value.allLifetimes, List.forall_mem_map]
      exact and_congr Iff.rfl (forall_congr' fun τ => imp_congr_right fun hτ => ih τ hτ)
  | cons T n τs υs _ ihυ =>
      simp only [Value.substLifetimes, Value.allLifetimes, List.forall_mem_map]
      exact forall_congr' fun υ => imp_congr_right fun hυ => ihυ υ hυ
  | bot => simp [Value.substLifetimes, Value.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.substLifetimes, Value.allLifetimes, List.forall_mem_map, ih]
      exact and_congr Iff.rfl
        (and_congr (forall_congr' fun τ' => imp_congr_right fun hτ' => ihs τ' hτ') Iff.rfl)
  | symbolic => simp [Value.substLifetimes, Value.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substLifetimes, Value.allLifetimes, ih₀, ih₁]

/-- Opening a lifetime variable leaves it unchanged or yields one of the
    opening lifetimes. -/
theorem LftVar.bind_openLft_cases (k : Nat) (βs : List (Option Lifetime)) (α : Option LftVar) :
    α.bind (LftVar.openLft k βs) = α ∨
      ∃ β ∈ βs, α.bind (LftVar.openLft k βs) = LftVar.ofOpt β := by
  rcases α with _ | (a | ⟨d, i⟩)
  · simp
  · simp [LftVar.openLft]
  · by_cases hd : d = k
    · cases hβ : βs[i]? with
      | none =>
          left
          simp [LftVar.openLft, hd, hβ]
      | some β =>
          right
          exact ⟨β, List.mem_of_getElem? hβ, by simp [LftVar.openLft, hd, hβ]⟩
    · left
      simp [LftVar.openLft, hd]

/-- `∀ α? ∈ τ, P(α?)` survives opening `τ` at lifetimes satisfying `Q`, for any
    `Q` weaker than `P`. -/
theorem Value.allLifetimes_openLft {P Q : Option LftVar → Prop} {βs : List (Option Lifetime)}
    (hPQ : ∀ α, P α → Q α) (hβ : ∀ β ∈ βs, Q (LftVar.ofOpt β)) :
    ∀ τ : Value, τ.allLifetimes P → ∀ k, (τ.openLft k βs).allLifetimes Q := by
  have hα : ∀ k α, P α → Q (α.bind (LftVar.openLft k βs)) := by
    intro k α h
    rcases LftVar.bind_openLft_cases k βs α with he | ⟨β, hβm, he⟩
    · rw [he]
      exact hPQ α h
    · rw [he]
      exact hβ β hβm
  intro τ
  induction τ using Value.induct with
  | lit => simp [Value.openLft, Value.allLifetimes]
  | var => simp [Value.openLft, Value.allLifetimes]
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.openLft, Value.allLifetimes]
      exact fun ⟨hα', hp, hc⟩ k => ⟨hα k α hα', ihp hp k, ihc hc k⟩
  | mutLoan α τ ih =>
      simp only [Value.openLft, Value.allLifetimes]
      exact fun ⟨hα', h⟩ k => ⟨hα k α hα', ih h k⟩
  | shrBorrow α τ ih =>
      simp only [Value.openLft, Value.allLifetimes]
      exact fun ⟨hα', h⟩ k => ⟨hα k α hα', ih h k⟩
  | shrLoan α τ ih =>
      simp only [Value.openLft, Value.allLifetimes]
      exact fun ⟨hα', h⟩ k => ⟨hα k α hα', ih h k⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.openLft, Value.allLifetimes]
      exact fun ⟨hα', hp, hβ', hf⟩ k => ⟨hα k α hα', ihp hp k, hα k β hβ', ihf hf k⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.openLft, Value.allLifetimes]
      exact fun ⟨hα', hp, hc, hβ', hf⟩ k =>
        ⟨hα k α hα', ihp hp k, ihc hc k, hα k β hβ', ihf hf k⟩
  | box τ ih =>
      simp only [Value.openLft, Value.allLifetimes]
      exact ih
  | tuple τs ih =>
      simp only [Value.openLft, Value.allLifetimes, List.forall_mem_map]
      exact fun h k τ hτ => ih τ hτ (h τ hτ) k
  | adt T αs τs ih =>
      simp only [Value.openLft, Value.allLifetimes, List.forall_mem_map]
      exact fun ⟨hαs, hτs⟩ k =>
        ⟨fun α' hα' => hα k α' (hαs α' hα'), fun τ hτ => ih τ hτ (hτs τ hτ) k⟩
  | cons T n τs υs _ ihυ =>
      simp only [Value.openLft, Value.allLifetimes, List.forall_mem_map]
      exact fun h k υ hυ => ihυ υ hυ (h υ hυ) k
  | bot => simp [Value.openLft, Value.allLifetimes]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.openLft, Value.allLifetimes, LftVarConstraint.openLft,
        List.forall_mem_map]
      exact fun ⟨hC, hτs, hτ⟩ k =>
        ⟨fun c hc => ⟨hα (k + 1) _ (hC c hc).1, hα (k + 1) _ (hC c hc).2⟩,
          fun τ' hτ' => ihs τ' hτ' (hτs τ' hτ') (k + 1), ih hτ (k + 1)⟩
  | symbolic => simp [Value.openLft, Value.allLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.openLft, Value.allLifetimes]
      exact fun ⟨h₀, h₁⟩ k => ⟨ih₀ h₀ k, ih₁ h₁ k⟩

@[simp] theorem Value.AllValidLifetimes_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Value.AllValidLifetimes Γ (Value.lit τ_lit) ↔ True := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]

@[simp] theorem Value.AllValidLifetimes_var {Γ : LftCtx} {a : String} :
    Value.AllValidLifetimes Γ (Value.var a) ↔ True := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]

@[simp] theorem Value.AllValidLifetimes_bot {Γ : LftCtx} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.bot τ) ↔ True := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]

@[simp] theorem Value.AllValidLifetimes_symbolic {Γ : LftCtx} {s : SymbolId} {τ_lit : Literal.Ty} :
    Value.AllValidLifetimes Γ (Value.symbolic s τ_lit) ↔ True := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]

theorem Value.AllValidLifetimes_tuple {Γ : LftCtx} {τs : List Value} :
    Value.AllValidLifetimes Γ (Value.tuple τs) ↔ ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Value} :
    Value.AllValidLifetimes Γ (Value.mutBorrow α τ_p τ_c) ↔
      LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ_p ∧ Value.AllValidLifetimes Γ τ_c := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.shrBorrow α τ) ↔ LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.mutLoan α τ) ↔ LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.shrLoan α τ) ↔ LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Value} :
    Value.AllValidLifetimes Γ (Value.resBorrow α τ_p β τ_f) ↔
      LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Value.AllValidLifetimes Γ τ_p ∧ Value.AllValidLifetimes Γ τ_f := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩⟩

theorem Value.AllValidLifetimes_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    Value.AllValidLifetimes Γ (Value.resLoan α τ_p τ_c β τ_f) ↔
      LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Value.AllValidLifetimes Γ τ_p ∧ Value.AllValidLifetimes Γ τ_c ∧ Value.AllValidLifetimes Γ τ_f := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₄, h₂, h₃, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₃, h₄, h₂, h₅⟩⟩

theorem Value.AllValidLifetimes_box {Γ : LftCtx} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.box τ) ↔ Value.AllValidLifetimes Γ τ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)}
    {τs : List Value} :
    Value.AllValidLifetimes Γ (Value.adt T αs τs) ↔
      (∀ α ∈ αs, LftLiveOptV Γ α) ∧ ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Value} :
    Value.AllValidLifetimes Γ (Value.cons T n τs υs) ↔ ∀ υ ∈ υs, Value.AllValidLifetimes Γ υ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllValidLifetimes_ifThenElse {Γ : LftCtx} {s : SymbolId} {τ₀ τ₁ : Value} :
    Value.AllValidLifetimes Γ (Value.ifThenElse s τ₀ τ₁) ↔ Value.AllValidLifetimes Γ τ₀ ∧ Value.AllValidLifetimes Γ τ₁ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

/-- The binder of a function pointer is not opened: its bound lifetimes are
    ignored. -/
theorem Value.AllValidLifetimes_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.fnPtr n C τs τ) ↔
      (∀ c ∈ C, LftLiveOptV Γ c.shorter ∧ LftLiveOptV Γ c.longer) ∧
        (∀ τ' ∈ τs, Value.AllValidLifetimes Γ τ') ∧ Value.AllValidLifetimes Γ τ := by
  rw [Value.allValidLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

@[simp] theorem Value.AllLiveLifetimes_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Value.AllLiveLifetimes Γ (Value.lit τ_lit) ↔ True := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]

@[simp] theorem Value.AllLiveLifetimes_var {Γ : LftCtx} {a : String} :
    Value.AllLiveLifetimes Γ (Value.var a) ↔ True := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]

@[simp] theorem Value.AllLiveLifetimes_bot {Γ : LftCtx} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.bot τ) ↔ True := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]

@[simp] theorem Value.AllLiveLifetimes_symbolic {Γ : LftCtx} {s : SymbolId} {τ_lit : Literal.Ty} :
    Value.AllLiveLifetimes Γ (Value.symbolic s τ_lit) ↔ True := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]

theorem Value.AllLiveLifetimes_tuple {Γ : LftCtx} {τs : List Value} :
    Value.AllLiveLifetimes Γ (Value.tuple τs) ↔ ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Value} :
    Value.AllLiveLifetimes Γ (Value.mutBorrow α τ_p τ_c) ↔
      LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ_p ∧ Value.AllLiveLifetimes Γ τ_c := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.shrBorrow α τ) ↔ LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.mutLoan α τ) ↔ LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.shrLoan α τ) ↔ LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Value} :
    Value.AllLiveLifetimes Γ (Value.resBorrow α τ_p β τ_f) ↔
      LftLiveNonemptyV Γ α ∧ LftLiveNonemptyV Γ β ∧ Value.AllLiveLifetimes Γ τ_p ∧ Value.AllLiveLifetimes Γ τ_f := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩, fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₃, h₂, h₄⟩⟩

theorem Value.AllLiveLifetimes_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    Value.AllLiveLifetimes Γ (Value.resLoan α τ_p τ_c β τ_f) ↔
      LftLiveNonemptyV Γ α ∧ LftLiveNonemptyV Γ β ∧ Value.AllLiveLifetimes Γ τ_p ∧ Value.AllLiveLifetimes Γ τ_c ∧ Value.AllLiveLifetimes Γ τ_f := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₄, h₂, h₃, h₅⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₃, h₄, h₂, h₅⟩⟩

theorem Value.AllLiveLifetimes_box {Γ : LftCtx} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.box τ) ↔ Value.AllLiveLifetimes Γ τ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)}
    {τs : List Value} :
    Value.AllLiveLifetimes Γ (Value.adt T αs τs) ↔
      (∀ α ∈ αs, LftLiveNonemptyV Γ α) ∧ ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Value} :
    Value.AllLiveLifetimes Γ (Value.cons T n τs υs) ↔ ∀ υ ∈ υs, Value.AllLiveLifetimes Γ υ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

theorem Value.AllLiveLifetimes_ifThenElse {Γ : LftCtx} {s : SymbolId} {τ₀ τ₁ : Value} :
    Value.AllLiveLifetimes Γ (Value.ifThenElse s τ₀ τ₁) ↔ Value.AllLiveLifetimes Γ τ₀ ∧ Value.AllLiveLifetimes Γ τ₁ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

/-- The binder of a function pointer is not opened: its bound lifetimes are
    ignored. -/
theorem Value.AllLiveLifetimes_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.fnPtr n C τs τ) ↔
      (∀ c ∈ C, LftLiveNonemptyV Γ c.shorter ∧ LftLiveNonemptyV Γ c.longer) ∧
        (∀ τ' ∈ τs, Value.AllLiveLifetimes Γ τ') ∧ Value.AllLiveLifetimes Γ τ := by
  rw [Value.allLiveLifetimes_iff, Value.allLifetimes]
  exact Iff.rfl

/-! ### The former constructors of `AllValidLifetimes`, as lemmas -/

theorem Value.AllValidLifetimes.lit {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty}
    (h : v = .lit τ_lit) : Value.AllValidLifetimes Γ v := by
  subst h; simp

theorem Value.AllValidLifetimes.var {Γ : LftCtx} {v : Value} {a : String}
    (h : v = .var a) : Value.AllValidLifetimes Γ v := by
  subst h; simp

theorem Value.AllValidLifetimes.bot {Γ : LftCtx} {v τ : Value}
    (h : v = .bot τ) : Value.AllValidLifetimes Γ v := by
  subst h; simp

theorem Value.AllValidLifetimes.symbolic {Γ : LftCtx} {v : Value} {s : SymbolId}
    {τ_lit : Literal.Ty} (h : v = .symbolic s τ_lit) : Value.AllValidLifetimes Γ v := by
  subst h; simp

theorem Value.AllValidLifetimes.tuple {Γ : LftCtx} {v : Value} {τs : List Value}
    (h : v = .tuple τs) (hτs : ∀ i (hi : i < τs.length), Value.AllValidLifetimes Γ τs[i]) :
    Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_tuple.mpr (List.forall_mem_iff_forall_getElem.mpr hτs)

theorem Value.AllValidLifetimes.mutBorrow {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ_p τ_c : Value} (h : v = .mutBorrow α τ_p τ_c) (hα : LftLiveOpt Γ α)
    (hp : Value.AllValidLifetimes Γ τ_p) (hc : Value.AllValidLifetimes Γ τ_c) : Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_mutBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hp, hc⟩

theorem Value.AllValidLifetimes.shrBorrow {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ : Value} (h : v = .shrBorrow α τ) (hα : LftLiveOpt Γ α)
    (hτ : Value.AllValidLifetimes Γ τ) : Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_shrBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Value.AllValidLifetimes.resBorrow {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
    {τ_p τ_f : Value} (h : v = .resBorrow α τ_p β τ_f) (hα : LftLiveOpt Γ α)
    (hβ : LftLiveOpt Γ β) (hp : Value.AllValidLifetimes Γ τ_p) (hf : Value.AllValidLifetimes Γ τ_f) :
    Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_resBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hf⟩

theorem Value.AllValidLifetimes.mutLoan {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ : Value} (h : v = .mutLoan α τ) (hα : LftLiveOpt Γ α)
    (hτ : Value.AllValidLifetimes Γ τ) : Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_mutLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Value.AllValidLifetimes.shrLoan {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ : Value} (h : v = .shrLoan α τ) (hα : LftLiveOpt Γ α)
    (hτ : Value.AllValidLifetimes Γ τ) : Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_shrLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Value.AllValidLifetimes.resLoan {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Value} (h : v = .resLoan α τ_p τ_c β τ_f) (hα : LftLiveOpt Γ α)
    (hβ : LftLiveOpt Γ β) (hp : Value.AllValidLifetimes Γ τ_p) (hc : Value.AllValidLifetimes Γ τ_c)
    (hf : Value.AllValidLifetimes Γ τ_f) : Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_resLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hc, hf⟩

theorem Value.AllValidLifetimes.box {Γ : LftCtx} {v τ : Value} (h : v = .box τ)
    (hτ : Value.AllValidLifetimes Γ τ) : Value.AllValidLifetimes Γ v := by
  subst h; exact Value.AllValidLifetimes_box.mpr hτ

theorem Value.AllValidLifetimes.adt {Γ : LftCtx} {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : v = .adt T (αs.map LftVar.ofOpt) τs)
    (hαs : ∀ i (hi : i < αs.length), LftLiveOpt Γ αs[i])
    (hτs : ∀ j (hj : j < τs.length), Value.AllValidLifetimes Γ τs[j]) : Value.AllValidLifetimes Γ v := by
  subst h
  refine Value.AllValidLifetimes_adt.mpr ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
  intro α hα
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simpa using hαs i hi

theorem Value.AllValidLifetimes.cons {Γ : LftCtx} {v : Value} {T : String} {n : Nat}
    {τs υs : List Value} (h : v = .cons T n τs υs)
    (hυs : ∀ k (hk : k < υs.length), Value.AllValidLifetimes Γ υs[k]) : Value.AllValidLifetimes Γ v := by
  subst h
  exact Value.AllValidLifetimes_cons.mpr (List.forall_mem_iff_forall_getElem.mpr hυs)

theorem Value.AllValidLifetimes.ifThenElse {Γ : LftCtx} {v : Value} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : v = .ifThenElse s τ₀ τ₁) (h₀ : Value.AllValidLifetimes Γ τ₀)
    (h₁ : Value.AllValidLifetimes Γ τ₁) : Value.AllValidLifetimes Γ v := by
  subst h; exact Value.AllValidLifetimes_ifThenElse.mpr ⟨h₀, h₁⟩

/-! ### The former constructors of `AllLiveLifetimes`, as lemmas -/

theorem Value.AllLiveLifetimes.lit {Γ : LftCtx} {v : Value} {τ_lit : Literal.Ty}
    (h : v = .lit τ_lit) : Value.AllLiveLifetimes Γ v := by
  subst h; simp

theorem Value.AllLiveLifetimes.var {Γ : LftCtx} {v : Value} {a : String}
    (h : v = .var a) : Value.AllLiveLifetimes Γ v := by
  subst h; simp

theorem Value.AllLiveLifetimes.bot {Γ : LftCtx} {v τ : Value}
    (h : v = .bot τ) : Value.AllLiveLifetimes Γ v := by
  subst h; simp

theorem Value.AllLiveLifetimes.symbolic {Γ : LftCtx} {v : Value} {s : SymbolId}
    {τ_lit : Literal.Ty} (h : v = .symbolic s τ_lit) : Value.AllLiveLifetimes Γ v := by
  subst h; simp

theorem Value.AllLiveLifetimes.tuple {Γ : LftCtx} {v : Value} {τs : List Value}
    (h : v = .tuple τs) (hτs : ∀ i (hi : i < τs.length), Value.AllLiveLifetimes Γ τs[i]) :
    Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_tuple.mpr (List.forall_mem_iff_forall_getElem.mpr hτs)

theorem Value.AllLiveLifetimes.mutBorrow {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ_p τ_c : Value} (h : v = .mutBorrow α τ_p τ_c) (hα : LftLiveNonempty Γ α)
    (hp : Value.AllLiveLifetimes Γ τ_p) (hc : Value.AllLiveLifetimes Γ τ_c) : Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_mutBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hp, hc⟩

theorem Value.AllLiveLifetimes.shrBorrow {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ : Value} (h : v = .shrBorrow α τ) (hα : LftLiveNonempty Γ α)
    (hτ : Value.AllLiveLifetimes Γ τ) : Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_shrBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Value.AllLiveLifetimes.resBorrow {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
    {τ_p τ_f : Value} (h : v = .resBorrow α τ_p β τ_f) (hα : LftLiveNonempty Γ α)
    (hβ : LftLiveNonempty Γ β) (hp : Value.AllLiveLifetimes Γ τ_p) (hf : Value.AllLiveLifetimes Γ τ_f) :
    Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_resBorrow.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hf⟩

theorem Value.AllLiveLifetimes.mutLoan {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ : Value} (h : v = .mutLoan α τ) (hα : LftLiveNonempty Γ α)
    (hτ : Value.AllLiveLifetimes Γ τ) : Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_mutLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Value.AllLiveLifetimes.shrLoan {Γ : LftCtx} {v : Value} {α : Option Lifetime}
    {τ : Value} (h : v = .shrLoan α τ) (hα : LftLiveNonempty Γ α)
    (hτ : Value.AllLiveLifetimes Γ τ) : Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_shrLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα, hτ⟩

theorem Value.AllLiveLifetimes.resLoan {Γ : LftCtx} {v : Value} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Value} (h : v = .resLoan α τ_p τ_c β τ_f) (hα : LftLiveNonempty Γ α)
    (hβ : LftLiveNonempty Γ β) (hp : Value.AllLiveLifetimes Γ τ_p) (hc : Value.AllLiveLifetimes Γ τ_c)
    (hf : Value.AllLiveLifetimes Γ τ_f) : Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_resLoan.mpr ⟨by simpa [LftVar.monadLift_eq_ofOpt] using hα,
    by simpa [LftVar.monadLift_eq_ofOpt] using hβ, hp, hc, hf⟩

theorem Value.AllLiveLifetimes.box {Γ : LftCtx} {v τ : Value} (h : v = .box τ)
    (hτ : Value.AllLiveLifetimes Γ τ) : Value.AllLiveLifetimes Γ v := by
  subst h; exact Value.AllLiveLifetimes_box.mpr hτ

theorem Value.AllLiveLifetimes.adt {Γ : LftCtx} {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : v = .adt T (αs.map LftVar.ofOpt) τs)
    (hαs : ∀ i (hi : i < αs.length), LftLiveNonempty Γ αs[i])
    (hτs : ∀ j (hj : j < τs.length), Value.AllLiveLifetimes Γ τs[j]) : Value.AllLiveLifetimes Γ v := by
  subst h
  refine Value.AllLiveLifetimes_adt.mpr ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
  intro α hα
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  simpa using hαs i hi

theorem Value.AllLiveLifetimes.cons {Γ : LftCtx} {v : Value} {T : String} {n : Nat}
    {τs υs : List Value} (h : v = .cons T n τs υs)
    (hυs : ∀ k (hk : k < υs.length), Value.AllLiveLifetimes Γ υs[k]) : Value.AllLiveLifetimes Γ v := by
  subst h
  exact Value.AllLiveLifetimes_cons.mpr (List.forall_mem_iff_forall_getElem.mpr hυs)

theorem Value.AllLiveLifetimes.ifThenElse {Γ : LftCtx} {v : Value} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : v = .ifThenElse s τ₀ τ₁) (h₀ : Value.AllLiveLifetimes Γ τ₀)
    (h₁ : Value.AllLiveLifetimes Γ τ₁) : Value.AllLiveLifetimes Γ v := by
  subst h; exact Value.AllLiveLifetimes_ifThenElse.mpr ⟨h₀, h₁⟩

@[simp] theorem Value.noLifetimeFor_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Value.noLifetimeFor Γ (Value.lit τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .lit rfl⟩

@[simp] theorem Value.noLifetimeFor_var {Γ : LftCtx} {a : String} :
    Value.noLifetimeFor Γ (Value.var a) ↔ True :=
  ⟨fun _ => trivial, fun _ => .var rfl⟩

@[simp] theorem Value.noLifetimeFor_bot {Γ : LftCtx} {τ : Value} :
    Value.noLifetimeFor Γ (Value.bot τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .bot rfl⟩

@[simp] theorem Value.noLifetimeFor_symbolic {Γ : LftCtx} {s : SymbolId} {τ_lit : Literal.Ty} :
    Value.noLifetimeFor Γ (Value.symbolic s τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .symbolic rfl⟩

theorem Value.noLifetimeFor_tuple {Γ : LftCtx} {τs : List Value} :
    Value.noLifetimeFor Γ (Value.tuple τs) ↔ ∀ τ ∈ τs, Value.noLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | tuple heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Value.noLifetimeFor_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Value} :
    Value.noLifetimeFor Γ (Value.mutBorrow α τ_p τ_c) ↔ LftLiveOptF Γ α ∧ Value.noLifetimeFor Γ τ_p ∧ Value.noLifetimeFor Γ τ_c := by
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

theorem Value.noLifetimeFor_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.noLifetimeFor Γ (Value.shrBorrow α τ) ↔ LftLiveOptF Γ α ∧ Value.noLifetimeFor Γ τ := by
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

theorem Value.noLifetimeFor_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.noLifetimeFor Γ (Value.mutLoan α τ) ↔ LftLiveOptF Γ α ∧ Value.noLifetimeFor Γ τ := by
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

theorem Value.noLifetimeFor_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.noLifetimeFor Γ (Value.shrLoan α τ) ↔ LftLiveOptF Γ α ∧ Value.noLifetimeFor Γ τ := by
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

theorem Value.noLifetimeFor_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Value} :
    Value.noLifetimeFor Γ (Value.resBorrow α τ_p β τ_f) ↔ LftLiveOptF Γ α ∧ LftLiveOptF Γ β ∧ Value.noLifetimeFor Γ τ_p ∧ Value.noLifetimeFor Γ τ_f := by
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

theorem Value.noLifetimeFor_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    Value.noLifetimeFor Γ (Value.resLoan α τ_p τ_c β τ_f) ↔ LftLiveOptF Γ α ∧ LftLiveOptF Γ β ∧ Value.noLifetimeFor Γ τ_p ∧ Value.noLifetimeFor Γ τ_c ∧ Value.noLifetimeFor Γ τ_f := by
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

theorem Value.noLifetimeFor_box {Γ : LftCtx} {τ : Value} :
    Value.noLifetimeFor Γ (Value.box τ) ↔ Value.noLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | box heq h => cases heq; exact h
    | _ => cases ‹_ = _›
  · exact fun h => .box rfl h

theorem Value.noLifetimeFor_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)} {τs : List Value} :
    Value.noLifetimeFor Γ (Value.adt T αs τs) ↔ (∀ α ∈ αs, LftLiveOptF Γ α) ∧ ∀ τ ∈ τs, Value.noLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | adt heq hαs hτs =>
      cases heq
      refine ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
      intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact LftLiveOptF_ofOpt.mpr (hαs i hi)
    | _ => cases ‹_ = _›
  · rintro ⟨hαs, hτs⟩
    rw [← LftVar.map_ofOpt_toFree?_of_closed (fun α hα => (hαs α hα).closed)]
    refine .adt rfl (fun i hi => ?_) (List.forall_mem_iff_forall_getElem.mp hτs)
    have hi' : i < αs.length := by simpa using hi
    obtain ⟨a, ha, hlive⟩ := hαs _ (List.getElem_mem hi')
    simp only [List.getElem_map, ha, LftVar.toFree?_ofOpt]
    exact hlive

theorem Value.noLifetimeFor_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Value} :
    Value.noLifetimeFor Γ (Value.cons T n τs υs) ↔ ∀ υ ∈ υs, Value.noLifetimeFor Γ υ := by
  constructor
  · intro h
    cases h with
    | cons heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .cons rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Value.noLifetimeFor_ifThenElse {Γ : LftCtx} {s : SymbolId} {τ₀ τ₁ : Value} :
    Value.noLifetimeFor Γ (Value.ifThenElse s τ₀ τ₁) ↔ Value.noLifetimeFor Γ τ₀ ∧ Value.noLifetimeFor Γ τ₁ := by
  constructor
  · intro h
    cases h with
    | ifThenElse heq h₀ h₁ => cases heq; exact ⟨h₀, h₁⟩
    | _ => cases ‹_ = _›
  · exact fun h => .ifThenElse rfl h.1 h.2

theorem Value.noLifetimeFor_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    Value.noLifetimeFor Γ (Value.fnPtr n C τs τ) ↔ ∃ βs : List Lifetime, Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes) ∧
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) ∧
      (∀ τ' ∈ τs, Value.noLifetimeFor (Γ.addLives βs) (τ'.openBody (βs.map some))) ∧
      Value.noLifetimeFor (Γ.addLives βs) (τ.openBody (βs.map some)) := by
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
