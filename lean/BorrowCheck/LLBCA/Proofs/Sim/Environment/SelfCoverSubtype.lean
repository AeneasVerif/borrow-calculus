/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype — the positional core of L2
  (`reports/p19-restate.md`, Checkpoints 11, 12 and 14): plain subtyping read along a
  `uread` path. A type read along `Π` in the source of a plain subtyping derivation is
  either the source of a forgettable region (the derivation forgets it: Subtype-Bot,
  Subtype-MutableLoan-Right), or is related, after `strip`, to the type read along `Π` in
  the target. Folded headers are crossed with `BC.TypeDecl.fieldTypes_subtype`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverEnd
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.LftVar

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- `τ` has a plain supertype that is forgettable, at some shared-loan sets. -/
def SelfCover.FallbackBC (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (τ : BC.Value) :
    Prop :=
  ∃ (τ' : BC.Value) (Α Α' : BC.LftSet),
    BC.Subtype D Δ Γ Α τ τ' ∧ BC.Forgettable D Δ Γ Α' true τ'

/-- The conclusion of the positional lemma for a type `σ` read along `Π` in the source of a
    derivation whose target is `τ'`. -/
def SelfCover.PosStep (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (σ τ' : BC.Value)
    (Pi : List SelfCover.UProj) : Prop :=
  SelfCover.FallbackBC D Δ Γ (SelfCover.strip σ) ∨
    ∃ σ', SelfCover.URead D τ' Pi σ' ∧
      ∃ Α, BC.Subtype D Δ Γ Α (SelfCover.strip σ) (SelfCover.strip σ')

/-- The values `uread` reads nothing through. -/
def SelfCover.Opaque : BC.Value → Prop
  | .mutLoan .. | .shrLoan .. | .resLoan .. | .box _ | .mutBorrow .. | .resBorrow ..
  | .tuple _ | .cons .. | .adt .. => False
  | _ => True

theorem SelfCover.strip_of_opaque {τ : BC.Value} (h : SelfCover.Opaque τ) :
    SelfCover.strip τ = τ := by
  refine SelfCover.strip_eq_self τ ?_ ?_ ?_
  · intro α σ he
    subst he
    exact h.elim
  · intro α σ he
    subst he
    exact h.elim
  · intro α p c β f he
    subst he
    exact h.elim

theorem SelfCover.URead.opaque_inv {τ σ : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D τ Pi σ) (ho : SelfCover.Opaque τ) : Pi = [] ∧ σ = τ := by
  cases h with
  | nil he => exact ⟨rfl, he⟩
  | _ =>
      subst_vars
      simp [SelfCover.Opaque] at ho

theorem SelfCover.URead.nil_inv {τ σ : BC.Value} (h : SelfCover.URead D τ [] σ) : σ = τ := by
  cases h with
  | nil he => exact he
  | _ => simp_all

theorem SelfCover.URead.mutLoan_inv {α : Option BC.LftVar} {x σ : BC.Value}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D (.mutLoan α x) Pi σ) (hne : Pi ≠ []) :
    SelfCover.URead D x Pi σ := by
  cases h with
  | nil => exact absurd rfl hne
  | mutLoan he _ hr =>
      simp only [BC.Value.mutLoan.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact hr
  | _ => simp_all

theorem SelfCover.URead.shrLoan_inv {α : Option BC.LftVar} {x σ : BC.Value}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D (.shrLoan α x) Pi σ) (hne : Pi ≠ []) :
    SelfCover.URead D x Pi σ := by
  cases h with
  | nil => exact absurd rfl hne
  | shrLoan he _ hr =>
      simp only [BC.Value.shrLoan.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact hr
  | _ => simp_all

theorem SelfCover.URead.resLoan_inv {α β : Option BC.LftVar} {p c f σ : BC.Value}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D (.resLoan α p c β f) Pi σ)
    (hne : Pi ≠ []) : SelfCover.URead D f Pi σ := by
  cases h with
  | nil => exact absurd rfl hne
  | resLoan he _ hr =>
      simp only [BC.Value.resLoan.injEq] at he
      obtain ⟨-, -, -, -, rfl⟩ := he
      exact hr
  | _ => simp_all

theorem SelfCover.URead.box_inv {x σ : BC.Value} {e : SelfCover.UProj}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D (.box x) (e :: Pi) σ) :
    e = .deref ∧ SelfCover.URead D x Pi σ := by
  cases h with
  | box he hP hr =>
      cases he
      cases hP
      exact ⟨rfl, hr⟩
  | _ => simp_all

theorem SelfCover.URead.mutBorrow_inv {α : Option Lifetime} {p c σ : BC.Value}
    {e : SelfCover.UProj} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D (.mutBorrow α p c) (e :: Pi) σ) :
    e = .deref ∧ SelfCover.URead D c Pi σ := by
  cases h with
  | mutBorrow he hP hr =>
      simp only [BC.Value.mutBorrow.injEq] at he
      obtain ⟨-, -, rfl⟩ := he
      cases hP
      exact ⟨rfl, hr⟩
  | _ => simp_all

theorem SelfCover.URead.resBorrow_inv {α β : Option Lifetime} {p f σ : BC.Value}
    {e : SelfCover.UProj} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D (.resBorrow α p β f) (e :: Pi) σ) :
    e = .deref ∧ SelfCover.URead D p Pi σ := by
  cases h with
  | resBorrow he hP hr =>
      simp only [BC.Value.resBorrow.injEq] at he
      obtain ⟨-, rfl, -, -⟩ := he
      cases hP
      exact ⟨rfl, hr⟩
  | _ => simp_all

theorem SelfCover.URead.tuple_inv {τs : List BC.Value} {σ : BC.Value}
    {e : SelfCover.UProj} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D (.tuple τs) (e :: Pi) σ) :
    ∃ k x, e = .field k ∧ τs[k]? = some x ∧ SelfCover.URead D x Pi σ := by
  cases h with
  | tuple he hP hk hr =>
      cases he
      cases hP
      exact ⟨_, _, rfl, hk, hr⟩
  | _ => simp_all

theorem SelfCover.URead.cons_inv {T : String} {n : Nat} {τs υs : List BC.Value} {σ : BC.Value}
    {e : SelfCover.UProj} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D (.cons T n τs υs) (e :: Pi) σ) :
    ∃ k ηs x, e = .ctorField n k ηs ∧ υs[k]? = some x ∧ SelfCover.URead D x Pi σ := by
  cases h with
  | cons he hP hk hr =>
      cases he
      cases hP
      exact ⟨_, _, _, rfl, hk, hr⟩
  | _ => simp_all

theorem SelfCover.URead.adt_inv {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Value} {σ : BC.Value} {e : SelfCover.UProj} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D (.adt T (αs.map BC.LftVar.ofOpt) τs) (e :: Pi) σ) :
    ∃ n k ηs T_d x, e = .ctorField n k ηs ∧ D.HasTypeDecl T T_d ∧
      (T_d.ctorExists n).length ≤ ηs.length ∧
      (T_d.fieldTypes n αs τs (ηs.map some))[k]? = some x ∧
      SelfCover.URead D x Pi σ := by
  cases h with
  | adt he hP hd hlen hk hr =>
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases hP
      exact ⟨_, _, _, _, _, rfl, hd, hlen, hk, hr⟩
  | _ => simp_all

theorem SelfCover.forgettable_true {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) : BC.Forgettable D Δ Γ Α true τ := by
  cases inside with
  | false => exact h.inside_true
  | true => exact h

theorem SelfCover.FallbackBC.of_subtype {Γ : BC.LftCtx} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D Δ Γ Α τ τ') (hf : SelfCover.FallbackBC D Δ Γ τ') :
    SelfCover.FallbackBC D Δ Γ τ := by
  obtain ⟨ρ, Α₁, Α₂, hs, hfg⟩ := hf
  exact ⟨ρ, Α ∪ Α₁, Α₂,
    .transRule (BC.SubtypeM.mono_alpha h Finset.subset_union_left)
      (BC.SubtypeM.mono_alpha hs Finset.subset_union_right), hfg⟩

theorem SelfCover.PosStep.trans {Γ : BC.LftCtx} {σ b c : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.PosStep D Δ Γ σ b Pi)
    (h' : ∀ σ₁, SelfCover.URead D b Pi σ₁ → SelfCover.PosStep D Δ Γ σ₁ c Pi) :
    SelfCover.PosStep D Δ Γ σ c Pi := by
  rcases h with hf | ⟨σ₁, hr₁, Α₁, hs₁⟩
  · exact .inl hf
  · rcases h' σ₁ hr₁ with hf | ⟨σ₂, hr₂, Α₂, hs₂⟩
    · exact .inl (hf.of_subtype hs₁)
    · exact .inr ⟨σ₂, hr₂, Α₁ ∪ Α₂,
        .transRule (BC.SubtypeM.mono_alpha hs₁ Finset.subset_union_left)
          (BC.SubtypeM.mono_alpha hs₂ Finset.subset_union_right)⟩

theorem SelfCover.PosStep.lift {Γ : BC.LftCtx} {σ x b : BC.Value}
    {Pi Pi' : List SelfCover.UProj} (h : SelfCover.PosStep D Δ Γ σ x Pi')
    (hl : ∀ σ', SelfCover.URead D x Pi' σ' → SelfCover.URead D b Pi σ') :
    SelfCover.PosStep D Δ Γ σ b Pi := by
  rcases h with hf | ⟨σ', hr, Α, hs⟩
  · exact .inl hf
  · exact .inr ⟨σ', hl σ' hr, Α, hs⟩

theorem SelfCover.PosStep.same {Γ : BC.LftCtx} {σ b : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D b Pi σ) : SelfCover.PosStep D Δ Γ σ b Pi :=
  .inr ⟨σ, h, ∅, .refl rfl⟩

theorem SelfCover.PosStep.direct {Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) (ha : SelfCover.strip a = a) (hb : SelfCover.strip b = b) :
    SelfCover.PosStep D Δ Γ a b [] :=
  .inr ⟨b, .nil rfl, Α, by rw [ha, hb]; exact h⟩

theorem SelfCover.PosStep.nil_congr {Γ : BC.LftCtx} {a b x y : BC.Value}
    (h : SelfCover.PosStep D Δ Γ x y []) (ha : SelfCover.strip a = SelfCover.strip x)
    (hb : SelfCover.strip b = SelfCover.strip y) : SelfCover.PosStep D Δ Γ a b [] := by
  rcases h with hf | ⟨σ', hr, Α, hs⟩
  · exact .inl (ha ▸ hf)
  · have he := hr.nil_inv
    subst he
    exact .inr ⟨b, .nil rfl, Α, by rw [ha, hb]; exact hs⟩

theorem SelfCover.PosStep.of_forgettable (hD : D.WellFormed) {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {a b σ : BC.Value} {Pi : List SelfCover.UProj}
    (hwf : a.WellFormed D Δ) (hf : BC.Forgettable D Δ Γ Α inside a)
    (hr : SelfCover.URead D a Pi σ) : SelfCover.PosStep D Δ Γ σ b Pi := by
  obtain ⟨Α', inside', hfσ⟩ := hr.forgettable hD hwf hf
  obtain ⟨Α'', inside'', hfs⟩ := SelfCover.strip_forgettable hD σ (hr.wellFormed hD hwf) hfσ
  exact .inl ⟨SelfCover.strip σ, ∅, Α'', .refl rfl, SelfCover.forgettable_true hfs⟩

theorem SelfCover.PosStep.strip_eq {Γ : BC.LftCtx} {a b : BC.Value}
    (h : SelfCover.strip a = SelfCover.strip b) : SelfCover.PosStep D Δ Γ a b [] :=
  .inr ⟨b, .nil rfl, ∅, by rw [h]; exact .refl rfl⟩

/-- The positional lemma at the path `Π`. -/
def SelfCover.PosStmt (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Pi : List SelfCover.UProj) : Prop :=
  ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}, BC.Subtype D Δ Γ Α a b →
    a.WellFormed D Δ → ∀ σ, SelfCover.URead D a Pi σ → SelfCover.PosStep D Δ Γ σ b Pi

/-- One level of the positional lemma: induction on the derivation, the projections that
    consume the head of `Π` using the statement at its tail. -/
theorem SelfCover.posStmt_core (hD : D.WellFormed) (Pi : List SelfCover.UProj)
    (ihTail : ∀ e Pi', Pi = e :: Pi' → SelfCover.PosStmt D Δ Pi') :
    SelfCover.PosStmt D Δ Pi := by
  intro Γ Α a b h
  refine BC.SubtypeM.recAll
    (motive_1 := fun Γ _ m a b _ => m = .regular → a.WellFormed D Δ →
      ∀ σ, SelfCover.URead D a Pi σ → SelfCover.PosStep D Δ Γ σ b Pi)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
    ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
    ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse h rfl
  case refl =>
    intro Γ Α m v₀ τ he _ _ σ hσ
    subst he
    exact .same hσ
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ _ ih₀ ih₁ hm hw σ hσ
    subst hm
    exact (ih₀ rfl hw σ hσ).trans fun σ₁ hσ₁ => ih₁ rfl (h₀.wf_fwd hD hw) σ₁ hσ₁
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀ he₁ hm _ σ hσ
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl⟩ := hσ.opaque_inv trivial
    exact .direct (Α := Α) (.literalValue rfl rfl) rfl rfl
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge hp hc _ _ hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.mutBorrow rfl rfl hge hp hc) rfl rfl
    | cons e Pi' =>
        obtain ⟨rfl, hr⟩ := hσ.mutBorrow_inv
        exact (ihTail _ _ rfl hc (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2.1 σ hr).lift
          fun σ' hσ' => .mutBorrow rfl rfl hσ'
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge hs _ hm _ σ hσ
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl⟩ := hσ.opaque_inv trivial
    exact .direct (Α := Α) (.shrBorrow rfl rfl hge hs) rfl rfl
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    have hwτ := (BC.Value.WellFormed.mutLoan_iff.mp hw).1
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hwτ τ (.nil rfl)).nil_congr (by simp) (by simp)
    · exact (ih rfl hwτ σ (hσ.mutLoan_inv hPi)).lift fun σ' hσ' => .mutLoan rfl hPi hσ'
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    have hwτ := (BC.Value.WellFormed.shrLoan_iff.mp hw).1
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hwτ τ (.nil rfl)).nil_congr (by simp) (by simp)
    · exact (ih rfl hwτ σ (hσ.shrLoan_inv hPi)).lift fun σ' hσ' => .shrLoan rfl hPi hσ'
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hle hge hp hf _ _ hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.resBorrow rfl rfl hle hge hp hf) rfl rfl
    | cons e Pi' =>
        obtain ⟨rfl, hr⟩ := hσ.resBorrow_inv
        exact (ihTail _ _ rfl hp (BC.Value.WellFormed.resBorrow_iff.mp hw).2.1 σ hr).lift
          fun σ' hσ' => .resBorrow rfl rfl hσ'
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hm' hdead hm _ σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.resBorrowActivate rfl rfl hm' hdead) rfl rfl
    | cons e Pi' =>
        obtain ⟨rfl, hr⟩ := hσ.resBorrow_inv
        exact .same (.mutBorrow rfl rfl hr)
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hm _ σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.resBorrowRight rfl rfl) rfl rfl
    | cons e Pi' =>
        obtain ⟨rfl, hr⟩ := hσ.mutBorrow_inv
        exact .same (.resBorrow rfl rfl hr)
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    have hwτ := (BC.Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hwτ τ_f (.nil rfl)).nil_congr (by simp) (by simp)
    · exact (ih rfl hwτ σ (hσ.resLoan_inv hPi)).lift fun σ' hσ' => .resLoan rfl hPi hσ'
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ hm _ σ hσ
    subst he₀ he₁ hm
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact .strip_eq (by simp)
    · exact .same (.mutLoan rfl hPi (hσ.resLoan_inv hPi))
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ hm _ σ hσ
    subst he₀ he₁ hm
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact .strip_eq (by simp)
    · exact .same (.resLoan rfl hPi (hσ.mutLoan_inv hPi))
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    have hwτ := (BC.Value.WellFormed.shrLoan_iff.mp hw).1
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hwτ τ (.nil rfl)).nil_congr (by simp) (by simp)
    · exact ih rfl hwτ σ (hσ.shrLoan_inv hPi)
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ hs _ hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.box rfl rfl hs) rfl rfl
    | cons e Pi' =>
        obtain ⟨rfl, hr⟩ := hσ.box_inv
        exact (ihTail _ _ rfl hs (BC.Value.WellFormed.box_iff.mp hw) σ hr).lift
          fun σ' hσ' => .box rfl rfl hσ'
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' he₀ he₁ hlen hτs _ hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.tuple rfl rfl hlen hτs) rfl rfl
    | cons e Pi' =>
        obtain ⟨k, x, rfl, hk, hr⟩ := hσ.tuple_inv
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
        exact (ihTail _ _ rfl (hτs k hlt)
            (BC.Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hlt)) σ hr).lift
          fun σ' hσ' => .tuple rfl rfl (List.getElem?_eq_getElem (hlen ▸ hlt)) hσ'
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ hf _ _ _ hm hw σ hσ
    subst he₀ he₁ hm
    exact .of_forgettable hD hw hf hσ
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    have hwτ := (BC.Value.WellFormed.mutLoan_iff.mp hw).1
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hwτ τ (.nil rfl)).nil_congr (by simp) (by simp)
    · exact ih rfl hwτ σ (hσ.mutLoan_inv hPi)
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    have hwτ := (BC.Value.WellFormed.shrLoan_iff.mp hw).1
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hwτ τ (.nil rfl)).nil_congr (by simp) (by simp)
    · exact ih rfl hwτ σ (hσ.shrLoan_inv hPi)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ hf _ _ hm hw σ hσ
    subst he₀ he₁ hm
    exact .of_forgettable hD hw hf hσ
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hw _ (.nil rfl)).nil_congr (by simp) (by simp)
    · exact (ih rfl hw σ hσ).lift fun σ' hσ' => .mutLoan rfl hPi hσ'
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw σ hσ
    subst he₀ he₁ hm
    by_cases hPi : Pi = []
    · subst hPi
      have he := hσ.nil_inv
      subst he
      exact (ih rfl hw _ (.nil rfl)).nil_congr (by simp) (by simp)
    · exact (ih rfl hw σ hσ).lift fun σ' hσ' => .shrLoan rfl hPi hσ'
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.adt rfl rfl hd hlenα hα hlenτ hτ) rfl rfl
    | cons e Pi' =>
        obtain ⟨n, k, ηs, T_d', x, rfl, hd', hlenη, hk, hr⟩ := hσ.adt_inv
        obtain rfl := hd.unique hd'
        have hw' := (BC.SubtypeM.adt (Α := Α) rfl rfl hd hlenα hα hlenτ hτ).wf_fwd hD hw
        obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := BC.Value.WellFormed.adt_iff.mp hw
        obtain rfl := hd.unique hdw
        obtain ⟨-, hargs', -⟩ := BC.Value.WellFormed.adt_iff.mp hw'
        have hok : BC.SubstWfOk D T_d Δ τs τs' :=
          ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
            fun v hv => (hargs' v hv).toL,
            List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
              simp only [List.getElem_map]
              exact (hτ j (by simpa using hj)).toShape,
            fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
        have hsub := BC.TypeDecl.fieldTypes_subtype (Α := ∅) (γs := ηs.map some)
          (hD.consistent hd) (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd)
          hok hlenα hα hlenτ hτ hargs hargs' k hlt
        have hlt' : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlt
        exact (ihTail _ _ rfl hsub (BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hlt) σ hr).lift
          fun σ' hσ' => .adt rfl rfl hd hlenη (List.getElem?_eq_getElem hlt') hσ'
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' he₀ he₁ hlenτ hc hlenυ hυ _ hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.cons rfl rfl hlenτ hc hlenυ hυ) rfl rfl
    | cons e Pi' =>
        obtain ⟨k, ηs, x, rfl, hk, hr⟩ := hσ.cons_inv
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
        exact (ihTail _ _ rfl (hυ k hlt)
            ((BC.Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hlt)) σ hr).lift
          fun σ' hσ' => .cons rfl rfl (List.getElem?_eq_getElem (hlenυ ▸ hlt)) hσ'
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf he₀ he₁ hd hlenα hlenτ hc hn hex hτf hlenυ hυ _
      hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.consAdt rfl rfl hd hlenα hlenτ hc hn hex hτf hlenυ hυ) rfl rfl
    | cons e Pi' =>
        obtain ⟨k, ηs, x, rfl, hk, hr⟩ := hσ.cons_inv
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
        have hk' : (T_d.fieldTypes n αs' τs' (ηs.map some))[k]? =
            some (τf[k]'(hlenυ ▸ hlt)) := by
          rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, ←
            BC.TypeDecl.fieldTypes_of_ctorExists_nil hex αs' τs' [], hτf]
          exact List.getElem?_eq_getElem _
        exact (ihTail _ _ rfl (hυ k hlt)
            ((BC.Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hlt)) σ hr).lift
          fun σ' hσ' => .adt rfl rfl hd (by simp [hex]) hk' hσ'
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf he₀ he₁ hd hlenα hone hex0 hlenτ hc hτf hlenυ hυ _
      hm hw σ hσ
    subst he₀ he₁ hm
    cases Pi with
    | nil =>
        have he := hσ.nil_inv
        subst he
        exact .direct (Α := Α) (.adtStruct rfl rfl hd hlenα hone hex0 hlenτ hc hτf hlenυ hυ) rfl rfl
    | cons e Pi' =>
        obtain ⟨n, k, ηs, T_d', x, rfl, hd', -, hk, hr⟩ := hσ.adt_inv
        obtain rfl := hd.unique hd'
        obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
        have hwx := BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hlt
        have hn : n = 0 := by
          by_contra hn
          have hnone : T_d.constructors[n]? = none :=
            List.getElem?_eq_none (by omega)
          simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, hnone] at hlt
        subst hn
        have hft : T_d.fieldTypes 0 αs τs (ηs.map some) = τf := by
          rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0, ←
            BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0 αs τs [], hτf]
        have hkf : k < τf.length := by
          rw [← hft]
          exact hlt
        have hx : (T_d.fieldTypes 0 αs τs (ηs.map some))[k] = τf[k] := by
          simp only [hft]
        rw [hx] at hr hwx
        exact (ihTail _ _ rfl (hυ k hkf) hwx σ hr).lift
          fun σ' hσ' => .cons rfl rfl (List.getElem?_eq_getElem (hlenυ ▸ hkf)) hσ'
  case fnPtr =>
    intro Γ Γ' Γ'' Γ''' Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ' hrd hrd' hlen
      hfresh hcl hΓ'' hδ hΓ''' hιlen hιlive hcl' hsat hargs hret _ _ hm _ σ hσ
    subst hm
    obtain ⟨C₀, τs₀, τ₀, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes hrd
    obtain ⟨C₁, τs₁, τ₁, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes hrd'
    obtain ⟨rfl, rfl⟩ := hσ.opaque_inv trivial
    exact .direct (Α := Α) (.fnPtr hγ hΓ' hrd hrd' hlen hfresh hcl hΓ'' hδ hΓ''' hιlen hιlive hcl' hsat
      hargs hret) rfl rfl
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀ he₁ hm' hm _ σ hσ
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl⟩ := hσ.opaque_inv trivial
    exact .direct (Α := Α) (.symbolicElim rfl rfl hm') rfl rfl
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ hm' hs _ hm _ σ hσ
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl⟩ := hσ.opaque_inv trivial
    exact .direct (Α := Α) (.symbolicSubtype rfl rfl hm' hs) rfl rfl
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ h₀ h₁ _ _ hm _ σ hσ
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl⟩ := hσ.opaque_inv trivial
    exact .direct (Α := Α) (.ifThenElse rfl rfl h₀ h₁) rfl rfl
  case sharedShrLoanLeft =>
    intros
    subst_vars
    contradiction
  case sharedBot =>
    intros
    subst_vars
    contradiction
  case sharedMutLoanRight =>
    intros
    subst_vars
    contradiction
  case sharedResLoan =>
    intros
    subst_vars
    contradiction
  case sharedResLoanActivate =>
    intros
    subst_vars
    contradiction
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype => intros; trivial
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
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- **The positional core of L2.** A type `σ` read along `Π` in the source of a plain
    subtyping derivation `Γ, Α ⊢ τ ≤ τ'` from a well-formed `τ` either has, after `strip`, a
    forgettable plain supertype (the derivation forgets the region: Subtype-Bot,
    Subtype-MutableLoan-Right), or is related, after `strip`, at some shared-loan set, to a
    type read along `Π` in `τ'`. -/
theorem SelfCover.URead.subtype (hD : D.WellFormed) (Pi : List SelfCover.UProj) :
    SelfCover.PosStmt D Δ Pi := by
  induction Pi with
  | nil => exact SelfCover.posStmt_core hD [] fun _ _ h => nomatch h
  | cons e Pi' ih =>
      refine SelfCover.posStmt_core hD (e :: Pi') fun _ _ h => ?_
      injection h with _ h
      subst h
      exact ih

/-- `uread` is functional. -/
theorem SelfCover.URead.det {τ σ₁ σ₂ : BC.Value} {Pi : List SelfCover.UProj}
    (h₁ : SelfCover.URead D τ Pi σ₁) (h₂ : SelfCover.URead D τ Pi σ₂) : σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | nil he => exact he.trans h₂.nil_inv.symm
  | mutLoan he hne _ ih =>
      subst he
      exact ih (h₂.mutLoan_inv hne)
  | shrLoan he hne _ ih =>
      subst he
      exact ih (h₂.shrLoan_inv hne)
  | resLoan he hne _ ih =>
      subst he
      exact ih (h₂.resLoan_inv hne)
  | box he hP _ ih =>
      subst he hP
      exact ih h₂.box_inv.2
  | mutBorrow he hP _ ih =>
      subst he hP
      exact ih h₂.mutBorrow_inv.2
  | resBorrow he hP _ ih =>
      subst he hP
      exact ih h₂.resBorrow_inv.2
  | tuple he hP hk _ ih =>
      subst he hP
      obtain ⟨k', x', he', hk', hr'⟩ := h₂.tuple_inv
      cases he'
      rw [hk] at hk'
      cases hk'
      exact ih hr'
  | cons he hP hk _ ih =>
      subst he hP
      obtain ⟨k', ηs', x', he', hk', hr'⟩ := h₂.cons_inv
      cases he'
      rw [hk] at hk'
      cases hk'
      exact ih hr'
  | adt he hP hd _ hk _ ih =>
      subst he hP
      obtain ⟨n', k', ηs', T_d', x', he', hd', -, hk', hr'⟩ := h₂.adt_inv
      cases he'
      obtain rfl := hd.unique hd'
      rw [hk] at hk'
      cases hk'
      exact ih hr'

/-- `uread^k` is functional. -/
theorem SelfCover.UReadIter.det {τ σ₁ σ₂ : BC.Value} {Pi : List SelfCover.UProj} {k : Nat}
    (h₁ : SelfCover.UReadIter D τ Pi k σ₁) (h₂ : SelfCover.UReadIter D τ Pi k σ₂) :
    σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | zero he =>
      cases h₂ with
      | zero he' => exact he.trans he'.symm
  | succ _ hr ih =>
      cases h₂ with
      | succ hi' hr' =>
          obtain rfl := ih hi'
          exact hr.det hr'

/-- Along a non-empty path, `uread` reads through the outer loan wrappers. -/
theorem SelfCover.URead.of_strip {τ σ : BC.Value} {Pi : List SelfCover.UProj} (hne : Pi ≠ [])
    (hwf : τ.WellFormed D Δ) (h : SelfCover.URead D (SelfCover.strip τ) Pi σ) :
    SelfCover.URead D τ Pi σ := by
  induction τ using SelfCover.strip_induct with
  | case1 α x ih =>
      have hwx := (BC.Value.WellFormed.mutLoan_iff.mp hwf).1
      exact .mutLoan rfl hne (ih hwx (by simpa only [SelfCover.strip_mutLoan] using h))
  | case2 α x ih =>
      have hwx := (BC.Value.WellFormed.shrLoan_iff.mp hwf).1
      exact .shrLoan rfl hne (ih hwx (by simpa only [SelfCover.strip_shrLoan] using h))
  | case3 α p c β f ih =>
      have hw := BC.Value.WellFormed.resLoan_iff.mp hwf
      exact .resLoan rfl hne (ih hw.2.2.2.2.1 (by simpa only [SelfCover.strip_resLoan] using h))
  | case4 τ h₁ h₂ h₃ => rwa [SelfCover.strip_eq_self τ h₁ h₂ h₃] at h

theorem SelfCover.URead.to_strip {τ σ : BC.Value} {Pi : List SelfCover.UProj} (hne : Pi ≠ [])
    (h : SelfCover.URead D τ Pi σ) : SelfCover.URead D (SelfCover.strip τ) Pi σ := by
  induction τ using SelfCover.strip_induct with
  | case1 α x ih => simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih (h.mutLoan_inv hne)
  | case2 α x ih => simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih (h.shrLoan_inv hne)
  | case3 α p c β f ih => simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih (h.resLoan_inv hne)
  | case4 τ h₁ h₂ h₃ => rwa [SelfCover.strip_eq_self τ h₁ h₂ h₃]

theorem SelfCover.strip_wellFormed {τ : BC.Value} (hwf : τ.WellFormed D Δ) :
    (SelfCover.strip τ).WellFormed D Δ := by
  induction τ using SelfCover.strip_induct with
  | case1 α x ih =>
      simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1
  | case2 α x ih =>
      simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1
  | case3 α p c β f ih =>
      simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1
  | case4 τ h₁ h₂ h₃ => rwa [SelfCover.strip_eq_self τ h₁ h₂ h₃]

theorem SelfCover.UReadIter.wellFormed (hD : D.WellFormed) {τ σ : BC.Value}
    {Pi : List SelfCover.UProj} {k : Nat} (h : SelfCover.UReadIter D τ Pi k σ)
    (hwf : τ.WellFormed D Δ) : σ.WellFormed D Δ := by
  induction h with
  | zero he =>
      subst he
      exact hwf
  | succ _ hr ih => exact hr.wellFormed hD ih

/-- The positional lemma along `uread^k`: a forgettable supertype, once reached, persists
    at every further depth. -/
theorem SelfCover.UReadIter.subtype (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ τ' : BC.Value} (h : BC.Subtype D Δ Γ Α τ τ') (hwf : τ.WellFormed D Δ)
    {Pi : List SelfCover.UProj} (hne : Pi ≠ []) {k : Nat} {σ : BC.Value}
    (hσ : SelfCover.UReadIter D τ Pi k σ) :
    SelfCover.FallbackBC D Δ Γ (SelfCover.strip σ) ∨
      ∃ σ', SelfCover.UReadIter D τ' Pi k σ' ∧
        ∃ Α', BC.Subtype D Δ Γ Α' (SelfCover.strip σ) (SelfCover.strip σ') := by
  induction hσ with
  | zero he =>
      subst he
      rcases SelfCover.URead.subtype hD [] h hwf _ (.nil rfl) with hf | ⟨σ', hr, Α', hs⟩
      · exact .inl hf
      · have he := hr.nil_inv
        subst he
        exact .inr ⟨_, .zero rfl, Α', hs⟩
  | @succ k ρ σ hi hr ih =>
      have hwρ := SelfCover.strip_wellFormed (hi.wellFormed hD hwf)
      have hr' := hr.to_strip hne
      rcases ih with ⟨ρ', Α₁, Α₂, hsub, hforg⟩ | ⟨ρ', hi', Α', hs⟩
      · rcases SelfCover.URead.subtype hD Pi hsub hwρ σ hr' with hf | ⟨σ', hr'', Α'', hs'⟩
        · exact .inl hf
        · have hwρ' := hsub.wf_fwd hD hwρ
          obtain ⟨Α₃, inside₃, hf₃⟩ := hr''.forgettable hD hwρ' hforg
          obtain ⟨Α₄, inside₄, hf₄⟩ :=
            SelfCover.strip_forgettable hD σ' (hr''.wellFormed hD hwρ') hf₃
          exact .inl ⟨SelfCover.strip σ', Α'', Α₄, hs', SelfCover.forgettable_true hf₄⟩
      · rcases SelfCover.URead.subtype hD Pi hs hwρ σ hr' with hf | ⟨σ', hr'', Α'', hs'⟩
        · exact .inl hf
        · exact .inr ⟨σ', .succ hi' (hr''.of_strip hne (hi'.wellFormed hD (h.wf_fwd hD hwf))),
          Α'', hs'⟩

/-- **L2, plain case.** The cover of `τ_f` by a well-formed ghost survives plain subtyping
    of the ghost. -/
theorem SelfCover.CoversBC.subtype (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet}
    {H : Finset Lifetime} {τ_f τ_c τ'_c : BC.Value} (hwf : τ_c.WellFormed D Δ)
    (h : BC.Subtype D Δ Γ Α τ_c τ'_c) (hc : SelfCover.CoversBC D Δ Γ H τ_f τ_c) :
    SelfCover.CoversBC D Δ Γ H τ_f τ'_c := by
  rcases hc with hfb | ⟨Pi, k₀, hne, hinst, hcov⟩
  · exact .inl hfb
  · by_cases hfb : ∃ k ≥ k₀, ∃ σ, SelfCover.UReadIter D τ_c Pi k σ ∧
        SelfCover.FallbackBC D Δ Γ (SelfCover.strip σ)
    · obtain ⟨k, hk, σ, hσ, hf⟩ := hfb
      obtain ⟨Α₁, hs⟩ := (hcov k hk).2 σ hσ
      exact .inl (hf.of_subtype hs)
    · refine .inr ⟨Pi, k₀, hne, hinst, fun k hk => ?_⟩
      obtain ⟨σ, hσ⟩ := (hcov k hk).1
      obtain ⟨Α₁, hs₁⟩ := (hcov k hk).2 σ hσ
      rcases SelfCover.UReadIter.subtype hD h hwf hne hσ with hf | ⟨σ', hσ', Α₂, hs₂⟩
      · exact absurd ⟨k, hk, σ, hσ, hf⟩ hfb
      · refine ⟨⟨σ', hσ'⟩, fun τ hτ => ?_⟩
        obtain rfl := hτ.det hσ'
        exact ⟨Α₁ ∪ Α₂, .transRule (BC.SubtypeM.mono_alpha hs₁ Finset.subset_union_left)
          (BC.SubtypeM.mono_alpha hs₂ Finset.subset_union_right)⟩

end BorrowCheck.LLBCA

end
