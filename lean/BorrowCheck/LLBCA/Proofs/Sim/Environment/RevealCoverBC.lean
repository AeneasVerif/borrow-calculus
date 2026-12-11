module

public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.FieldTypesExists

/-!
# Covers of an up-closed live set of lifetimes in BC types

Proof-only. Fix a set `U` of lifetimes live in `Γ` and closed upwards along the constraints of
`Γ` (`LftCtx.UpLive`). A *mention* of `U` is the head of a mutable loan `mut_loan u τ`, of a
reserved loan `resl(…, u, …)` (its loan lifetime) or of a reserved borrow `&u res …`, with
`u ∈ U`. Subtyping cannot move such a head to a head without a member of `U` (Subtype-MutableLoan
needs `u ≤ β`, hence `β ∈ U`; the Dead-Left rules need `u` dead), so a type whose mentions all lie
below a forgettable subterm is only below types of the same kind (`HeadCover.of_subtype`). In
particular a type below a `U`-free type has every mention of `U` below a forgettable subterm
(`reports/bc3-assess-outer-bot.md` §2, step 3; `reports/bc3-hcs-design-v16.md` §5.11).

`HeadCover τ` reads the head of `τ`: either `τ` is forgettable, or `τ` mentions no member of `U`,
or the head of `τ` is not a mention and its children are covered; loans are read hereditarily, as
in `ForgetHead`. `Cover τ` closes `HeadCover` downwards along regular subtyping.

A live, unconstrained `a` (`LftCtx.LiveFree`) gives the one-name case `U = {a}`
(`LftCtx.LiveFree.revealFree`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only: `a` is live and no constraint of `Γ` mentions it. -/
def LftCtx.LiveFree (Γ : LftCtx) (a : Lifetime) : Prop :=
  a ∈ Γ.live ∧ ∀ c ∈ Γ.constraints, c.shorter ≠ a ∧ c.longer ≠ a

/-- Proof-only: `U` is a set of live lifetimes closed upwards along the constraints of `Γ`. -/
structure LftCtx.UpLive (Γ : LftCtx) (U : Finset Lifetime) : Prop where
  live : ∀ u ∈ U, u ∈ Γ.live
  up : ∀ c ∈ Γ.constraints, c.shorter ∈ U → c.longer ∈ U

/-- Proof-only: `a` heads an up-closed live set `U`, and no constraint has `a` on its longer
    side. -/
structure LftCtx.RevealFree (Γ : LftCtx) (a : Lifetime) (U : Finset Lifetime) : Prop
    extends Γ.UpLive U where
  mem : a ∈ U
  noIn : ∀ c ∈ Γ.constraints, c.longer ≠ a

/-- Only members of `U` are above a member of an up-closed live set `U`. -/
theorem LftCtx.UpLive.le_mem {Γ : LftCtx} {U : Finset Lifetime} (hU : Γ.UpLive U)
    {α β : Option Lifetime} (h : LftLe Γ α β) : ∀ u ∈ U, α = some u → ∃ u' ∈ U, β = some u' := by
  induction h with
  | refl he => intro u hu hα; exact ⟨u, hu, he ▸ hα⟩
  | assum hc =>
      intro u hu hα
      cases hα
      exact ⟨_, hU.up _ hc hu, rfl⟩
  | trans _ _ ih₁ ih₂ =>
      intro u hu hα
      obtain ⟨u', hu', hβ⟩ := ih₁ u hu hα
      exact ih₂ u' hu' hβ
  | deadLe hd =>
      intro u hu hα
      subst hα
      exact absurd (hU.live u hu) (LftDead.not_live hd)

/-- Below the head `a` of a reveal-free set there is only `a` itself and the dead lifetimes. -/
theorem LftCtx.RevealFree.le_eq' {Γ : LftCtx} {a : Lifetime} {U : Finset Lifetime}
    (ha : Γ.RevealFree a U) {α β : Option Lifetime} (h : LftLe Γ α β) :
    β = some a → α = some a ∨ LftDead Γ α := by
  induction h with
  | refl he => intro hβ; exact .inl (he ▸ hβ)
  | assum hc =>
      intro hβ
      cases hβ
      exact absurd rfl (ha.noIn _ hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro hγ
      rcases ih₂ hγ with hβ | hd
      · exact ih₁ hβ
      · exact .inr (hd.leDead h₁)
  | deadLe hd => exact fun _ => .inr hd

/-- A member of a live set is not dead. -/
theorem LftCtx.UpLive.not_dead {Γ : LftCtx} {U : Finset Lifetime} (hU : Γ.UpLive U)
    {α : Option Lifetime} (h : LftDead Γ α) : ∀ u ∈ U, α ≠ some u := by
  rintro u hu rfl
  exact LftDead.not_live h (hU.live u hu)

/-- A live, unconstrained `a` is the head of the reveal-free set `{a}`. -/
theorem LftCtx.LiveFree.revealFree {Γ : LftCtx} {a : Lifetime} (ha : Γ.LiveFree a) :
    Γ.RevealFree a {a} where
  live u hu := by
    rw [Finset.mem_singleton.mp hu]
    exact ha.1
  up c hc hs := absurd (Finset.mem_singleton.mp hs) (ha.2 c hc).1
  mem := Finset.mem_singleton_self a
  noIn c hc := (ha.2 c hc).2

mutual

/-- Proof-only: the head of a BC type covers the mentions of `U` (see the module docstring). -/
inductive HeadCover (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (U : Finset Lifetime) : Ty → Prop
  | forget {τ : Ty} : Forgettable D Δ Γ ∅ true τ → HeadCover D Δ Γ U τ
  | clean {τ : Ty} : Disjoint U τ.lifetimes → HeadCover D Δ Γ U τ
  | box {τ : Ty} : Cover D Δ Γ U τ → HeadCover D Δ Γ U (.box τ)
  | tuple {τs : List Ty} : (∀ τ ∈ τs, Cover D Δ Γ U τ) → HeadCover D Δ Γ U (.tuple τs)
  | mutBorrow {β : Option LftVar} {p c : Ty} : Cover D Δ Γ U c →
      HeadCover D Δ Γ U (.mutBorrow β p c)
  | shrBorrow {β : Option LftVar} {τ : Ty} : HeadCover D Δ Γ U (.shrBorrow β τ)
  | mutLoan {β : Option LftVar} {τ : Ty} : (∀ u ∈ U, LftVar.toFree? β ≠ some u) →
      HeadCover D Δ Γ U τ → HeadCover D Δ Γ U (.mutLoan β τ)
  | shrLoan {β : Option LftVar} {τ : Ty} : HeadCover D Δ Γ U τ →
      HeadCover D Δ Γ U (.shrLoan β τ)
  | resBorrow {α β : Option LftVar} {p f : Ty} : (∀ u ∈ U, LftVar.toFree? α ≠ some u) →
      Cover D Δ Γ U p → HeadCover D Δ Γ U (.resBorrow α p β f)
  | resLoan {α β : Option LftVar} {p c f : Ty} : (∀ u ∈ U, LftVar.toFree? β ≠ some u) →
      Cover D Δ Γ U c → HeadCover D Δ Γ U f → HeadCover D Δ Γ U (.resLoan α p c β f)
  | cons {T : String} {n : Nat} {τs υs : List Ty} : (∀ υ ∈ υs, Cover D Δ Γ U υ) →
      HeadCover D Δ Γ U (.cons T n τs υs)
  | adt {T : String} {αs : List (Option LftVar)} {τs : List Ty} :
      (∀ T_d, D.HasTypeDecl T T_d → ∀ n (γs : List (Option Lifetime)), (∀ u ∈ U, some u ∉ γs) →
        ∀ τ ∈ T_d.fieldTypesExists n (αs.map LftVar.toFree?) τs γs, Cover D Δ Γ U τ) →
      HeadCover D Δ Γ U (.adt T αs τs)
  | fnPtr {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
      HeadCover D Δ Γ U (.fnPtr n C τs τ)
  | ifThenElse {s : SymbolicId} {τ₀ τ₁ : Ty} : Cover D Δ Γ U τ₀ → Cover D Δ Γ U τ₁ →
      HeadCover D Δ Γ U (.ifThenElse s τ₀ τ₁)
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} :
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, Cover D Δ Γ U υ) → HeadCover D Δ Γ U (.variants T τs V)

/-- Proof-only: `HeadCover` closed downwards along regular subtyping. -/
inductive Cover (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (U : Finset Lifetime) : Ty → Prop
  | head {τ : Ty} : HeadCover D Δ Γ U τ → Cover D Δ Γ U τ
  | sub {Α : LftSet} {τ τ' : Ty} : SubtypeM D Δ Γ Α .regular τ τ' → τ.WellFormed D Δ →
      Cover D Δ Γ U τ' → Cover D Δ Γ U τ

end

/-- Proof-only: the premises of the structural `HeadCover` rule matching the head of `τ`. -/
def HeadCover.Unpacked (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (U : Finset Lifetime) :
    Ty → Prop
  | .box τ => Cover D Δ Γ U τ
  | .tuple τs => ∀ τ ∈ τs, Cover D Δ Γ U τ
  | .mutBorrow _ _ c => Cover D Δ Γ U c
  | .mutLoan β τ => (∀ u ∈ U, LftVar.toFree? β ≠ some u) ∧ HeadCover D Δ Γ U τ
  | .shrLoan _ τ => HeadCover D Δ Γ U τ
  | .resBorrow α p _ _ => (∀ u ∈ U, LftVar.toFree? α ≠ some u) ∧ Cover D Δ Γ U p
  | .resLoan _ _ c β f =>
      (∀ u ∈ U, LftVar.toFree? β ≠ some u) ∧ Cover D Δ Γ U c ∧ HeadCover D Δ Γ U f
  | .cons _ _ _ υs => ∀ υ ∈ υs, Cover D Δ Γ U υ
  | .adt T αs τs => ∀ T_d, D.HasTypeDecl T T_d → ∀ n (γs : List (Option Lifetime)),
      (∀ u ∈ U, some u ∉ γs) → ∀ τ ∈ T_d.fieldTypesExists n (αs.map LftVar.toFree?) τs γs, Cover D Δ Γ U τ
  | .ifThenElse _ τ₀ τ₁ => Cover D Δ Γ U τ₀ ∧ Cover D Δ Γ U τ₁
  | .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Cover D Δ Γ U υ
  | _ => True

theorem mem_foldl_lifetimes_iff {l : List Ty} {acc : Finset Lifetime} {x : Lifetime} :
    x ∈ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc ↔ x ∈ acc ∨ ∃ τ ∈ l, x ∈ τ.lifetimes := by
  induction l generalizing acc with
  | nil => simp
  | cons τ l ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨σ, hσ, h⟩)
        · exact .inl h
        · exact .inr ⟨τ, .inl rfl, h⟩
        · exact .inr ⟨σ, .inr hσ, h⟩
      · rintro (h | ⟨σ, rfl | hσ, h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨σ, hσ, h⟩

theorem not_mem_freeLifetimes {β : Option LftVar} {a : Lifetime}
    (h : a ∉ LftVar.freeLifetimes β) : LftVar.toFree? β ≠ some a := by
  intro he
  apply h
  simp [LftVar.freeLifetimes, he]

/-- The instantiated field types of a folded ADT mention no lifetime that neither its arguments
    nor the existential lifetimes mention. -/
theorem not_mem_fieldTypes_lifetimes {a : Lifetime} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Ty} {γs : List (Option Lifetime)}
    (h : a ∉ (Ty.adt T αs τs).lifetimes) (hγ : some a ∉ γs) :
    ∀ τ ∈ T_d.fieldTypesExists n (αs.map LftVar.toFree?) τs γs, a ∉ τ.lifetimes := by
  simp only [Ty.lifetimes, Finset.mem_union, not_or, mem_foldl_lifetimes_iff,
    Finset.notMem_empty, false_or, not_exists, not_and] at h
  intro τ hτ hmem
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.mem_map] at hτ
  obtain ⟨σ, -, rfl⟩ := hτ
  rcases Ty.mem_substDecl_lifetimes _ hmem with hlft | ⟨v, hv, hvmem⟩
  · obtain ⟨o, ho, hoeq⟩ := List.mem_map.mp hlft
    cases o with
    | none => simp [LftVar.ofOpt] at hoeq
    | some b =>
        have hb : b = a := by simpa [LftVar.ofOpt] using hoeq
        subst hb
        rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨β, hβ, hβe⟩ := List.mem_map.mp (TypeDecl.mem_of_mem_mapIdx_getD ho)
          apply h.1
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨β, hβ, by simp [hβe]⟩
        · exact hγ ho
  · exact h.2 v hv hvmem

/-- A type that mentions no member of `U` is covered. -/
theorem HeadCover.of_clean {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {U : Finset Lifetime}
    {τ : Ty} (h : ∀ u ∈ U, u ∉ τ.lifetimes) : HeadCover D Δ Γ U τ :=
  .clean (Finset.disjoint_left.mpr h)

/-- A type that mentions no member of `U` gives the premises of its structural rule. -/
theorem HeadCover.unpacked_of_clean {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U : Finset Lifetime} {τ : Ty} (h : Disjoint U τ.lifetimes) :
    HeadCover.Unpacked D Δ Γ U τ := by
  have h' := Finset.disjoint_left.mp h
  cases τ with
  | box τ => exact .head (.of_clean fun u hu hm => h' hu (by simpa [Ty.lifetimes] using hm))
  | tuple τs =>
      exact fun τ hτ => .head (.of_clean fun u hu hm => h' hu (by
        simp only [Ty.lifetimes]
        exact mem_foldl_lifetimes_iff.mpr (.inr ⟨τ, hτ, hm⟩)))
  | mutBorrow β p c =>
      exact .head (.of_clean fun u hu hm => h' hu (by
        simp only [Ty.lifetimes, Finset.mem_union]
        exact .inr hm))
  | mutLoan β τ =>
      simp only [Ty.lifetimes, Finset.mem_union, not_or] at h'
      exact ⟨fun u hu => not_mem_freeLifetimes (h' hu).1, .of_clean fun u hu => (h' hu).2⟩
  | shrLoan β τ =>
      simp only [Ty.lifetimes, Finset.mem_union, not_or] at h'
      exact .of_clean fun u hu => (h' hu).2
  | resBorrow α p β f =>
      simp only [Ty.lifetimes, Finset.mem_union, not_or] at h'
      exact ⟨fun u hu => not_mem_freeLifetimes (h' hu).1.1.1,
        .head (.of_clean fun u hu => (h' hu).1.1.2)⟩
  | resLoan α p c β f =>
      simp only [Ty.lifetimes, Finset.mem_union, not_or] at h'
      exact ⟨fun u hu => not_mem_freeLifetimes (h' hu).1.2,
        .head (.of_clean fun u hu => (h' hu).1.1.2), .of_clean fun u hu => (h' hu).2⟩
  | cons T n τs υs =>
      exact fun υ hυ => .head (.of_clean fun u hu hm => h' hu (by
        simp only [Ty.lifetimes]
        exact mem_foldl_lifetimes_iff.mpr (.inr ⟨υ, hυ, hm⟩)))
  | adt T αs τs =>
      exact fun _ _ _ _ hγ τ hτ =>
        .head (.of_clean fun u hu => not_mem_fieldTypes_lifetimes (h' hu) (hγ u hu) τ hτ)
  | ifThenElse s τ₀ τ₁ =>
      simp only [Ty.lifetimes, Finset.mem_union, not_or] at h'
      exact ⟨.head (.of_clean fun u hu => (h' hu).1), .head (.of_clean fun u hu => (h' hu).2)⟩
  | variants T τs V =>
      exact fun υs hV υ hυ => .head (.of_clean fun u hu hm =>
        h' hu (Ty.mem_lifetimes_variants.mpr ⟨υs, hV, υ, hυ, hm⟩))
  | lit _ | var _ | shrBorrow _ _ | bot _ | fnPtr _ _ _ _ | symbolic _ _ => trivial

/-- Reading the head: a covered head is forgettable or gives the premises of its rule. -/
theorem HeadCover.unpack {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {U : Finset Lifetime} {τ : Ty}
    (h : HeadCover D Δ Γ U τ) :
    Forgettable D Δ Γ ∅ true τ ∨ HeadCover.Unpacked D Δ Γ U τ := by
  cases h with
  | forget hf => exact .inl hf
  | clean hc => exact .inr (HeadCover.unpacked_of_clean hc)
  | box h => exact .inr h
  | tuple h => exact .inr h
  | mutBorrow h => exact .inr h
  | shrBorrow => exact .inr trivial
  | mutLoan hβ h => exact .inr ⟨hβ, h⟩
  | shrLoan h => exact .inr h
  | resBorrow hα h => exact .inr ⟨hα, h⟩
  | resLoan hβ hc hf => exact .inr ⟨hβ, hc, hf⟩
  | cons h => exact .inr h
  | adt h => exact .inr h
  | fnPtr => exact .inr trivial
  | ifThenElse h₀ h₁ => exact .inr ⟨h₀, h₁⟩
  | variants h => exact .inr h

/-- The premises of the structural rule give the covered head back. -/
theorem HeadCover.repack {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {U : Finset Lifetime} :
    ∀ {τ : Ty}, HeadCover.Unpacked D Δ Γ U τ → HeadCover D Δ Γ U τ
  | .box _, h => .box h
  | .tuple _, h => .tuple h
  | .mutBorrow _ _ _, h => .mutBorrow h
  | .mutLoan _ _, h => .mutLoan h.1 h.2
  | .shrLoan _ _, h => .shrLoan h
  | .resBorrow _ _ _ _, h => .resBorrow h.1 h.2
  | .resLoan _ _ _ _ _, h => .resLoan h.1 h.2.1 h.2.2
  | .cons _ _ _ _, h => .cons h
  | .adt _ _ _, h => .adt h
  | .ifThenElse _ _ _, h => .ifThenElse h.1 h.2
  | .variants _ _ _, h => .variants h
  | .shrBorrow _ _, _ => .shrBorrow
  | .fnPtr _ _ _ _, _ => .fnPtr
  | .lit _, _ => .of_clean (by simp [Ty.lifetimes])
  | .var _, _ => .of_clean (by simp [Ty.lifetimes])
  | .bot _, _ => .of_clean (by simp [Ty.lifetimes])
  | .symbolic _ _, _ => .of_clean (by simp [Ty.lifetimes])

/-- A type below a forgettable type is covered. -/
theorem HeadCover.of_forget_sub {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {U : Finset Lifetime}
    {Α : LftSet} {σ τ : Ty} (h : SubtypeM D Δ Γ Α .regular σ τ)
    (hf : Forgettable D Δ Γ ∅ true τ) : HeadCover D Δ Γ U σ :=
  .forget (Forgettable.subtype h hf.change_alpha_inside).change_alpha_inside

/-- **Covered heads go down regular subtyping**: the premises of the structural rule at the
    target of a regular subtyping derivation from a well-formed source give a covered head at
    the source, `U` being live and closed upwards. -/
theorem headCover_block {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) (U : Finset Lifetime) :
    ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {σ τ : Ty}
      (h : SubtypeM D Δ Γ Α m σ τ),
      (fun Γ _ m σ τ _ => m = .regular → Γ.UpLive U → σ.WellFormed D Δ →
        HeadCover.Unpacked D Δ Γ U τ → HeadCover D Δ Γ U σ) Γ Α m σ τ h := by
  intro Γ Α m σ τ h
  have lift : ∀ {Γ : LftCtx} {Α : LftSet} {σ τ : Ty},
      SubtypeM D Δ Γ Α .regular σ τ →
      (SubtypeMode.regular = .regular → Γ.UpLive U → σ.WellFormed D Δ →
        HeadCover.Unpacked D Δ Γ U τ → HeadCover D Δ Γ U σ) →
      Γ.UpLive U → σ.WellFormed D Δ → HeadCover D Δ Γ U τ → HeadCover D Δ Γ U σ := by
    intro Γ Α σ τ hs ih hfree hw hH
    rcases hH.unpack with hf | hu
    · exact HeadCover.of_forget_sub hs hf
    · exact ih rfl hfree hw hu
  refine @SubtypeM.recAll D Δ
      (fun Γ _ m σ τ _ => m = .regular → Γ.UpLive U → σ.WellFormed D Δ →
        HeadCover.Unpacked D Δ Γ U τ → HeadCover D Δ Γ U σ)
      (fun _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight
      ?sharedResLoan ?sharedResLoanActivate ?covariant ?contravariant ?invariant ?fSubtype
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants Γ Α m σ τ h
  case refl =>
    intro Γ Α m v₀ τ he _ _ _ hU
    subst he
    exact HeadCover.repack hU
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hm hfree hw hU
    subst hm
    exact lift h₀ ih₀ hfree hw (ih₁ rfl hfree (h₀.wf_fwd hD hw) hU)
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀
    intros
    subst he₀
    exact .of_clean (by simp [Ty.lifetimes])
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ _ _ hc _ _ hm _ hw hU
    subst he₀ he₁ hm
    exact .mutBorrow (.sub hc (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hU)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀
    intros
    subst he₀
    exact .shrBorrow
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hs ih hm hfree hw hU
    subst he₀ he₁ hm
    simp only [HeadCover.Unpacked, LftVar.toFree?_bind_free] at hU
    refine .mutLoan ?_ (lift hs ih hfree (Ty.WellFormed.mutLoan_iff.mp hw).1 hU.2)
    rw [LftVar.toFree?_bind_free]
    intro u hu hα
    obtain ⟨u', hu', hβ⟩ := hfree.le_mem hle u hu hα
    exact hU.1 u' hu' hβ
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ hs ih hm hfree hw hU
    subst he₀ he₁ hm
    exact .shrLoan (lift hs ih hfree (Ty.WellFormed.shrLoan_iff.mp hw).1 hU)
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hα _ hp _ _ _ hm hfree hw hU
    subst he₀ he₁ hm
    simp only [HeadCover.Unpacked, LftVar.toFree?_bind_free] at hU
    refine .resBorrow ?_ (.sub hp (Ty.WellFormed.resBorrow_iff.mp hw).2.1 hU.2)
    rw [LftVar.toFree?_bind_free]
    intro u hu h
    obtain ⟨u', hu', h'⟩ := hfree.le_mem hα u hu h
    exact hU.1 u' hu' h'
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hdead _ hfree _ hU
    subst he₀ he₁
    refine .resBorrow ?_ hU
    rw [LftVar.toFree?_bind_free]
    exact hfree.not_dead hdead
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ hU
    subst he₀ he₁
    exact .mutBorrow hU.2
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ hβ _ hc hf _ _ ihf hm
      hfree hw hU
    subst he₀ he₁ hm
    simp only [HeadCover.Unpacked, LftVar.toFree?_bind_free] at hU
    obtain ⟨-, -, -, hwc, hwf, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
    refine .resLoan ?_ (.sub hc hwc hU.2.1) (lift hf ihf hfree hwf hU.2.2)
    rw [LftVar.toFree?_bind_free]
    intro u hu h
    obtain ⟨u', hu', h'⟩ := hfree.le_mem hβ u hu h
    exact hU.1 u' hu' h'
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ hforg _ _ _ hw hU
    subst he₀ he₁
    obtain ⟨hpc, -, hwp, hwc, -, hcα, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
    obtain ⟨-, hfc⟩ := Forgettable.mutBorrow_inv hD
      (Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, hcα⟩) hforg
    exact .resLoan hU.1 (.head (.forget hfc.change_alpha_inside)) hU.2
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ hU
    subst he₀ he₁
    exact .mutLoan hU.1 hU.2.2
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ ih hm hfree hw hU
    subst he₀ he₁ hm
    exact .shrLoan (ih rfl hfree (Ty.WellFormed.shrLoan_iff.mp hw).1 hU)
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ hs _ hm _ hw hU
    subst he₀ he₁ hm
    exact .box (.sub hs (Ty.WellFormed.box_iff.mp hw) hU)
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' he₀ he₁ hlen hall _ hm _ hw hU
    subst he₀ he₁ hm
    refine .tuple fun τ hτ => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact .sub (hall i hi) (Ty.WellFormed.tuple_iff.mp hw _ hτ)
      (hU _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hforg _ _ _ _ _ _ _
    subst he₀
    exact .forget hforg.to_inside.change_alpha_inside
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead _ ih hm hfree hw hU
    subst he₀ he₁ hm
    refine .mutLoan ?_ (ih rfl hfree (Ty.WellFormed.mutLoan_iff.mp hw).1 hU)
    rw [LftVar.toFree?_bind_free]
    exact hfree.not_dead hdead
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hfree hw hU
    subst he₀ he₁ hm
    exact .shrLoan (ih rfl hfree (Ty.WellFormed.shrLoan_iff.mp hw).1 hU)
  case mutLoanRightForget =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ hforg _ _ _ _ _ _
    subst he₀
    exact .forget hforg.change_alpha_inside
  case mutBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ₀ τ_p τ_c he₀ _ _ _ hforg _ _ _ _ _ _ _
    subst he₀
    exact .forget hforg.to_inside.change_alpha_inside
  case shrBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ₀ τ he₀ _ _ _ hforg _ _ _ _ _ _
    subst he₀
    exact .forget hforg.to_inside.change_alpha_inside
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hs ih hm hfree hw hU
    subst he₀ he₁ hm
    exact lift hs ih hfree hw hU.2
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hs ih hm hfree hw hU
    subst he₀ he₁ hm
    exact lift hs ih hfree hw hU
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hm _ hw hU
    subst he₀ he₁ hm
    have hw' := (SubtypeM.adtOld (Α := Α) rfl rfl hd hlenα hα hlenτ hτ).wf_fwd hD hw
    simp only [HeadCover.Unpacked, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id'] at hU
    refine .adt ?_
    simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']
    intro T_d' hd' n γs hγ τ hτm
    obtain rfl := hd.unique hd'
    obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
    obtain rfl := hd.unique hdw
    obtain ⟨-, hargs', -⟩ := Ty.WellFormed.adt_iff.mp hw'
    have hok : SubstWfOk D T_d Δ τs τs' :=
      ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
        fun v hv => (hargs' v hv).toL,
        List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
          simp only [List.getElem_map]
          exact (hτ j (by simpa using hj)).toShape,
        fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτm
    exact .sub (TypeDecl.fieldTypesExists_subtype (Α := ∅) (hD.consistent hd) (hD.wfVarianceCond hd)
      (hD.wellFormedCtors hd) (hD.wfCall hd) hok hlenα hα hlenτ hτ hargs hargs' k hk)
      (TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenw hargs k hk)
      (hU T_d hd n γs hγ _ (List.getElem_mem _))
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' he₀ he₁ _ _ hlenυ hυ _ hm _ hw hU
    subst he₀ he₁ hm
    refine .cons fun υ hυm => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    exact .sub (hυ k hk) ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hυm)
      (hU _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf he₀ he₁ hd _ _ _ _ hτf hlenυ hυ _ _ hex hm _ hw
      hU
    subst he₀ he₁ hm hτf
    simp only [HeadCover.Unpacked, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id'] at hU
    have hU' := hU T_d hd n [] (by simp)
    rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hU'
    refine .cons fun υ hυm => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    exact .sub (hυ k hk) ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hυm)
      (hU' _ (List.getElem_mem _))
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf hlenυ hυ _ _ hex hm _ hw
      hU
    subst he₀ he₁ hm hτf
    refine .adt ?_
    simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']
    intro T_d' hd' n γs _ τ hτm
    obtain rfl := hd.unique hd'
    obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
    obtain rfl := hd.unique hdw
    cases n with
    | zero =>
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτm
        exact .sub (hυ k hk) (TypeDecl.fieldTypes_wellFormed_of_args hD hd hlenw hargs k hk)
          (hU _ (List.getElem_mem (by omega)))
    | succ n =>
        simp [TypeDecl.fieldTypesExists, TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ n + 1 by omega)] at hτm
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
    intros
    unfold Ty.replaceDead at hv₀
    obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
    exact .fnPtr
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀
    intros
    subst he₀
    exact .of_clean (by simp [Ty.lifetimes])
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀
    intros
    subst he₀
    exact .of_clean (by simp [Ty.lifetimes])
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ h₀ h₁ _ _ hm _ hw hU
    subst he₀ he₁ hm
    obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
    exact .ifThenElse (.sub h₀ hw₀ hU.1) (.sub h₁ hw₁ hU.2)
  case variants =>
    intros
    rename_i he₀ he₁ _ _ _ _ _ _ hincl hlens hsubs _ _ _ _ hm _ hw hU
    subst he₀ he₁ hm
    obtain ⟨-, hwυ⟩ := Ty.WellFormed.variants_inv hw
    refine .variants fun υs hV υ hυ => ?_
    obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hV
    obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hincl n (by rw [hn]; simp))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    have hk' : k < υs'.length := hlens n υs υs' ⟨hn, hn'⟩ ▸ hk
    exact .sub (hsubs n υs υs' ⟨hn, hn'⟩ k hk hk') (hwυ n υs hn k hk)
      (hU υs' (Variants.lookup_mem hn') _ (List.getElem_mem hk'))
  case consVariants =>
    intros
    rename_i he₀ he₁ _ _ hlk _ hm _ _ hU
    subst he₀ he₁ hm
    exact .cons fun υ hυ => hU _ (Variants.lookup_mem hlk) υ hυ
  case variantsCons =>
    intros
    rename_i he₀ he₁ _ _ _ _ hlk hnone hlenυ hsubs _ hm _ hw hU
    subst he₀ he₁ hm
    obtain ⟨-, hwυ⟩ := Ty.WellFormed.variants_inv hw
    refine .variants fun υs₀ hV υ hυ => ?_
    obtain ⟨n₀, hn₀⟩ := Variants.exists_lookup_of_mem hV
    obtain rfl : n₀ = _ := by
      by_contra hne
      rw [hnone n₀ hne] at hn₀
      cases hn₀
    rw [hlk] at hn₀
    cases hn₀
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    exact .sub (hsubs k hk) (hwυ _ _ hlk k hk) (hU _ (List.getElem_mem (by omega)))
  case variantsAdt =>
    intros
    rename_i T T_d αs' τs τs' V σ he₀ he₁ hd _ _ _ _ _ hex hσ hlen hsubs _ hm _ hw hU
    subst he₀ he₁ hm hσ
    simp only [HeadCover.Unpacked, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id'] at hU
    obtain ⟨-, hwυ⟩ := Ty.WellFormed.variants_inv hw
    refine .variants fun υs hV υ hυ => ?_
    obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hV
    have hU' := hU T_d hd n [] (by simp)
    rw [TypeDecl.fieldTypes_of_ctorExists_nil (hex n υs hn)] at hU'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    have hk' : k < (T_d.ctor n).fields.length := hlen n υs hn ▸ hk
    have hkf : k < (T_d.fieldTypes n αs' τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
    refine .sub (hsubs n υs hn k hk hk') (hwυ n υs hn k hk) ?_
    rw [← TypeDecl.getElem_fieldTypes hkf hk']
    exact hU' _ (List.getElem_mem _)
  case sharedShrLoanLeft =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
    intro _ _ m _ _ _ _ hsh _ _ _ hm
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ _ hsh _ _ _ _ hm
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedShrBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
    intro _ _ m _ _ _ _ _ _ _ hsh _ _ _ _ _ hm
    exact absurd (hsh.symm.trans hm) (by decide)
  case covariant | contravariant | invariant | fSubtype | fVar | fBox | fTuple | fLit
      | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow | fResLoan | fAdt | fCons
      | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse | fVariants => intros; trivial

/-- `headCover_block` for a covered head at the target. -/
theorem HeadCover.of_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {U : Finset Lifetime} {σ τ : Ty} (hD : D.WellFormed) (hfree : Γ.UpLive U)
    (h : SubtypeM D Δ Γ Α .regular σ τ) (hw : σ.WellFormed D Δ) (hH : HeadCover D Δ Γ U τ) :
    HeadCover D Δ Γ U σ := by
  rcases hH.unpack with hf | hu
  · exact HeadCover.of_forget_sub h hf
  · exact headCover_block hD U h rfl hfree hw hu

/-- **A covered type has a covered head.** -/
theorem Cover.headCover {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {U : Finset Lifetime}
    (hD : D.WellFormed) (hfree : Γ.UpLive U) : ∀ {τ : Ty}, Cover D Δ Γ U τ →
      HeadCover D Δ Γ U τ
  | _, .head h => h
  | _, .sub hs hw h => HeadCover.of_subtype hD hfree hs hw (Cover.headCover hD hfree h)

end BorrowCheck.BC

end
