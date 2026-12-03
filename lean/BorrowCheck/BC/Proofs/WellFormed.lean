/-
  BorrowCheck.BC.Proofs.WellFormed — Lemmas about well-formedness of BC values

  See `doc/BC/13-well-formed.typ` for the canonical definition; the predicate
  itself lives in `BorrowCheck.BC.WellFormed`.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-! ### Inversion lemmas

`Ty.WellFormed` is an inductive judgement with one constructor per equation
of `well_formed` (`doc/BC/13-well-formed.typ`), whose lifetime metavariables are
optional free lifetimes. These lemmas expose it as equations on the stored
lifetimes: a stored lifetime is free exactly when it is not bound
(`LftVar.ClosedIn []`), which is recorded by a last conjunct. A function pointer
is well formed when its bodies, opened with some lifetimes, are well formed
(`Ty.WellFormed.fnPtr_iff`). -/

/-- A stored lifetime which is not bound, as an optional free lifetime. -/
private theorem LftVar.closed_ofOpt_iff {α : Option LftVar} :
    LftVar.ClosedIn [] α ↔ ∃ α' : Option Lifetime, α = LftVar.ofOpt α' :=
  ⟨LftVar.LC_nil_exists, fun ⟨α', h⟩ => h ▸ LftVar.LC_ofOpt [] α'⟩

/-- The layout part of `well_formed` (proof-only), with the equations of
    `Ty.WellFormed`. Type annotations are compared up to compatibility,
    which ignores loans and `⊥`; this predicate is what compatibility and the
    layout-only lemmas preserve. `Ty.WellFormed.toLayout` embeds
    `well_formed` into it. -/
inductive Ty.WellFormedLayout (D : DeclCtx) (Δ : TyVarCtx) : Ty → Prop where
  | lit : ∀ {v : Ty} {τ_lit : Literal.Ty},
      v = .lit τ_lit →
      WellFormedLayout D Δ v
  | var : ∀ {v : Ty} {a : String},
      v = .var a →
      a ∈ Δ.names →
      WellFormedLayout D Δ v
  | tuple : ∀ {v : Ty} {τs : List Ty},
      v = .tuple τs →
      (∀ τ ∈ τs, WellFormedLayout D Δ τ) →
      WellFormedLayout D Δ v
  | adt : ∀ {v : Ty} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
      {T_d : TypeDecl},
      v = .adt T (αs.map LftVar.ofOpt) τs →
      D.HasTypeDecl T T_d →
      T_d.lifetimes.length = αs.length →
      T_d.typeVars.length = τs.length →
      (∀ τ ∈ τs, WellFormedLayout D Δ τ) →
      WellFormedLayout D Δ v
  | cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty} {T_d : TypeDecl},
      v = .cons T n τs υs →
      (∀ τ ∈ τs, WellFormedLayout D Δ τ) →
      D.HasTypeDecl T T_d →
      T_d.typeVars.length = τs.length →
      n < T_d.constructors.length →
      (T_d.ctor n).fields.length = υs.length →
      (∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length) (hk' : k < υs.length),
        Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k]) →
      (∀ υ ∈ υs, WellFormedLayout D Δ υ) →
      WellFormedLayout D Δ v
  | box : ∀ {v τ : Ty},
      v = .box τ →
      WellFormedLayout D Δ τ →
      WellFormedLayout D Δ v
  | mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty},
      v = .mutBorrow α τ_p τ_c →
      Compat D τ_p τ_c →
      WellFormedLayout D Δ τ_p →
      WellFormedLayout D Δ τ_c →
      WellFormedLayout D Δ v
  | shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrBorrow α τ →
      WellFormedLayout D Δ τ →
      WellFormedLayout D Δ v
  | mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .mutLoan α τ →
      WellFormedLayout D Δ τ →
      WellFormedLayout D Δ v
  | shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty},
      v = .shrLoan α τ →
      WellFormedLayout D Δ τ →
      WellFormedLayout D Δ v
  | resBorrow : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty},
      v = .resBorrow α τ_p β τ_f →
      Compat D τ_p τ_f →
      WellFormedLayout D Δ τ_p →
      WellFormedLayout D Δ τ_f →
      WellFormedLayout D Δ v
  | resLoan : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty},
      v = .resLoan α τ_p τ_c β τ_f →
      Compat D τ_p τ_c →
      Compat D τ_p τ_f →
      WellFormedLayout D Δ τ_p →
      WellFormedLayout D Δ τ_c →
      WellFormedLayout D Δ τ_f →
      WellFormedLayout D Δ v
  | bot : ∀ {v τ : Ty},
      v = .bot τ →
      WellFormedLayout D Δ τ →
      WellFormedLayout D Δ v
  | symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty},
      v = .symbolic s τ_lit →
      WellFormedLayout D Δ v
  | ifThenElse : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty},
      v = .ifThenElse s τ₀ τ₁ →
      Compat D τ₀ τ₁ →
      WellFormedLayout D Δ τ₀ →
      WellFormedLayout D Δ τ₁ →
      WellFormedLayout D Δ v
  | variants : ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
      {T_d : TypeDecl},
      v = .variants T τs V →
      (∀ τ ∈ τs, WellFormedLayout D Δ τ) →
      D.HasTypeDecl T T_d →
      T_d.typeVars.length = τs.length →
      T_d.constructors.length = V.length →
      (∃ n, Variants.lookup V n ≠ none) →
      (∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length) →
      (∀ n υs, Variants.lookup V n = some υs →
        ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
          Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k]) υs[k]) →
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, WellFormedLayout D Δ υ) →
      WellFormedLayout D Δ v
  | fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty}
      {τ : Ty} {βs : List Lifetime},
      v = .fnPtr n C τs τ →
      βs.length = n →
      LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) →
      (∀ τ_k ∈ τs, WellFormedLayout D Δ (τ_k.open (βs.map some))) →
      WellFormedLayout D Δ (τ.open (βs.map some)) →
      WellFormedLayout D Δ v


/-! ### The layout part of well-formedness: inversion lemmas and closedness

`Ty.WellFormedLayout` has the equations of `Ty.WellFormed`; the lemmas below are its
inversion lemmas and its closedness. -/

@[simp] theorem Ty.WellFormedLayout.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Ty} :
    (Ty.tuple τs).WellFormedLayout D Δ ↔ ∀ τ ∈ τs, τ.WellFormedLayout D Δ := by
  constructor
  · intro h
    cases h with
    | tuple hv hτs => cases hv; exact hτs
    | lit hv => cases hv
    | var hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormedLayout.tuple rfl

@[simp] theorem Ty.WellFormedLayout.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Ty} :
    (Ty.mutBorrow α τ_p τ_c).WellFormedLayout D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormedLayout D Δ ∧ τ_c.WellFormedLayout D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | mutBorrow hv hcomp hp hc =>
        injection hv with hα hτp hτc
        subst hα hτp hτc
        exact ⟨hcomp, hp, hc, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hcomp, hp, hc, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormedLayout.mutBorrow (α := α') (by simp) hcomp hp hc

@[simp] theorem Ty.WellFormedLayout.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.shrBorrow α τ).WellFormedLayout D Δ ↔ τ.WellFormedLayout D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | shrBorrow hv hτ =>
        injection hv with hα hτ'
        subst hα hτ'
        exact ⟨hτ, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormedLayout.shrBorrow (α := α') (by simp) hτ

@[simp] theorem Ty.WellFormedLayout.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.mutLoan α τ).WellFormedLayout D Δ ↔ τ.WellFormedLayout D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | mutLoan hv hτ =>
        injection hv with hα hτ'
        subst hα hτ'
        exact ⟨hτ, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormedLayout.mutLoan (α := α') (by simp) hτ

@[simp] theorem Ty.WellFormedLayout.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.shrLoan α τ).WellFormedLayout D Δ ↔ τ.WellFormedLayout D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | shrLoan hv hτ =>
        injection hv with hα hτ'
        subst hα hτ'
        exact ⟨hτ, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormedLayout.shrLoan (α := α') (by simp) hτ

@[simp] theorem Ty.WellFormedLayout.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.box τ).WellFormedLayout D Δ ↔ τ.WellFormedLayout D Δ := by
  constructor
  · intro h
    cases h with
    | box hv hτ => cases hv; exact hτ
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormedLayout.box rfl

@[simp] theorem Ty.WellFormedLayout.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    (Ty.resLoan α τ_p τ_c β τ_f).WellFormedLayout D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedLayout D Δ ∧ τ_c.WellFormedLayout D Δ ∧ τ_f.WellFormedLayout D Δ ∧
          LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  constructor
  · intro h
    cases h with
    | resLoan hv hpc hpf hp hc hf =>
        injection hv with hα hτp hτc hβ hτf
        subst hα hτp hτc hβ hτf
        exact ⟨hpc, hpf, hp, hc, hf, by simp, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hpc, hpf, hp, hc, hf, hα, hβ⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    obtain ⟨β', rfl⟩ := LftVar.closed_ofOpt_iff.mp hβ
    exact Ty.WellFormedLayout.resLoan (α := α') (β := β') (by simp) hpc hpf hp hc hf

@[simp] theorem Ty.WellFormedLayout.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Ty} :
    (Ty.resBorrow α τ_p β τ_f).WellFormedLayout D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormedLayout D Δ ∧ τ_f.WellFormedLayout D Δ ∧
        LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  constructor
  · intro h
    cases h with
    | resBorrow hv hpf hp hf =>
        injection hv with hα hτp hβ hτf
        subst hα hτp hβ hτf
        exact ⟨hpf, hp, hf, by simp, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hpf, hp, hf, hα, hβ⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    obtain ⟨β', rfl⟩ := LftVar.closed_ofOpt_iff.mp hβ
    exact Ty.WellFormedLayout.resBorrow (α := α') (β := β') (by simp) hpf hp hf

@[simp] theorem Ty.WellFormedLayout.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.bot τ).WellFormedLayout D Δ ↔ τ.WellFormedLayout D Δ := by
  constructor
  · intro h
    cases h with
    | bot hv hτ => cases hv; exact hτ
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormedLayout.bot rfl

/-- A function pointer is well formed when its constraints and bodies, opened
    with some lifetimes, are closed and well formed. -/
@[simp] theorem Ty.WellFormedLayout.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    (Ty.fnPtr n C τs τ).WellFormedLayout D Δ ↔
      ∃ βs : List Lifetime, βs.length = n ∧
        LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) ∧
        (∀ τ' ∈ τs, (τ'.open (βs.map some)).WellFormedLayout D Δ) ∧
        (τ.open (βs.map some)).WellFormedLayout D Δ := by
  constructor
  · intro h
    cases h with
    | fnPtr hv hlen hC hτs hτ =>
        injection hv with hn hC' hτs' hτ'
        subst hn hC' hτs' hτ'
        exact ⟨_, hlen, hC, hτs, hτ⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | variants hv => cases hv
  · rintro ⟨βs, hlen, hC, hτs, hτ⟩
    exact Ty.WellFormedLayout.fnPtr rfl hlen hC hτs hτ

@[simp] theorem Ty.WellFormedLayout.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Ty.lit l).WellFormedLayout D Δ ↔ True :=
  ⟨fun _ => trivial, fun _ => Ty.WellFormedLayout.lit rfl⟩

@[simp] theorem Ty.WellFormedLayout.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Ty.var a).WellFormedLayout D Δ ↔ a ∈ Δ.names := by
  constructor
  · intro h
    cases h with
    | var hv ha => cases hv; exact ha
    | lit hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormedLayout.var rfl

@[simp] theorem Ty.WellFormedLayout.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {l : Literal.Ty} :
    (Ty.symbolic s l).WellFormedLayout D Δ ↔ True :=
  ⟨fun _ => trivial, fun _ => Ty.WellFormedLayout.symbolic rfl⟩

@[simp] theorem Ty.WellFormedLayout.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {τ₀ τ₁ : Ty} :
    (Ty.ifThenElse s τ₀ τ₁).WellFormedLayout D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedLayout D Δ ∧ τ₁.WellFormedLayout D Δ := by
  constructor
  · intro h
    cases h with
    | ifThenElse hv hc h₀ h₁ =>
        injection hv with hs h₀' h₁'
        subst hs h₀' h₁'
        exact ⟨hc, h₀, h₁⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hc, h₀, h₁⟩
    exact Ty.WellFormedLayout.ifThenElse rfl hc h₀ h₁

theorem Ty.WellFormedLayout.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Ty} :
    (Ty.adt T αs τs).WellFormedLayout D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      (∀ τ ∈ τs, τ.WellFormedLayout D Δ) ∧ ∀ α ∈ αs, LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | adt hv hD hα hτ hτs =>
        injection hv with hT hαs hτs'
        subst hT hαs hτs'
        refine ⟨⟨_, hD, by simp [hα], hτ⟩, hτs, ?_⟩
        intro α hαm
        obtain ⟨α', -, rfl⟩ := List.mem_map.mp hαm
        simp
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨⟨T_d, hD, hα, hτ⟩, hτs, hαc⟩
    have hfree : αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id αs]
      exact List.map_congr_left fun α hαm =>
        (LftVar.ofOpt_toFree?_of_closed (hαc α hαm)).symm
    rw [hfree]
    exact Ty.WellFormedLayout.adt rfl hD (by simp [hα]) hτ hτs

theorem Ty.WellFormedLayout.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Ty} :
    (Ty.cons T n τs υs).WellFormedLayout D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedLayout D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedLayout D Δ) := by
  constructor
  · intro h
    cases h with
    | cons hv hτs hD hτ hn hυ hcomp hυs =>
        injection hv with hT hn' hτs' hυs'
        subst hT hn' hτs' hυs'
        exact ⟨hτs, ⟨_, hD, hτ, hn,
          by simpa [TypeDecl.fieldTypes, Constructor.types] using hυ, hcomp⟩, hυs⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτs, ⟨T_d, hD, hτ, hn, hυ, hcomp⟩, hυs⟩
    exact Ty.WellFormedLayout.cons rfl hτs hD hτ hn
      (by simpa [TypeDecl.fieldTypes, Constructor.types] using hυ)
      hcomp hυs


theorem Ty.WellFormedLayout.variants_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} :
    (Ty.variants T τs V).WellFormedLayout D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedLayout D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.typeVars.length = τs.length ∧
        T_d.constructors.length = V.length ∧
        (∃ n, Variants.lookup V n ≠ none) ∧
        (∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length) ∧
        ∀ n υs, Variants.lookup V n = some υs →
          ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
            Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k]) υs[k])
                ∧
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.WellFormedLayout D Δ) := by
  constructor
  · intro h
    cases h with
    | variants hv hτs hD hτ hV hne hlen hcomp hυs =>
        injection hv with hT hτs' hV'
        subst hT hτs' hV'
        exact ⟨hτs, ⟨_, hD, hτ, hV, hne, hlen, hcomp⟩, hυs⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
  · rintro ⟨hτs, ⟨T_d, hD, hτ, hV, hne, hlen, hcomp⟩, hυs⟩
    exact Ty.WellFormedLayout.variants rfl hτs hD hτ hV hne hlen hcomp hυs

/-! ### Well-formed layouts are closed -/

/-- A well-formed layout has no dangling bound lifetime. -/
theorem Ty.WellFormedLayout.closed {D : DeclCtx} {Δ : TyVarCtx} :
    (τ : Ty) → τ.WellFormedLayout D Δ → τ.Closed
  | .lit _, _ => by simp [Ty.Closed, Ty.ClosedIn]
  | .var _, _ => by simp [Ty.Closed, Ty.ClosedIn]
  | .symbolic _ _, _ => by simp [Ty.Closed, Ty.ClosedIn]
  | .tuple τs, h => by
      rw [Ty.WellFormedLayout.tuple_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff]
      exact fun τ hτ => Ty.WellFormedLayout.closed τ (h τ hτ)
  | .mutBorrow α τ_p τ_c, h => by
      rw [Ty.WellFormedLayout.mutBorrow_iff] at h
      exact ⟨h.2.2.2, Ty.WellFormedLayout.closed τ_p h.2.1, Ty.WellFormedLayout.closed τ_c h.2.2.1⟩
  | .shrBorrow α τ, h => by
      rw [Ty.WellFormedLayout.shrBorrow_iff] at h
      exact ⟨h.2, Ty.WellFormedLayout.closed τ h.1⟩
  | .mutLoan α τ, h => by
      rw [Ty.WellFormedLayout.mutLoan_iff] at h
      exact ⟨h.2, Ty.WellFormedLayout.closed τ h.1⟩
  | .shrLoan α τ, h => by
      rw [Ty.WellFormedLayout.shrLoan_iff] at h
      exact ⟨h.2, Ty.WellFormedLayout.closed τ h.1⟩
  | .resBorrow α τ_p β τ_f, h => by
      rw [Ty.WellFormedLayout.resBorrow_iff] at h
      exact ⟨h.2.2.2.1, Ty.WellFormedLayout.closed τ_p h.2.1, h.2.2.2.2,
        Ty.WellFormedLayout.closed τ_f h.2.2.1⟩
  | .resLoan α τ_p τ_c β τ_f, h => by
      rw [Ty.WellFormedLayout.resLoan_iff] at h
      exact ⟨h.2.2.2.2.2.1, Ty.WellFormedLayout.closed τ_p h.2.2.1,
        Ty.WellFormedLayout.closed τ_c h.2.2.2.1, h.2.2.2.2.2.2,
        Ty.WellFormedLayout.closed τ_f h.2.2.2.2.1⟩
  | .box τ, h => by
      rw [Ty.WellFormedLayout.box_iff] at h
      exact Ty.WellFormedLayout.closed τ h
  | .bot τ, h => by
      rw [Ty.WellFormedLayout.bot_iff] at h
      exact Ty.WellFormedLayout.closed τ h
  | .ifThenElse _ τ₀ τ₁, h => by
      rw [Ty.WellFormedLayout.ifThenElse_iff] at h
      exact ⟨Ty.WellFormedLayout.closed τ₀ h.2.1, Ty.WellFormedLayout.closed τ₁ h.2.2⟩
  | .adt T αs τs, h => by
      rw [Ty.WellFormedLayout.adt_iff] at h
      refine ⟨h.2.2, ?_⟩
      rw [Tys.LC_iff]
      exact fun τ hτ => Ty.WellFormedLayout.closed τ (h.2.1 τ hτ)
  | .cons T m τs υs, h => by
      rw [Ty.WellFormedLayout.cons_iff] at h
      refine ⟨?_, ?_⟩
      · rw [Tys.LC_iff]
        exact fun τ hτ => Ty.WellFormedLayout.closed τ (h.1 τ hτ)
      · rw [Tys.LC_iff]
        exact fun υ hυ => Ty.WellFormedLayout.closed υ (h.2.2 υ hυ)
  | .fnPtr n C τs τ, h => by
      rw [Ty.WellFormedLayout.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      have hlen' : (βs.map some).length = n := by simp [hlen]
      simp only [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.open, List.forall_mem_map] at hC
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · have hc' := hC c hc
        exact ⟨LftVar.closedIn_of_openLft (A := []) hlen' hc'.1,
          LftVar.closedIn_of_openLft (A := []) hlen' hc'.2⟩
      · rw [Tys.LC_iff]
        intro τ' hτ'
        exact Ty.closedIn_of_openLft hlen' τ' []
          (Ty.WellFormedLayout.closed (τ'.open (βs.map some)) (hτs τ' hτ'))
      · exact Ty.closedIn_of_openLft hlen' τ []
          (Ty.WellFormedLayout.closed (τ.open (βs.map some)) hτ)
  | .variants T τs V, h => by
      rw [Ty.WellFormedLayout.variants_iff] at h
      refine ⟨?_, ?_⟩
      · rw [Tys.LC_iff]
        exact fun τ hτ => Ty.WellFormedLayout.closed τ (h.1 τ hτ)
      · rw [Variants.LC_iff]
        exact fun υs hυs υ hυ => Ty.WellFormedLayout.closed υ (h.2.2 υs hυs υ hυ)
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

@[simp] theorem Ty.WellFormed.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Ty} :
    (Ty.tuple τs).WellFormed D Δ ↔ ∀ τ ∈ τs, τ.WellFormed D Δ := by
  constructor
  · intro h
    cases h with
    | tuple hv hτs => cases hv; exact hτs
    | lit hv => cases hv
    | var hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormed.tupleOld rfl

@[simp] theorem Ty.WellFormed.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Ty} :
    (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | mutBorrow hv hcomp hp hc =>
        injection hv with hα hτp hτc
        subst hα hτp hτc
        exact ⟨hcomp, hp, hc, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hcomp, hp, hc, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormed.mutBorrow (α := α') (by simp) hcomp hp hc

@[simp] theorem Ty.WellFormed.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.shrBorrow α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | shrBorrow hv hτ =>
        injection hv with hα hτ'
        subst hα hτ'
        exact ⟨hτ, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormed.shrBorrow (α := α') (by simp) hτ

@[simp] theorem Ty.WellFormed.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.mutLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | mutLoan hv hτ =>
        injection hv with hα hτ'
        subst hα hτ'
        exact ⟨hτ, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormed.mutLoan (α := α') (by simp) hτ

@[simp] theorem Ty.WellFormed.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.shrLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | shrLoan hv hτ =>
        injection hv with hα hτ'
        subst hα hτ'
        exact ⟨hτ, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Ty.WellFormed.shrLoan (α := α') (by simp) hτ

@[simp] theorem Ty.WellFormed.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.box τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  constructor
  · intro h
    cases h with
    | box hv hτ => cases hv; exact hτ
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormed.box rfl

@[simp] theorem Ty.WellFormed.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    (Ty.resLoan α τ_p τ_c β τ_f).WellFormed D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧ τ_f.WellFormed D Δ ∧
          LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  constructor
  · intro h
    cases h with
    | resLoan hv hpc hpf hp hc hf =>
        injection hv with hα hτp hτc hβ hτf
        subst hα hτp hτc hβ hτf
        exact ⟨hpc, hpf, hp, hc, hf, by simp, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hpc, hpf, hp, hc, hf, hα, hβ⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    obtain ⟨β', rfl⟩ := LftVar.closed_ofOpt_iff.mp hβ
    exact Ty.WellFormed.resLoan (α := α') (β := β') (by simp) hpc hpf hp hc hf

@[simp] theorem Ty.WellFormed.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Ty} :
    (Ty.resBorrow α τ_p β τ_f).WellFormed D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormed D Δ ∧ τ_f.WellFormed D Δ ∧
        LftVar.ClosedIn [] α ∧ LftVar.ClosedIn [] β := by
  constructor
  · intro h
    cases h with
    | resBorrow hv hpf hp hf =>
        injection hv with hα hτp hβ hτf
        subst hα hτp hβ hτf
        exact ⟨hpf, hp, hf, by simp, by simp⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hpf, hp, hf, hα, hβ⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    obtain ⟨β', rfl⟩ := LftVar.closed_ofOpt_iff.mp hβ
    exact Ty.WellFormed.resBorrow (α := α') (β := β') (by simp) hpf hp hf

@[simp] theorem Ty.WellFormed.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.bot τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
  constructor
  · intro h
    cases h with
    | bot hv hτ => cases hv; exact hτ
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormed.bot rfl

/-- A function pointer is well formed when its constraints and bodies, opened
    with some lifetimes, are closed and well formed. -/
@[simp] theorem Ty.WellFormed.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    (Ty.fnPtr n C τs τ).WellFormed D Δ ↔
      ∃ βs : List Lifetime, βs.length = n ∧
        LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) ∧
        (∀ τ' ∈ τs, (τ'.open (βs.map some)).WellFormed D Δ) ∧
        (τ.open (βs.map some)).WellFormed D Δ := by
  constructor
  · intro h
    cases h with
    | fnPtr hv hlen hC hτs hτ =>
        injection hv with hn hC' hτs' hτ'
        subst hn hC' hτs' hτ'
        exact ⟨_, hlen, hC, hτs, hτ⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | variants hv => cases hv
  · rintro ⟨βs, hlen, hC, hτs, hτ⟩
    exact Ty.WellFormed.fnPtrOld rfl hlen hC hτs hτ

@[simp] theorem Ty.WellFormed.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Ty.lit l).WellFormed D Δ ↔ True :=
  ⟨fun _ => trivial, fun _ => Ty.WellFormed.lit rfl⟩

@[simp] theorem Ty.WellFormed.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Ty.var a).WellFormed D Δ ↔ a ∈ Δ.names := by
  constructor
  · intro h
    cases h with
    | var hv ha => cases hv; exact ha
    | lit hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · exact Ty.WellFormed.var rfl

@[simp] theorem Ty.WellFormed.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {l : Literal.Ty} :
    (Ty.symbolic s l).WellFormed D Δ ↔ True :=
  ⟨fun _ => trivial, fun _ => Ty.WellFormed.symbolic rfl⟩

@[simp] theorem Ty.WellFormed.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {τ₀ τ₁ : Ty} :
    (Ty.ifThenElse s τ₀ τ₁).WellFormed D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormed D Δ ∧ τ₁.WellFormed D Δ := by
  constructor
  · intro h
    cases h with
    | ifThenElse hv hc h₀ h₁ =>
        injection hv with hs h₀' h₁'
        subst hs h₀' h₁'
        exact ⟨hc, h₀, h₁⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hc, h₀, h₁⟩
    exact Ty.WellFormed.ifThenElse rfl hc h₀ h₁

theorem Ty.WellFormed.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Ty} :
    (Ty.adt T αs τs).WellFormed D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      (∀ τ ∈ τs, τ.WellFormed D Δ) ∧ ∀ α ∈ αs, LftVar.ClosedIn [] α := by
  constructor
  · intro h
    cases h with
    | adt hv hD hα hτ hτs =>
        injection hv with hT hαs hτs'
        subst hT hαs hτs'
        refine ⟨⟨_, hD, by simp [hα], hτ⟩, hτs, ?_⟩
        intro α hαm
        obtain ⟨α', -, rfl⟩ := List.mem_map.mp hαm
        simp
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | cons hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨⟨T_d, hD, hα, hτ⟩, hτs, hαc⟩
    have hfree : αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id αs]
      exact List.map_congr_left fun α hαm =>
        (LftVar.ofOpt_toFree?_of_closed (hαc α hαm)).symm
    rw [hfree]
    exact Ty.WellFormed.adtOld rfl hD (by simp [hα]) hτ hτs

/-- Inversion of the well-formedness of a set of variants: its arguments and fields are
    well formed. -/
theorem Ty.WellFormed.variants_inv {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} (h : (Ty.variants T τs V).WellFormed D Δ) :
    (∀ τ ∈ τs, τ.WellFormed D Δ) ∧
      ∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
  cases h with
  | variants hv hτs _ _ _ _ _ _ _ hυs =>
      injection hv with hT hτ hV
      subst hT hτ hV
      refine ⟨fun τ hτ => ?_, hυs⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact hτs j hj
  | lit hv => cases hv
  | var hv => cases hv
  | tuple hv => cases hv
  | adt hv => cases hv
  | cons hv => cases hv
  | box hv => cases hv
  | mutBorrow hv => cases hv
  | shrBorrow hv => cases hv
  | mutLoan hv => cases hv
  | shrLoan hv => cases hv
  | resBorrow hv => cases hv
  | resLoan hv => cases hv
  | bot hv => cases hv
  | symbolic hv => cases hv
  | ifThenElse hv => cases hv
  | fnPtr hv => cases hv

theorem Ty.WellFormed.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Ty} :
    (Ty.cons T n τs υs).WellFormed D Δ ↔
      (∀ τ ∈ τs, τ.WellFormed D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormed D Δ) := by
  constructor
  · intro h
    cases h with
    | cons hv hτs hD hτ hn hυ hcomp hυs =>
        injection hv with hT hn' hτs' hυs'
        subst hT hn' hτs' hυs'
        exact ⟨hτs, ⟨_, hD, hτ, hn,
          by simpa [TypeDecl.fieldTypes, Constructor.types] using hυ, hcomp⟩, hυs⟩
    | lit hv => cases hv
    | var hv => cases hv
    | tuple hv => cases hv
    | adt hv => cases hv
    | box hv => cases hv
    | mutBorrow hv => cases hv
    | shrBorrow hv => cases hv
    | mutLoan hv => cases hv
    | shrLoan hv => cases hv
    | resBorrow hv => cases hv
    | resLoan hv => cases hv
    | bot hv => cases hv
    | symbolic hv => cases hv
    | ifThenElse hv => cases hv
    | fnPtr hv => cases hv
    | variants hv => cases hv
  · rintro ⟨hτs, ⟨T_d, hD, hτ, hn, hυ, hcomp⟩, hυs⟩
    exact Ty.WellFormed.consOld rfl hτs hD hτ hn
      (by simpa [TypeDecl.fieldTypes, Constructor.types] using hυ)
      hcomp hυs

/-! ### Well-formed types are well-formed layouts, hence closed -/

/-- `well_formed` implies its layout part. -/
theorem Ty.WellFormed.toLayout {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormed D Δ) : τ.WellFormedLayout D Δ := by
  induction h with
  | lit hv => exact .lit hv
  | var hv ha => exact .var hv ha
  | tuple hv _ ih => exact .tuple hv ih
  | adt hv hD hα hτ _ ih => exact .adt hv hD hα hτ ih
  | cons hv _ hD hτ hn hυ hcomp _ ihτs ihυs => exact .cons hv ihτs hD hτ hn hυ hcomp ihυs
  | box hv _ ih => exact .box hv ih
  | mutBorrow hv hc _ _ ihp ihc => exact .mutBorrow hv hc ihp ihc
  | shrBorrow hv _ ih => exact .shrBorrow hv ih
  | mutLoan hv _ ih => exact .mutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | resBorrow hv hc _ _ ihp ihf => exact .resBorrow hv hc ihp ihf
  | resLoan hv hpc hpf _ _ _ ihp ihc ihf => exact .resLoan hv hpc hpf ihp ihc ihf
  | bot hv _ ih => exact .bot hv ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv hc _ _ ih₀ ih₁ => exact .ifThenElse hv hc ih₀ ih₁
  | fnPtr hv hlen hC _ _ ihs ih => exact .fnPtr hv hlen hC ihs ih
  | variants hv _ hD hτ hV hne hσ hlen hcomp _ ihτs ihυs =>
      subst hσ
      refine .variants hv (fun τ hτ' => ?_) hD hτ hV hne hlen hcomp (fun υs hυs υ hυ => ?_)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ'
        exact ihτs j hj
      · obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact ihυs n υs hn k hk

/-- A well-formed type has no dangling bound lifetime. -/
theorem Ty.WellFormed.closed {D : DeclCtx} {Δ : TyVarCtx} :
    (τ : Ty) → τ.WellFormed D Δ → τ.Closed :=
  fun τ h => Ty.WellFormedLayout.closed τ h.toLayout

/-! ### The lifetime-insensitive part of well-formedness

`Ty.WellFormedL` is `Ty.WellFormed` without the closedness of the
lifetimes of borrows, loans and ADTs. Compatibility and subtyping do not
preserve closedness (they relate arbitrary lifetimes at several positions, e.g.
`SharedSubtype-SharedLoan` or the annotation of `Subtype-Bot`), while they
preserve this part, which is what their well-formedness lemmas track. A type is
well formed exactly when it is closed and satisfies `Ty.WellFormedL`
(`Ty.WellFormed.iff_closed_L`). Proof-only. -/

/-- The lifetime-insensitive part of `Ty.WellFormed`. Proof-only. -/
def Ty.WellFormedL (D : DeclCtx) (Δ : TyVarCtx) : Ty → Prop
  | .lit _ => True
  | .var a => a ∈ Δ.names
  | .tuple τs => ∀ τ ∈ τs, τ.WellFormedL D Δ
  | .adt T αs τs =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      ∀ τ ∈ τs, τ.WellFormedL D Δ
  | .cons T n τs υs =>
      (∀ τ ∈ τs, τ.WellFormedL D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedL D Δ)
  | .box τ => τ.WellFormedL D Δ
  | .mutBorrow _ τ_p τ_c =>
      Compat D τ_p τ_c ∧ τ_p.WellFormedL D Δ ∧ τ_c.WellFormedL D Δ
  | .shrBorrow _ τ => τ.WellFormedL D Δ
  | .mutLoan _ τ => τ.WellFormedL D Δ
  | .shrLoan _ τ => τ.WellFormedL D Δ
  | .resBorrow _ τ_p _ τ_f =>
      Compat D τ_p τ_f ∧ τ_p.WellFormedL D Δ ∧ τ_f.WellFormedL D Δ
  | .resLoan _ τ_p τ_c _ τ_f =>
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedL D Δ ∧ τ_c.WellFormedL D Δ ∧ τ_f.WellFormedL D Δ
  | .bot τ => τ.WellFormedL D Δ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedL D Δ ∧ τ₁.WellFormedL D Δ
  | .fnPtr n C τs τ =>
      ∃ βs : List Lifetime, βs.length = n ∧
        LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) ∧
        (∀ τ' ∈ τs, (τ'.open (βs.map some)).WellFormedL D Δ) ∧
        (τ.open (βs.map some)).WellFormedL D Δ
  | .variants T τs V =>
      (∀ τ ∈ τs, τ.WellFormedL D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.typeVars.length = τs.length ∧
        T_d.constructors.length = V.length ∧
        (∃ n, Variants.lookup V n ≠ none) ∧
        (∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length) ∧
        ∀ n υs, Variants.lookup V n = some υs →
          ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
            Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k]) υs[k])
                ∧
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.WellFormedL D Δ)
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

@[simp] theorem Ty.WellFormedL.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Ty} :
    (Ty.tuple τs).WellFormedL D Δ ↔ ∀ τ ∈ τs, τ.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Ty} :
    (Ty.mutBorrow α τ_p τ_c).WellFormedL D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormedL D Δ ∧ τ_c.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.shrBorrow α τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.mutLoan α τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Ty} :
    (Ty.shrLoan α τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.box τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
    (Ty.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedL D Δ ∧ τ_c.WellFormedL D Δ ∧ τ_f.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Ty} :
    (Ty.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormedL D Δ ∧ τ_f.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    (Ty.bot τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    (Ty.fnPtr n C τs τ).WellFormedL D Δ ↔
      ∃ βs : List Lifetime, βs.length = n ∧
        LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) ∧
        (∀ τ' ∈ τs, (τ'.open (βs.map some)).WellFormedL D Δ) ∧
        (τ.open (βs.map some)).WellFormedL D Δ := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Ty.lit l).WellFormedL D Δ ↔ True := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Ty.var a).WellFormedL D Δ ↔ a ∈ Δ.names := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {l : Literal.Ty} :
    (Ty.symbolic s l).WellFormedL D Δ ↔ True := by
  rw [Ty.WellFormedL]

@[simp] theorem Ty.WellFormedL.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {τ₀ τ₁ : Ty} :
    (Ty.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedL D Δ ∧ τ₁.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

theorem Ty.WellFormedL.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Ty} :
    (Ty.adt T αs τs).WellFormedL D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      ∀ τ ∈ τs, τ.WellFormedL D Δ := by
  rw [Ty.WellFormedL]

theorem Ty.WellFormedL.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Ty} :
    (Ty.cons T n τs υs).WellFormedL D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedL D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedL D Δ) := by
  conv_lhs => rw [Ty.WellFormedL]

theorem Ty.WellFormedL.variants_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} :
    (Ty.variants T τs V).WellFormedL D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedL D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.typeVars.length = τs.length ∧
        T_d.constructors.length = V.length ∧
        (∃ n, Variants.lookup V n ≠ none) ∧
        (∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length) ∧
        ∀ n υs, Variants.lookup V n = some υs →
          ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
            Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k]) υs[k])
                ∧
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.WellFormedL D Δ) := by
  conv_lhs => rw [Ty.WellFormedL]

/-- `Ty.WellFormed.ofCons` for the lifetime-insensitive part. -/
theorem Ty.WellFormedL.ofCons {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs υs : List Ty}
    (h : (Ty.cons T n τs υs).WellFormedL D Δ)
    (hD : D.HasTypeDecl T T_d) (hα : T_d.lifetimes.length = αs.length) :
    (Ty.adt T αs τs).WellFormedL D Δ := by
  obtain ⟨hargs, ⟨T_d', hD', hτ, -⟩, -⟩ := Ty.WellFormedL.cons_iff.mp h
  have heq := hD.unique hD'
  subst T_d'
  exact Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hD, hα, hτ⟩, hargs⟩

/-- `Ty.WellFormedL.ofCons` for a set of variants. -/
theorem Ty.WellFormedL.ofVariants {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Ty}
    {V : List (Option (List Ty))}
    (h : (Ty.variants T τs V).WellFormedL D Δ)
    (hD : D.HasTypeDecl T T_d) (hα : T_d.lifetimes.length = αs.length) :
    (Ty.adt T αs τs).WellFormedL D Δ := by
  obtain ⟨hargs, ⟨T_d', hD', hτ, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp h
  have heq := hD.unique hD'
  subst T_d'
  exact Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hD, hα, hτ⟩, hargs⟩

/-- A well-formed layout satisfies the lifetime-insensitive part of
    well-formedness. -/
theorem Ty.WellFormedLayout.toL {D : DeclCtx} {Δ : TyVarCtx} :
    {τ : Ty} → τ.WellFormedLayout D Δ → τ.WellFormedL D Δ := by
  intro τ
  induction τ using Ty.induct_open with
  | lit => intro _; simp
  | var => intro h; simpa using h
  | symbolic => intro _; simp
  | tuple τs ih =>
      intro h
      rw [Ty.WellFormedLayout.tuple_iff] at h
      rw [Ty.WellFormedL.tuple_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      rw [Ty.WellFormedLayout.mutBorrow_iff] at h
      exact Ty.WellFormedL.mutBorrow_iff.mpr ⟨h.1, ihp h.2.1, ihc h.2.2.1⟩
  | shrBorrow α τ ih =>
      intro h
      exact Ty.WellFormedL.shrBorrow_iff.mpr (ih (Ty.WellFormedLayout.shrBorrow_iff.mp h).1)
  | mutLoan α τ ih =>
      intro h
      exact Ty.WellFormedL.mutLoan_iff.mpr (ih (Ty.WellFormedLayout.mutLoan_iff.mp h).1)
  | shrLoan α τ ih =>
      intro h
      exact Ty.WellFormedL.shrLoan_iff.mpr (ih (Ty.WellFormedLayout.shrLoan_iff.mp h).1)
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      rw [Ty.WellFormedLayout.resBorrow_iff] at h
      exact Ty.WellFormedL.resBorrow_iff.mpr ⟨h.1, ihp h.2.1, ihf h.2.2.1⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      rw [Ty.WellFormedLayout.resLoan_iff] at h
      exact Ty.WellFormedL.resLoan_iff.mpr
        ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2.1⟩
  | box τ ih =>
      intro h
      exact Ty.WellFormedL.box_iff.mpr (ih (Ty.WellFormedLayout.box_iff.mp h))
  | bot τ ih =>
      intro h
      exact Ty.WellFormedL.bot_iff.mpr (ih (Ty.WellFormedLayout.bot_iff.mp h))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Ty.WellFormedLayout.ifThenElse_iff] at h
      exact Ty.WellFormedL.ifThenElse_iff.mpr ⟨h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  | adt T αs τs ih =>
      intro h
      rw [Ty.WellFormedLayout.adt_iff] at h
      exact Ty.WellFormedL.adt_iff.mpr ⟨h.1, fun τ hτ => ih τ hτ (h.2.1 τ hτ)⟩
  | cons T m τs υs ihτ ihυ =>
      intro h
      rw [Ty.WellFormedLayout.cons_iff] at h
      exact Ty.WellFormedL.cons_iff.mpr
        ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ), h.2.1, fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      rw [Ty.WellFormedLayout.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      exact Ty.WellFormedL.fnPtr_iff.mpr ⟨βs, hlen, hC,
        fun τ' hτ' => (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ'),
        (ihopen 0 (βs.map some)).2 hτ⟩
  | variants T τs V ihτ ihV =>
      intro h
      rw [Ty.WellFormedLayout.variants_iff] at h
      exact Ty.WellFormedL.variants_iff.mpr ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ), h.2.1,
        fun υs hυs υ hυ => ihV υs hυs υ hυ (h.2.2 υs hυs υ hυ)⟩

/-- A well-formed type satisfies the lifetime-insensitive part of
    well-formedness. -/
theorem Ty.WellFormed.toL {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormed D Δ) : τ.WellFormedL D Δ :=
  h.toLayout.toL

/-- A closed type satisfying the lifetime-insensitive part of well-formedness
    is a well-formed layout. -/
theorem Ty.WellFormedL.toLayout {D : DeclCtx} {Δ : TyVarCtx} :
    {τ : Ty} → τ.WellFormedL D Δ → τ.Closed → τ.WellFormedLayout D Δ := by
  intro τ
  induction τ using Ty.induct_open with
  | lit => intro _ _; simp
  | var => intro h _; simpa using h
  | symbolic => intro _ _; simp
  | tuple τs ih =>
      intro h hc
      rw [Ty.WellFormedL.tuple_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      rw [Ty.WellFormedLayout.tuple_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ) (hc τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h hc
      rw [Ty.WellFormedL.mutBorrow_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact Ty.WellFormedLayout.mutBorrow_iff.mpr ⟨h.1, ihp h.2.1 hc.2.1, ihc h.2.2 hc.2.2, hc.1⟩
  | shrBorrow α τ ih =>
      intro h hc
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact Ty.WellFormedLayout.shrBorrow_iff.mpr
        ⟨ih (Ty.WellFormedL.shrBorrow_iff.mp h) hc.2, hc.1⟩
  | mutLoan α τ ih =>
      intro h hc
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact Ty.WellFormedLayout.mutLoan_iff.mpr
        ⟨ih (Ty.WellFormedL.mutLoan_iff.mp h) hc.2, hc.1⟩
  | shrLoan α τ ih =>
      intro h hc
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact Ty.WellFormedLayout.shrLoan_iff.mpr
        ⟨ih (Ty.WellFormedL.shrLoan_iff.mp h) hc.2, hc.1⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h hc
      rw [Ty.WellFormedL.resBorrow_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact Ty.WellFormedLayout.resBorrow_iff.mpr
        ⟨h.1, ihp h.2.1 hc.2.1, ihf h.2.2 hc.2.2.2, hc.1, hc.2.2.1⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h hc
      rw [Ty.WellFormedL.resLoan_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact Ty.WellFormedLayout.resLoan_iff.mpr ⟨h.1, h.2.1, ihp h.2.2.1 hc.2.1,
        ihc h.2.2.2.1 hc.2.2.1, ihf h.2.2.2.2 hc.2.2.2.2, hc.1, hc.2.2.2.1⟩
  | box τ ih =>
      intro h hc
      exact Ty.WellFormedLayout.box_iff.mpr (ih (Ty.WellFormedL.box_iff.mp h) hc)
  | bot τ ih =>
      intro h hc
      exact Ty.WellFormedLayout.bot_iff.mpr (ih (Ty.WellFormedL.bot_iff.mp h) hc)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h hc
      rw [Ty.WellFormedL.ifThenElse_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      exact Ty.WellFormedLayout.ifThenElse_iff.mpr ⟨h.1, ih₀ h.2.1 hc.1, ih₁ h.2.2 hc.2⟩
  | adt T αs τs ih =>
      intro h hc
      rw [Ty.WellFormedL.adt_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      exact Ty.WellFormedLayout.adt_iff.mpr
        ⟨h.1, fun τ hτ => ih τ hτ (h.2 τ hτ) (hc.2 τ hτ), hc.1⟩
  | cons T m τs υs ihτ ihυ =>
      intro h hc
      rw [Ty.WellFormedL.cons_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      exact Ty.WellFormedLayout.cons_iff.mpr ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ) (hc.1 τ hτ),
        h.2.1, fun υ hυ => ihυ υ hυ (h.2.2 υ hυ) (hc.2 υ hυ)⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro h hc
      rw [Ty.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      have hlen' : (βs.map some).length = n := by simp [hlen]
      exact Ty.WellFormedLayout.fnPtr_iff.mpr ⟨βs, hlen, hC,
        fun τ' hτ' => (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
          (Ty.LC_openLft hlen' τ' [] (hc.2.1 τ' hτ')),
        (ihopen 0 (βs.map some)).2 hτ (Ty.LC_openLft hlen' τ [] hc.2.2)⟩
  | variants T τs V ihτ ihV =>
      intro h hc
      rw [Ty.WellFormedL.variants_iff] at h
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff, Variants.LC_iff] at hc
      exact Ty.WellFormedLayout.variants_iff.mpr ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ) (hc.1 τ hτ),
        h.2.1, fun υs hυs υ hυ => ihV υs hυs υ hυ (h.2.2 υs hυs υ hυ) (hc.2 υs hυs υ hυ)⟩

/-- A well-formed layout is closedness together with the lifetime-insensitive
    part of well-formedness. -/
theorem Ty.WellFormedLayout.iff_closed_L {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} :
    τ.WellFormedLayout D Δ ↔ τ.Closed ∧ τ.WellFormedL D Δ :=
  ⟨fun h => ⟨h.closed _, h.toL⟩, fun h => h.2.toLayout h.1⟩

/-- A well-formed layout is well formed. -/
theorem Ty.WellFormedLayout.toWF {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedLayout D Δ) : τ.WellFormed D Δ := by
  induction h with
  | lit hv => exact .lit hv
  | var hv ha => exact .var hv ha
  | tuple hv _ ih => exact .tupleOld hv ih
  | adt hv hD hα hτ _ ih => exact .adtOld hv hD hα hτ ih
  | cons hv _ hD hτ hn hυ hcomp _ ihτs ih => exact .consOld hv ihτs hD hτ hn hυ hcomp ih
  | box hv _ ih => exact .box hv ih
  | mutBorrow hv hc _ _ ihp ihc => exact .mutBorrow hv hc ihp ihc
  | shrBorrow hv _ ih => exact .shrBorrow hv ih
  | mutLoan hv _ ih => exact .mutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | resBorrow hv hc _ _ ihp ihf => exact .resBorrow hv hc ihp ihf
  | resLoan hv hpc hpf _ _ _ ihp ihc ihf => exact .resLoan hv hpc hpf ihp ihc ihf
  | bot hv _ ih => exact .bot hv ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv hc _ _ ih₀ ih₁ => exact .ifThenElse hv hc ih₀ ih₁
  | fnPtr hv hlen hC _ _ ihs ih => exact .fnPtrOld hv hlen hC ihs ih
  | variants hv _ hD hτ hV hne hlen hcomp _ ihτs ihυs =>
      exact .variants hv (fun j hj => ihτs _ (List.getElem_mem hj)) hD hτ hV hne rfl hlen hcomp
        (fun n υs h k hk => ihυs υs (Variants.lookup_mem h) _ (List.getElem_mem hk))

/-- A closed type satisfying the lifetime-insensitive part of well-formedness is
    well formed. -/
theorem Ty.WellFormedL.toWF {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedL D Δ) (hc : τ.Closed) : τ.WellFormed D Δ :=
  (h.toLayout hc).toWF

theorem Tys.WellFormed.get {D : DeclCtx} {Δ : TyVarCtx} {τs : List Ty}
    (h : Tys.WellFormed D Δ τs) (i : Nat) (hi : i < τs.length) :
    τs[i].WellFormed D Δ :=
  h τs[i] (List.getElem_mem hi)

end BorrowCheck.BC

end
