/-
  BorrowCheck.BC.Proofs.WellFormed — Lemmas about well-formedness of BC values

  See `doc/BC/12-well-formed.typ` for the canonical definition; the predicate
  itself lives in `BorrowCheck.BC.WellFormed`.
-/
module

public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.DocGen.Attr

@[expose] public section

namespace BorrowCheck.BC

/-! ### Inversion lemmas

`Value.WellFormed` is an inductive judgement with one constructor per equation
of `well_formed` (`doc/BC/12-well-formed.typ`), whose lifetime metavariables are
optional free lifetimes. These lemmas expose it as equations on the stored
lifetimes: a stored lifetime is free exactly when it is not bound
(`LftVar.ClosedIn []`), which is recorded by a last conjunct. A function pointer
is well formed when its bodies, opened with some lifetimes, are well formed
(`Value.WellFormed.fnPtr_iff`). -/

/-- A stored lifetime which is not bound, as an optional free lifetime. -/
private theorem LftVar.closed_ofOpt_iff {α : Option LftVar} :
    LftVar.ClosedIn [] α ↔ ∃ α' : Option Lifetime, α = LftVar.ofOpt α' :=
  ⟨LftVar.LC_nil_exists, fun ⟨α', h⟩ => h ▸ LftVar.LC_ofOpt [] α'⟩

@[simp] theorem Value.WellFormed.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    (Value.tuple τs).WellFormed D Δ ↔ ∀ τ ∈ τs, τ.WellFormed D Δ := by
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
  · exact Value.WellFormed.tuple rfl

@[simp] theorem Value.WellFormed.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).WellFormed D Δ ↔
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
  · rintro ⟨hcomp, hp, hc, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Value.WellFormed.mutBorrow (α := α') (by simp) hcomp hp hc

@[simp] theorem Value.WellFormed.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.shrBorrow α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.ClosedIn [] α := by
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
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Value.WellFormed.shrBorrow (α := α') (by simp) hτ

@[simp] theorem Value.WellFormed.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.mutLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.ClosedIn [] α := by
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
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Value.WellFormed.mutLoan (α := α') (by simp) hτ

@[simp] theorem Value.WellFormed.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.shrLoan α τ).WellFormed D Δ ↔ τ.WellFormed D Δ ∧ LftVar.ClosedIn [] α := by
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
  · rintro ⟨hτ, hα⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    exact Value.WellFormed.shrLoan (α := α') (by simp) hτ

@[simp] theorem Value.WellFormed.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.box τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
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
  · exact Value.WellFormed.box rfl

@[simp] theorem Value.WellFormed.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    (Value.resLoan α τ_p τ_c β τ_f).WellFormed D Δ ↔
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
  · rintro ⟨hpc, hpf, hp, hc, hf, hα, hβ⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    obtain ⟨β', rfl⟩ := LftVar.closed_ofOpt_iff.mp hβ
    exact Value.WellFormed.resLoan (α := α') (β := β') (by simp) hpc hpf hp hc hf

@[simp] theorem Value.WellFormed.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormed D Δ ↔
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
  · rintro ⟨hpf, hp, hf, hα, hβ⟩
    obtain ⟨α', rfl⟩ := LftVar.closed_ofOpt_iff.mp hα
    obtain ⟨β', rfl⟩ := LftVar.closed_ofOpt_iff.mp hβ
    exact Value.WellFormed.resBorrow (α := α') (β := β') (by simp) hpf hp hf

@[simp] theorem Value.WellFormed.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormed D Δ ↔ τ.WellFormed D Δ := by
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
  · exact Value.WellFormed.bot rfl

/-- A function pointer is well formed when its constraints and bodies, opened
    with some lifetimes, are closed and well formed. -/
@[simp] theorem Value.WellFormed.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    (Value.fnPtr n C τs τ).WellFormed D Δ ↔
      ∃ βs : List Lifetime, βs.length = n ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
        (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).WellFormed D Δ) ∧
        (τ.openBody (βs.map some)).WellFormed D Δ := by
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
  · rintro ⟨βs, hlen, hC, hτs, hτ⟩
    exact Value.WellFormed.fnPtr rfl hlen hC hτs hτ

@[simp] theorem Value.WellFormed.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Value.lit l).WellFormed D Δ ↔ True :=
  ⟨fun _ => trivial, fun _ => Value.WellFormed.lit rfl⟩

@[simp] theorem Value.WellFormed.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Value.var a).WellFormed D Δ ↔ a ∈ Δ.names := by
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
  · exact Value.WellFormed.var rfl

@[simp] theorem Value.WellFormed.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {l : Literal.Ty} :
    (Value.symbolic s l).WellFormed D Δ ↔ True :=
  ⟨fun _ => trivial, fun _ => Value.WellFormed.symbolic rfl⟩

@[simp] theorem Value.WellFormed.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ ↔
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
  · rintro ⟨hc, h₀, h₁⟩
    exact Value.WellFormed.ifThenElse rfl hc h₀ h₁

theorem Value.WellFormed.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).WellFormed D Δ ↔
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
  · rintro ⟨⟨T_d, hD, hα, hτ⟩, hτs, hαc⟩
    have hfree : αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id αs]
      exact List.map_congr_left fun α hαm =>
        (LftVar.ofOpt_toFree?_of_closed (hαc α hαm)).symm
    rw [hfree]
    exact Value.WellFormed.adt rfl hD (by simp [hα]) hτ hτs

theorem Value.WellFormed.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Value} :
    (Value.cons T n τs υs).WellFormed D Δ ↔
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
        exact ⟨hτs, ⟨_, hD, hτ, hn, by simpa [TypeDecl.fieldTypes] using hυ, hcomp⟩, hυs⟩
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
  · rintro ⟨hτs, ⟨T_d, hD, hτ, hn, hυ, hcomp⟩, hυs⟩
    exact Value.WellFormed.cons rfl hτs hD hτ hn (by simpa [TypeDecl.fieldTypes] using hυ)
      hcomp hυs

/-- A well-formed constructor's layout arguments give a well-formed folded ADT
    at any lifetime vector of the declared arity. -/
theorem Value.WellFormed.ofCons {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs υs : List Value}
    (h : (Value.cons T n τs υs).WellFormed D Δ)
    (hD : D.HasTypeDecl T T_d) (hα : T_d.lifetimes.length = αs.length)
    (hαLC : ∀ α ∈ αs, LftVar.ClosedIn [] α) :
    (Value.adt T αs τs).WellFormed D Δ := by
  obtain ⟨hargs, ⟨T_d', hD', hτ, -⟩, -⟩ := Value.WellFormed.cons_iff.mp h
  have heq := hD.unique hD'
  subst T_d'
  exact Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hD, hα, hτ⟩, hargs, hαLC⟩

/-! ### Well-formed types are closed -/

/-- A well-formed type has no dangling bound lifetime. -/
theorem Value.WellFormed.closed {D : DeclCtx} {Δ : TyVarCtx} :
    (τ : Value) → τ.WellFormed D Δ → τ.Closed
  | .lit _, _ => by simp [Value.Closed, Value.ClosedIn]
  | .var _, _ => by simp [Value.Closed, Value.ClosedIn]
  | .symbolic _ _, _ => by simp [Value.Closed, Value.ClosedIn]
  | .tuple τs, h => by
      rw [Value.WellFormed.tuple_iff] at h
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff]
      exact fun τ hτ => Value.WellFormed.closed τ (h τ hτ)
  | .mutBorrow α τ_p τ_c, h => by
      rw [Value.WellFormed.mutBorrow_iff] at h
      exact ⟨h.2.2.2, Value.WellFormed.closed τ_p h.2.1, Value.WellFormed.closed τ_c h.2.2.1⟩
  | .shrBorrow α τ, h => by
      rw [Value.WellFormed.shrBorrow_iff] at h
      exact ⟨h.2, Value.WellFormed.closed τ h.1⟩
  | .mutLoan α τ, h => by
      rw [Value.WellFormed.mutLoan_iff] at h
      exact ⟨h.2, Value.WellFormed.closed τ h.1⟩
  | .shrLoan α τ, h => by
      rw [Value.WellFormed.shrLoan_iff] at h
      exact ⟨h.2, Value.WellFormed.closed τ h.1⟩
  | .resBorrow α τ_p β τ_f, h => by
      rw [Value.WellFormed.resBorrow_iff] at h
      exact ⟨h.2.2.2.1, Value.WellFormed.closed τ_p h.2.1, h.2.2.2.2,
        Value.WellFormed.closed τ_f h.2.2.1⟩
  | .resLoan α τ_p τ_c β τ_f, h => by
      rw [Value.WellFormed.resLoan_iff] at h
      exact ⟨h.2.2.2.2.2.1, Value.WellFormed.closed τ_p h.2.2.1,
        Value.WellFormed.closed τ_c h.2.2.2.1, h.2.2.2.2.2.2,
        Value.WellFormed.closed τ_f h.2.2.2.2.1⟩
  | .box τ, h => by
      rw [Value.WellFormed.box_iff] at h
      exact Value.WellFormed.closed τ h
  | .bot τ, h => by
      rw [Value.WellFormed.bot_iff] at h
      exact Value.WellFormed.closed τ h
  | .ifThenElse _ τ₀ τ₁, h => by
      rw [Value.WellFormed.ifThenElse_iff] at h
      exact ⟨Value.WellFormed.closed τ₀ h.2.1, Value.WellFormed.closed τ₁ h.2.2⟩
  | .adt T αs τs, h => by
      rw [Value.WellFormed.adt_iff] at h
      refine ⟨h.2.2, ?_⟩
      rw [Values.LC_iff]
      exact fun τ hτ => Value.WellFormed.closed τ (h.2.1 τ hτ)
  | .cons T m τs υs, h => by
      rw [Value.WellFormed.cons_iff] at h
      refine ⟨?_, ?_⟩
      · rw [Values.LC_iff]
        exact fun τ hτ => Value.WellFormed.closed τ (h.1 τ hτ)
      · rw [Values.LC_iff]
        exact fun υ hυ => Value.WellFormed.closed υ (h.2.2 υ hυ)
  | .fnPtr n C τs τ, h => by
      rw [Value.WellFormed.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      have hlen' : (βs.map some).length = n := by simp [hlen]
      simp only [LftVarConstraint.Closed, LftVarConstraint.ClosedIn,
        LftVarConstraint.openBody, LftVarConstraint.openLft, List.forall_mem_map] at hC
      refine ⟨fun c hc => ?_, ?_, ?_⟩
      · have hc' := hC c hc
        exact ⟨LftVar.closedIn_of_openLft (A := []) hlen' hc'.1,
          LftVar.closedIn_of_openLft (A := []) hlen' hc'.2⟩
      · rw [Values.LC_iff]
        intro τ' hτ'
        exact Value.closedIn_of_openLft hlen' τ' []
          (Value.WellFormed.closed (τ'.openBody (βs.map some)) (hτs τ' hτ'))
      · exact Value.closedIn_of_openLft hlen' τ []
          (Value.WellFormed.closed (τ.openBody (βs.map some)) hτ)
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

/-! ### The lifetime-insensitive part of well-formedness

`Value.WellFormedL` is `Value.WellFormed` without the closedness of the
lifetimes of borrows, loans and ADTs. Compatibility and subtyping do not
preserve closedness (they relate arbitrary lifetimes at several positions, e.g.
`SharedSubtype-SharedLoan` or the annotation of `Subtype-Bot`), while they
preserve this part, which is what their well-formedness lemmas track. A type is
well formed exactly when it is closed and satisfies `Value.WellFormedL`
(`Value.WellFormed.iff_closed_L`). Proof-only. -/

/-- The lifetime-insensitive part of `Value.WellFormed`. Proof-only. -/
def Value.WellFormedL (D : DeclCtx) (Δ : TyVarCtx) : Value → Prop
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
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
        (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).WellFormedL D Δ) ∧
        (τ.openBody (βs.map some)).WellFormedL D Δ
  termination_by τ => τ.size
  decreasing_by value_size_decreasing

@[simp] theorem Value.WellFormedL.tuple_iff {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value} :
    (Value.tuple τs).WellFormedL D Δ ↔ ∀ τ ∈ τs, τ.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.mutBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ_p τ_c : Value} :
    (Value.mutBorrow α τ_p τ_c).WellFormedL D Δ ↔
      Compat D τ_p τ_c ∧ τ_p.WellFormedL D Δ ∧ τ_c.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.shrBorrow_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.shrBorrow α τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.mutLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.mutLoan α τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.shrLoan_iff {D : DeclCtx} {Δ : TyVarCtx} {α : Option LftVar}
    {τ : Value} :
    (Value.shrLoan α τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.box_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.box τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.resLoan_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    (Value.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ ↔
      Compat D τ_p τ_c ∧ Compat D τ_p τ_f ∧
        τ_p.WellFormedL D Δ ∧ τ_c.WellFormedL D Δ ∧ τ_f.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.resBorrow_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      Compat D τ_p τ_f ∧ τ_p.WellFormedL D Δ ∧ τ_f.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.bot_iff {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    (Value.bot τ).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.fnPtr_iff {D : DeclCtx} {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    (Value.fnPtr n C τs τ).WellFormedL D Δ ↔
      ∃ βs : List Lifetime, βs.length = n ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
        (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).WellFormedL D Δ) ∧
        (τ.openBody (βs.map some)).WellFormedL D Δ := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.lit_iff {D : DeclCtx} {Δ : TyVarCtx} {l : Literal.Ty} :
    (Value.lit l).WellFormedL D Δ ↔ True := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.var_iff {D : DeclCtx} {Δ : TyVarCtx} {a : String} :
    (Value.var a).WellFormedL D Δ ↔ a ∈ Δ.names := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.symbolic_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {l : Literal.Ty} :
    (Value.symbolic s l).WellFormedL D Δ ↔ True := by
  rw [Value.WellFormedL]

@[simp] theorem Value.WellFormedL.ifThenElse_iff {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ : Value} :
    (Value.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
      Compat D τ₀ τ₁ ∧ τ₀.WellFormedL D Δ ∧ τ₁.WellFormedL D Δ := by
  rw [Value.WellFormedL]

theorem Value.WellFormedL.adt_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} :
    (Value.adt T αs τs).WellFormedL D Δ ↔
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.lifetimes.length = αs.length ∧
        T_d.typeVars.length = τs.length) ∧
      ∀ τ ∈ τs, τ.WellFormedL D Δ := by
  rw [Value.WellFormedL]

theorem Value.WellFormedL.cons_iff {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {τs υs : List Value} :
    (Value.cons T n τs υs).WellFormedL D Δ ↔
      (∀ τ ∈ τs, τ.WellFormedL D Δ) ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        n < T_d.constructors.length ∧
        let αs := List.replicate T_d.lifetimes.length none
        (T_d.fieldTypes n αs τs).length = υs.length ∧
        ∀ k (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n αs τs)[k] υs[k]) ∧
      (∀ υ ∈ υs, υ.WellFormedL D Δ) := by
  conv_lhs => rw [Value.WellFormedL]

/-- `Value.WellFormed.ofCons` for the lifetime-insensitive part. -/
theorem Value.WellFormedL.ofCons {D : DeclCtx} {Δ : TyVarCtx} {T : String} {n : Nat}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs υs : List Value}
    (h : (Value.cons T n τs υs).WellFormedL D Δ)
    (hD : D.HasTypeDecl T T_d) (hα : T_d.lifetimes.length = αs.length) :
    (Value.adt T αs τs).WellFormedL D Δ := by
  obtain ⟨hargs, ⟨T_d', hD', hτ, -⟩, -⟩ := Value.WellFormedL.cons_iff.mp h
  have heq := hD.unique hD'
  subst T_d'
  exact Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hD, hα, hτ⟩, hargs⟩

/-- A well-formed type satisfies the lifetime-insensitive part of
    well-formedness. -/
theorem Value.WellFormed.toL {D : DeclCtx} {Δ : TyVarCtx} :
    {τ : Value} → τ.WellFormed D Δ → τ.WellFormedL D Δ := by
  intro τ
  induction τ using Value.induct_open with
  | lit => intro _; simp
  | var => intro h; simpa using h
  | symbolic => intro _; simp
  | tuple τs ih =>
      intro h
      rw [Value.WellFormed.tuple_iff] at h
      rw [Value.WellFormedL.tuple_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormed.mutBorrow_iff] at h
      exact Value.WellFormedL.mutBorrow_iff.mpr ⟨h.1, ihp h.2.1, ihc h.2.2.1⟩
  | shrBorrow α τ ih =>
      intro h
      exact Value.WellFormedL.shrBorrow_iff.mpr (ih (Value.WellFormed.shrBorrow_iff.mp h).1)
  | mutLoan α τ ih =>
      intro h
      exact Value.WellFormedL.mutLoan_iff.mpr (ih (Value.WellFormed.mutLoan_iff.mp h).1)
  | shrLoan α τ ih =>
      intro h
      exact Value.WellFormedL.shrLoan_iff.mpr (ih (Value.WellFormed.shrLoan_iff.mp h).1)
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      rw [Value.WellFormed.resBorrow_iff] at h
      exact Value.WellFormedL.resBorrow_iff.mpr ⟨h.1, ihp h.2.1, ihf h.2.2.1⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      rw [Value.WellFormed.resLoan_iff] at h
      exact Value.WellFormedL.resLoan_iff.mpr
        ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2.1⟩
  | box τ ih =>
      intro h
      exact Value.WellFormedL.box_iff.mpr (ih (Value.WellFormed.box_iff.mp h))
  | bot τ ih =>
      intro h
      exact Value.WellFormedL.bot_iff.mpr (ih (Value.WellFormed.bot_iff.mp h))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormed.ifThenElse_iff] at h
      exact Value.WellFormedL.ifThenElse_iff.mpr ⟨h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormed.adt_iff] at h
      exact Value.WellFormedL.adt_iff.mpr ⟨h.1, fun τ hτ => ih τ hτ (h.2.1 τ hτ)⟩
  | cons T m τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormed.cons_iff] at h
      exact Value.WellFormedL.cons_iff.mpr
        ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ), h.2.1, fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      rw [Value.WellFormed.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      exact Value.WellFormedL.fnPtr_iff.mpr ⟨βs, hlen, hC,
        fun τ' hτ' => (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ'),
        (ihopen 0 (βs.map some)).2 hτ⟩

/-- A closed type satisfying the lifetime-insensitive part of well-formedness
    is well formed. -/
theorem Value.WellFormedL.toWF {D : DeclCtx} {Δ : TyVarCtx} :
    {τ : Value} → τ.WellFormedL D Δ → τ.Closed → τ.WellFormed D Δ := by
  intro τ
  induction τ using Value.induct_open with
  | lit => intro _ _; simp
  | var => intro h _; simpa using h
  | symbolic => intro _ _; simp
  | tuple τs ih =>
      intro h hc
      rw [Value.WellFormedL.tuple_iff] at h
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      rw [Value.WellFormed.tuple_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ) (hc τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h hc
      rw [Value.WellFormedL.mutBorrow_iff] at h
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact Value.WellFormed.mutBorrow_iff.mpr ⟨h.1, ihp h.2.1 hc.2.1, ihc h.2.2 hc.2.2, hc.1⟩
  | shrBorrow α τ ih =>
      intro h hc
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact Value.WellFormed.shrBorrow_iff.mpr
        ⟨ih (Value.WellFormedL.shrBorrow_iff.mp h) hc.2, hc.1⟩
  | mutLoan α τ ih =>
      intro h hc
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact Value.WellFormed.mutLoan_iff.mpr
        ⟨ih (Value.WellFormedL.mutLoan_iff.mp h) hc.2, hc.1⟩
  | shrLoan α τ ih =>
      intro h hc
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact Value.WellFormed.shrLoan_iff.mpr
        ⟨ih (Value.WellFormedL.shrLoan_iff.mp h) hc.2, hc.1⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h hc
      rw [Value.WellFormedL.resBorrow_iff] at h
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact Value.WellFormed.resBorrow_iff.mpr
        ⟨h.1, ihp h.2.1 hc.2.1, ihf h.2.2 hc.2.2.2, hc.1, hc.2.2.1⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h hc
      rw [Value.WellFormedL.resLoan_iff] at h
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact Value.WellFormed.resLoan_iff.mpr ⟨h.1, h.2.1, ihp h.2.2.1 hc.2.1,
        ihc h.2.2.2.1 hc.2.2.1, ihf h.2.2.2.2 hc.2.2.2.2, hc.1, hc.2.2.2.1⟩
  | box τ ih =>
      intro h hc
      exact Value.WellFormed.box_iff.mpr (ih (Value.WellFormedL.box_iff.mp h) hc)
  | bot τ ih =>
      intro h hc
      exact Value.WellFormed.bot_iff.mpr (ih (Value.WellFormedL.bot_iff.mp h) hc)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h hc
      rw [Value.WellFormedL.ifThenElse_iff] at h
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact Value.WellFormed.ifThenElse_iff.mpr ⟨h.1, ih₀ h.2.1 hc.1, ih₁ h.2.2 hc.2⟩
  | adt T αs τs ih =>
      intro h hc
      rw [Value.WellFormedL.adt_iff] at h
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      exact Value.WellFormed.adt_iff.mpr
        ⟨h.1, fun τ hτ => ih τ hτ (h.2 τ hτ) (hc.2 τ hτ), hc.1⟩
  | cons T m τs υs ihτ ihυ =>
      intro h hc
      rw [Value.WellFormedL.cons_iff] at h
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      exact Value.WellFormed.cons_iff.mpr ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ) (hc.1 τ hτ),
        h.2.1, fun υ hυ => ihυ υ hυ (h.2.2 υ hυ) (hc.2 υ hυ)⟩
  | fnPtr n C τs τ _ _ ihopen =>
      intro h hc
      rw [Value.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, hlen, hC, hτs, hτ⟩ := h
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      have hlen' : (βs.map some).length = n := by simp [hlen]
      exact Value.WellFormed.fnPtr_iff.mpr ⟨βs, hlen, hC,
        fun τ' hτ' => (ihopen 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
          (Value.LC_openLft hlen' τ' [] (hc.2.1 τ' hτ')),
        (ihopen 0 (βs.map some)).2 hτ (Value.LC_openLft hlen' τ [] hc.2.2)⟩

/-- Well-formedness is closedness together with its lifetime-insensitive part. -/
theorem Value.WellFormed.iff_closed_L {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} :
    τ.WellFormed D Δ ↔ τ.Closed ∧ τ.WellFormedL D Δ :=
  ⟨fun h => ⟨h.closed, h.toL⟩, fun h => h.2.toWF h.1⟩

theorem Values.WellFormed.get {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : Values.WellFormed D Δ τs) (i : Nat) (hi : i < τs.length) :
    τs[i].WellFormed D Δ :=
  h τs[i] (List.getElem_mem hi)

end BorrowCheck.BC

end
