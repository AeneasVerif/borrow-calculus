module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.LLBCA.Reorganization

/-!
# Inversion of `valid`, `live` and `no_lifetime_for`

`Value.AllValidLifetimes`, `Value.AllLiveLifetimes` and `Value.noLifetimeFor`
are inductive judgements whose lifetime metavariables are optional free
lifetimes. The lemmas below give their inversion at each head constructor: a
lifetime of the type must be free and valid (`LftLiveOptV`), resp. live
(`LftLiveNonemptyV`).
-/

@[expose] public section

namespace BorrowCheck.BC

@[simp] theorem Value.AllValidLifetimes_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Value.AllValidLifetimes Γ (Value.lit τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .lit rfl⟩

@[simp] theorem Value.AllValidLifetimes_var {Γ : LftCtx} {a : String} :
    Value.AllValidLifetimes Γ (Value.var a) ↔ True :=
  ⟨fun _ => trivial, fun _ => .var rfl⟩

@[simp] theorem Value.AllValidLifetimes_bot {Γ : LftCtx} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.bot τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .bot rfl⟩

@[simp] theorem Value.AllValidLifetimes_symbolic {Γ : LftCtx} {s : SymbolId} {τ_lit : Literal.Ty} :
    Value.AllValidLifetimes Γ (Value.symbolic s τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .symbolic rfl⟩

theorem Value.AllValidLifetimes_tuple {Γ : LftCtx} {τs : List Value} :
    Value.AllValidLifetimes Γ (Value.tuple τs) ↔ ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ := by
  constructor
  · intro h
    cases h with
    | tuple heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Value.AllValidLifetimes_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Value} :
    Value.AllValidLifetimes Γ (Value.mutBorrow α τ_p τ_c) ↔ LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ_p ∧ Value.AllValidLifetimes Γ τ_c := by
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

theorem Value.AllValidLifetimes_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.shrBorrow α τ) ↔ LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ := by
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

theorem Value.AllValidLifetimes_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.mutLoan α τ) ↔ LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ := by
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

theorem Value.AllValidLifetimes_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.shrLoan α τ) ↔ LftLiveOptV Γ α ∧ Value.AllValidLifetimes Γ τ := by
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

theorem Value.AllValidLifetimes_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Value} :
    Value.AllValidLifetimes Γ (Value.resBorrow α τ_p β τ_f) ↔ LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Value.AllValidLifetimes Γ τ_p ∧ Value.AllValidLifetimes Γ τ_f := by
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

theorem Value.AllValidLifetimes_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    Value.AllValidLifetimes Γ (Value.resLoan α τ_p τ_c β τ_f) ↔ LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Value.AllValidLifetimes Γ τ_p ∧ Value.AllValidLifetimes Γ τ_c ∧ Value.AllValidLifetimes Γ τ_f := by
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

theorem Value.AllValidLifetimes_box {Γ : LftCtx} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.box τ) ↔ Value.AllValidLifetimes Γ τ := by
  constructor
  · intro h
    cases h with
    | box heq h => cases heq; exact h
    | _ => cases ‹_ = _›
  · exact fun h => .box rfl h

theorem Value.AllValidLifetimes_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)} {τs : List Value} :
    Value.AllValidLifetimes Γ (Value.adt T αs τs) ↔ (∀ α ∈ αs, LftLiveOptV Γ α) ∧ ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ := by
  constructor
  · intro h
    cases h with
    | adt heq hαs hτs =>
      cases heq
      refine ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
      intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact LftLiveOptV_ofOpt.mpr (hαs i hi)
    | _ => cases ‹_ = _›
  · rintro ⟨hαs, hτs⟩
    rw [← LftVar.map_ofOpt_toFree?_of_closed (fun α hα => (hαs α hα).closed)]
    refine .adt rfl (fun i hi => ?_) (List.forall_mem_iff_forall_getElem.mp hτs)
    have hi' : i < αs.length := by simpa using hi
    obtain ⟨a, ha, hlive⟩ := hαs _ (List.getElem_mem hi')
    simp only [List.getElem_map, ha, LftVar.toFree?_ofOpt]
    exact hlive

theorem Value.AllValidLifetimes_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Value} :
    Value.AllValidLifetimes Γ (Value.cons T n τs υs) ↔ ∀ υ ∈ υs, Value.AllValidLifetimes Γ υ := by
  constructor
  · intro h
    cases h with
    | cons heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .cons rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Value.AllValidLifetimes_ifThenElse {Γ : LftCtx} {s : SymbolId} {τ₀ τ₁ : Value} :
    Value.AllValidLifetimes Γ (Value.ifThenElse s τ₀ τ₁) ↔ Value.AllValidLifetimes Γ τ₀ ∧ Value.AllValidLifetimes Γ τ₁ := by
  constructor
  · intro h
    cases h with
    | ifThenElse heq h₀ h₁ => cases heq; exact ⟨h₀, h₁⟩
    | _ => cases ‹_ = _›
  · exact fun h => .ifThenElse rfl h.1 h.2

theorem Value.AllValidLifetimes_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    Value.AllValidLifetimes Γ (Value.fnPtr n C τs τ) ↔ ∃ βs : List Lifetime, Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes) ∧
      LftVarConstraint.AllValid (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) ∧
      (∀ τ' ∈ τs, Value.AllValidLifetimes (Γ.addLives βs) (τ'.openBody (βs.map some))) ∧
      Value.AllValidLifetimes (Γ.addLives βs) (τ.openBody (βs.map some)) := by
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

@[simp] theorem Value.AllLiveLifetimes_lit {Γ : LftCtx} {τ_lit : Literal.Ty} :
    Value.AllLiveLifetimes Γ (Value.lit τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .lit rfl⟩

@[simp] theorem Value.AllLiveLifetimes_var {Γ : LftCtx} {a : String} :
    Value.AllLiveLifetimes Γ (Value.var a) ↔ True :=
  ⟨fun _ => trivial, fun _ => .var rfl⟩

@[simp] theorem Value.AllLiveLifetimes_bot {Γ : LftCtx} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.bot τ) ↔ True :=
  ⟨fun _ => trivial, fun _ => .bot rfl⟩

@[simp] theorem Value.AllLiveLifetimes_symbolic {Γ : LftCtx} {s : SymbolId} {τ_lit : Literal.Ty} :
    Value.AllLiveLifetimes Γ (Value.symbolic s τ_lit) ↔ True :=
  ⟨fun _ => trivial, fun _ => .symbolic rfl⟩

theorem Value.AllLiveLifetimes_tuple {Γ : LftCtx} {τs : List Value} :
    Value.AllLiveLifetimes Γ (Value.tuple τs) ↔ ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ := by
  constructor
  · intro h
    cases h with
    | tuple heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .tuple rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Value.AllLiveLifetimes_mutBorrow {Γ : LftCtx} {α : Option LftVar} {τ_p τ_c : Value} :
    Value.AllLiveLifetimes Γ (Value.mutBorrow α τ_p τ_c) ↔ LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ_p ∧ Value.AllLiveLifetimes Γ τ_c := by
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

theorem Value.AllLiveLifetimes_shrBorrow {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.shrBorrow α τ) ↔ LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ := by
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

theorem Value.AllLiveLifetimes_mutLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.mutLoan α τ) ↔ LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ := by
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

theorem Value.AllLiveLifetimes_shrLoan {Γ : LftCtx} {α : Option LftVar} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.shrLoan α τ) ↔ LftLiveNonemptyV Γ α ∧ Value.AllLiveLifetimes Γ τ := by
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

theorem Value.AllLiveLifetimes_resBorrow {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_f : Value} :
    Value.AllLiveLifetimes Γ (Value.resBorrow α τ_p β τ_f) ↔ LftLiveNonemptyV Γ α ∧ LftLiveNonemptyV Γ β ∧ Value.AllLiveLifetimes Γ τ_p ∧ Value.AllLiveLifetimes Γ τ_f := by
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

theorem Value.AllLiveLifetimes_resLoan {Γ : LftCtx} {α β : Option LftVar} {τ_p τ_c τ_f : Value} :
    Value.AllLiveLifetimes Γ (Value.resLoan α τ_p τ_c β τ_f) ↔ LftLiveNonemptyV Γ α ∧ LftLiveNonemptyV Γ β ∧ Value.AllLiveLifetimes Γ τ_p ∧ Value.AllLiveLifetimes Γ τ_c ∧ Value.AllLiveLifetimes Γ τ_f := by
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

theorem Value.AllLiveLifetimes_box {Γ : LftCtx} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.box τ) ↔ Value.AllLiveLifetimes Γ τ := by
  constructor
  · intro h
    cases h with
    | box heq h => cases heq; exact h
    | _ => cases ‹_ = _›
  · exact fun h => .box rfl h

theorem Value.AllLiveLifetimes_adt {Γ : LftCtx} {T : String} {αs : List (Option LftVar)} {τs : List Value} :
    Value.AllLiveLifetimes Γ (Value.adt T αs τs) ↔ (∀ α ∈ αs, LftLiveNonemptyV Γ α) ∧ ∀ τ ∈ τs, Value.AllLiveLifetimes Γ τ := by
  constructor
  · intro h
    cases h with
    | adt heq hαs hτs =>
      cases heq
      refine ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
      intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact LftLiveNonemptyV_ofOpt.mpr (hαs i hi)
    | _ => cases ‹_ = _›
  · rintro ⟨hαs, hτs⟩
    rw [← LftVar.map_ofOpt_toFree?_of_closed (fun α hα => (hαs α hα).closed)]
    refine .adt rfl (fun i hi => ?_) (List.forall_mem_iff_forall_getElem.mp hτs)
    have hi' : i < αs.length := by simpa using hi
    obtain ⟨a, ha, hlive⟩ := hαs _ (List.getElem_mem hi')
    simp only [List.getElem_map, ha, LftVar.toFree?_ofOpt]
    exact hlive

theorem Value.AllLiveLifetimes_cons {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Value} :
    Value.AllLiveLifetimes Γ (Value.cons T n τs υs) ↔ ∀ υ ∈ υs, Value.AllLiveLifetimes Γ υ := by
  constructor
  · intro h
    cases h with
    | cons heq h => cases heq; exact List.forall_mem_iff_forall_getElem.mpr h
    | _ => cases ‹_ = _›
  · exact fun h => .cons rfl (List.forall_mem_iff_forall_getElem.mp h)

theorem Value.AllLiveLifetimes_ifThenElse {Γ : LftCtx} {s : SymbolId} {τ₀ τ₁ : Value} :
    Value.AllLiveLifetimes Γ (Value.ifThenElse s τ₀ τ₁) ↔ Value.AllLiveLifetimes Γ τ₀ ∧ Value.AllLiveLifetimes Γ τ₁ := by
  constructor
  · intro h
    cases h with
    | ifThenElse heq h₀ h₁ => cases heq; exact ⟨h₀, h₁⟩
    | _ => cases ‹_ = _›
  · exact fun h => .ifThenElse rfl h.1 h.2

theorem Value.AllLiveLifetimes_fnPtr {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value} :
    Value.AllLiveLifetimes Γ (Value.fnPtr n C τs τ) ↔ ∃ βs : List Lifetime, Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes) ∧
      LftVarConstraint.AllLive (Γ.addLives βs) (LftVarConstraint.openBody (βs.map some) C) ∧
      (∀ τ' ∈ τs, Value.AllLiveLifetimes (Γ.addLives βs) (τ'.openBody (βs.map some))) ∧
      Value.AllLiveLifetimes (Γ.addLives βs) (τ.openBody (βs.map some)) := by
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
    Value.noLifetimeFor Γ (Value.mutBorrow α τ_p τ_c) ↔ LftLiveOptV Γ α ∧ Value.noLifetimeFor Γ τ_p ∧ Value.noLifetimeFor Γ τ_c := by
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
    Value.noLifetimeFor Γ (Value.shrBorrow α τ) ↔ LftLiveOptV Γ α ∧ Value.noLifetimeFor Γ τ := by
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
    Value.noLifetimeFor Γ (Value.mutLoan α τ) ↔ LftLiveOptV Γ α ∧ Value.noLifetimeFor Γ τ := by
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
    Value.noLifetimeFor Γ (Value.shrLoan α τ) ↔ LftLiveOptV Γ α ∧ Value.noLifetimeFor Γ τ := by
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
    Value.noLifetimeFor Γ (Value.resBorrow α τ_p β τ_f) ↔ LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Value.noLifetimeFor Γ τ_p ∧ Value.noLifetimeFor Γ τ_f := by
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
    Value.noLifetimeFor Γ (Value.resLoan α τ_p τ_c β τ_f) ↔ LftLiveOptV Γ α ∧ LftLiveOptV Γ β ∧ Value.noLifetimeFor Γ τ_p ∧ Value.noLifetimeFor Γ τ_c ∧ Value.noLifetimeFor Γ τ_f := by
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
    Value.noLifetimeFor Γ (Value.adt T αs τs) ↔ (∀ α ∈ αs, LftLiveOptV Γ α) ∧ ∀ τ ∈ τs, Value.noLifetimeFor Γ τ := by
  constructor
  · intro h
    cases h with
    | adt heq hαs hτs =>
      cases heq
      refine ⟨?_, List.forall_mem_iff_forall_getElem.mpr hτs⟩
      intro α hα
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      exact LftLiveOptV_ofOpt.mpr (hαs i hi)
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

/-- `no_lifetime_for(Γ, τ)` and `Γ ⊢ valid(τ)` have the same rules. -/
theorem Value.noLifetimeFor.allValid {Γ : LftCtx} {τ : Value}
    (h : τ.noLifetimeFor Γ) : τ.AllValidLifetimes Γ := by
  induction h with
  | lit heq => exact .lit heq
  | var heq => exact .var heq
  | tuple heq _ ih => exact .tuple heq ih
  | box heq _ ih => exact .box heq ih
  | mutBorrow heq hα _ _ ihp ihc => exact .mutBorrow heq hα ihp ihc
  | shrBorrow heq hα _ ih => exact .shrBorrow heq hα ih
  | resBorrow heq hα hβ _ _ ihp ihf => exact .resBorrow heq hα hβ ihp ihf
  | mutLoan heq hα _ ih => exact .mutLoan heq hα ih
  | shrLoan heq hα _ ih => exact .shrLoan heq hα ih
  | resLoan heq hα hβ _ _ _ ihp ihc ihf => exact .resLoan heq hα hβ ihp ihc ihf
  | adt heq hαs _ ih => exact .adt heq hαs ih
  | cons heq _ ih => exact .cons heq ih
  | bot heq => exact .bot heq
  | symbolic heq => exact .symbolic heq
  | ifThenElse heq _ _ ih₀ ih₁ => exact .ifThenElse heq ih₀ ih₁
  | fnPtr heq hfr hC _ _ ihs ih => exact .fnPtr heq hfr hC ihs ih

/-- `Γ ⊢ valid(τ)` and `no_lifetime_for(Γ, τ)` have the same rules. -/
theorem Value.AllValidLifetimes.noLifetimeFor {Γ : LftCtx} {τ : Value}
    (h : τ.AllValidLifetimes Γ) : τ.noLifetimeFor Γ := by
  induction h with
  | lit heq => exact .lit heq
  | var heq => exact .var heq
  | tuple heq _ ih => exact .tuple heq ih
  | box heq _ ih => exact .box heq ih
  | mutBorrow heq hα _ _ ihp ihc => exact .mutBorrow heq hα ihp ihc
  | shrBorrow heq hα _ ih => exact .shrBorrow heq hα ih
  | resBorrow heq hα hβ _ _ ihp ihf => exact .resBorrow heq hα hβ ihp ihf
  | mutLoan heq hα _ ih => exact .mutLoan heq hα ih
  | shrLoan heq hα _ ih => exact .shrLoan heq hα ih
  | resLoan heq hα hβ _ _ _ ihp ihc ihf => exact .resLoan heq hα hβ ihp ihc ihf
  | adt heq hαs _ ih => exact .adt heq hαs ih
  | cons heq _ ih => exact .cons heq ih
  | bot heq => exact .bot heq
  | symbolic heq => exact .symbolic heq
  | ifThenElse heq _ _ ih₀ ih₁ => exact .ifThenElse heq ih₀ ih₁
  | fnPtr heq hfr hC _ _ ihs ih => exact .fnPtr heq hfr hC ihs ih

theorem Value.noLifetimeFor_iff_allValid {Γ : LftCtx} {τ : Value} :
    τ.noLifetimeFor Γ ↔ τ.AllValidLifetimes Γ :=
  ⟨Value.noLifetimeFor.allValid, Value.AllValidLifetimes.noLifetimeFor⟩

end BorrowCheck.BC

end
