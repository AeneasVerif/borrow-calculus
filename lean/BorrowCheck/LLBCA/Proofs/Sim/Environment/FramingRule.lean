/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.FramingRule — transports of the framing rule

  The framing rule (`doc/Proofs/llbca.typ`, § Environments; Lean `Env.OuterFramesViewFrozen`)
  reads the outer named bindings, `Γ.frozen` and `hidden(Γ) ∖ lists(Ω)`. This file relates
  `lists(Ω)` to the environment operations (updates, writes, held operand values) and
  transports the rule across them.
-/
module

public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NoSelfList

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Inversion of `inits_frozen` -/

theorem Value.InitsFrozen.box_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {v₀ : Value}
    (h : Value.InitsFrozen Γ X (.box v₀)) : v₀.InitsFrozen Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.fakeMutLoan_inv
    {Γ : BC.LftCtx} {X : Finset Lifetime} {α : Option Lifetime} {v₀ : Value}
    (h : Value.InitsFrozen Γ X (.fakeMutLoan α v₀)) : v₀.InitsFrozen Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.shrLoan_inv
    {Γ : BC.LftCtx} {X : Finset Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v₀ :
    Value}
    (h : Value.InitsFrozen Γ X (.shrLoan vis ℓ α v₀)) : v₀.InitsFrozen Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.ifThenElse_inv
    {Γ : BC.LftCtx} {X : Finset Lifetime} {s : SymbolId} {b : Bool} {v₀ : Value} {τ_i_0 τ :
    BC.Value}
    (h : Value.InitsFrozen Γ X (.ifThenElse s b v₀ τ_i_0 τ)) : v₀.InitsFrozen Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.tuple_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {vs : List Value}
    (h : Value.InitsFrozen Γ X (.tuple vs)) :
    ∀ (i : Nat) (hi : i < vs.length), vs[i].InitsFrozen Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.adt_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {T : String} {n : Nat}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : Value.InitsFrozen Γ X (.adt T n true αs? τs υs ηs τ_h_0?)) :
    ∀ (k : Nat) (hk : k < υs.length), υs[k].InitsFrozen Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.mutBorrow_inv
    {Γ : BC.LftCtx} {X : Finset Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : Value.InitsFrozen Γ X (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) : (α₀ ∈ Γ.frozen ∨
    (α = none ∧ α₀ ∈ X)) ∧ v_c.InitsFrozen Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact ⟨hα, h⟩

theorem Value.InitsFrozen.mutLoan_inv
    {Γ : BC.LftCtx} {X : Finset Lifetime} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f :
    BC.Value} {τs : List BC.Value}
    (h : Value.InitsFrozen Γ X (.mutLoan vis ℓ α₀ α τ_f τs)) : α₀ ∈ Γ.frozen := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.resLoan_inv
    {Γ : BC.LftCtx} {X : Finset Lifetime} {res vis : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α :
    Option Lifetime} {τ_p : BC.Value} {v_c : Value} {β₀ : Lifetime} {β : Option Lifetime} {τ_f :
    BC.Value} {τs : List BC.Value}
    (h : Value.InitsFrozen Γ X
    (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) : α₀ ∈ Γ.frozen ∧ β₀ ∈ Γ.frozen ∧ (res = true →
    v_c.InitsFrozen Γ X) := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα, hβ, h⟩
    | ⟨⟨⟩⟩
  exact ⟨hα, hβ, h⟩


/-! ### Paths that `inits_frozen` descends along -/

/-- Proof-only: `P` reads `w` in `v` through the children that `inits_frozen` descends into
    (box, mutable-borrow content, fake mutable loan, shared loan, if-then-else, reserved loan
    with `res = true`, tuple fields, unfolded ADT fields). A dying
    loan or borrow in an outer named binding is never at the end of such a path. -/
inductive Value.InitsPath : Value → PathElems → Value → Prop where
  | base : ∀ {v w : Value} {P : PathElems}, P = [] → w = v → InitsPath v P w
  | derefBox : ∀ {v w : Value} {P : PathElems} {v₀ : Value} {Q : PathElems},
      v = .box v₀ → P = .deref :: Q → InitsPath v₀ Q w → InitsPath v P w
  | derefMutBorrow : ∀ {v w : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {v_c : Value} {Q : PathElems},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c → P = .deref :: Q → InitsPath v_c Q w →
      InitsPath v P w
  | fakeMutLoan : ∀ {v w : Value} {P : PathElems} {α : Option Lifetime} {v₀ : Value}
      {Q : PathElems},
      v = .fakeMutLoan α v₀ → P = .loan :: Q → InitsPath v₀ Q w → InitsPath v P w
  | shrLoan : ∀ {v w : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {v₀ : Value} {Q : PathElems},
      v = .shrLoan vis ℓ α v₀ → P = .loan :: Q → InitsPath v₀ Q w → InitsPath v P w
  | ifThenElse : ∀ {v w : Value} {P : PathElems} {s : SymbolId} {b : Bool} {v₀ : Value}
      {τ_i_0 τ : BC.Value} {Q : PathElems},
      v = .ifThenElse s b v₀ τ_i_0 τ → P = .ifThenElse :: Q → InitsPath v₀ Q w →
      InitsPath v P w
  | resLoan : ∀ {v w : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime}
      {τ_p : BC.Value} {v_c : Value} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value} {Q : PathElems},
      v = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs → P = .loan :: Q →
      InitsPath v_c Q w → InitsPath v P w
  | fieldTuple : ∀ {v w : Value} {P : PathElems} {vs : List Value} {i : Nat} {v_i : Value}
      {Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i → P = .field i :: Q → InitsPath v_i Q w →
      InitsPath v P w
  | fieldAdt : ∀ {v w : Value} {P : PathElems} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
      {f : Nat} {υ_f : Value} {Q : PathElems},
      v = .adt T n true αs? τs υs ηs τ_h_0? → υs[f]? = some υ_f → P = .field f :: Q →
      InitsPath υ_f Q w → InitsPath v P w

/-- `inits_frozen` descends along an `InitsPath`. -/
theorem Value.InitsFrozen.initsPath {Γ : BC.LftCtx} {X : Finset Lifetime} {v w : Value}
    {P : PathElems} (h : v.InitsFrozen Γ X) (hp : Value.InitsPath v P w) :
    w.InitsFrozen Γ X := by
  induction hp with
  | base _ hw => subst hw; exact h
  | derefBox hv _ _ ih => subst hv; exact ih h.box_inv
  | derefMutBorrow hv _ _ ih => subst hv; exact ih h.mutBorrow_inv.2
  | fakeMutLoan hv _ _ ih => subst hv; exact ih h.fakeMutLoan_inv
  | shrLoan hv _ _ ih => subst hv; exact ih h.shrLoan_inv
  | ifThenElse hv _ _ ih => subst hv; exact ih h.ifThenElse_inv
  | resLoan hv _ _ ih => subst hv; exact ih (h.resLoan_inv.2.2 rfl)
  | fieldTuple hv hget _ _ ih =>
      subst hv
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih (h.tuple_inv _ hi)
  | fieldAdt hv hget _ _ ih =>
      subst hv
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih (h.adt_inv _ hi)

/-! ### `lists(Ω)` along environment operations -/

/-- A list of a binding of `Ω` is a list of `Ω`. -/
theorem Env.hiddenLists_subset_of_mem {Ω : Env} {p : Binder × Value} (hp : p ∈ Ω.bindings) :
    p.2.hiddenLists ⊆ Ω.hiddenLists :=
  fun _ hη => Env.mem_hiddenLists.mpr ⟨p, hp, hη⟩

/-- A list of a looked-up binding is a list of `Ω`. -/
theorem Env.hiddenLists_subset_of_lookup {Ω : Env} {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) : v.hiddenLists ⊆ Ω.hiddenLists := by
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
  exact Env.hiddenLists_subset_of_mem hb

/-- Updating a binding with `v` lists at most the lists of `Ω` and of `v`. -/
theorem Env.hiddenLists_update_subset (Ω : Env) (i : Nat) (v : Value) :
    (Ω.update i v).hiddenLists ⊆ Ω.hiddenLists ∪ v.hiddenLists := by
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
  rcases Env.mem_bindings_update Ω i v p hp with hold | ⟨hv, -⟩
  · exact Finset.mem_union_left _ (Env.mem_hiddenLists.mpr ⟨p, hold, hηp⟩)
  · rw [hv] at hηp
    exact Finset.mem_union_right _ hηp

/-- An environment write of `new` lists at most the lists of `Ω` and of `new`. -/
theorem EnvWrite.hiddenLists_subset {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') : Ω'.hiddenLists ⊆ Ω.hiddenLists ∪ new.hiddenLists := by
  cases hw with
  | @base root out hlook hwrite hΩ =>
      subst hΩ
      intro η hη
      rcases Finset.mem_union.mp (Env.hiddenLists_update_subset Ω π.pos out hη) with h | h
      · exact Finset.mem_union_left _ h
      · rcases Finset.mem_union.mp (Write.hiddenLists_subset hwrite h) with h' | h'
        · exact Finset.mem_union_left _ (Env.hiddenLists_subset_of_lookup hlook h')
        · exact Finset.mem_union_right _ h'

/-- An environment write of a value whose lists are lists of `Ω` lists no new lifetime. -/
theorem EnvWrite.hiddenLists_subset_of {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hlists : new.hiddenLists ⊆ Ω.hiddenLists) :
    Ω'.hiddenLists ⊆ Ω.hiddenLists := fun _ hη =>
  (Finset.mem_union.mp (hw.hiddenLists_subset hη)).elim id (fun h => hlists h)

/-- `lists` of an environment extended by held operand values. -/
theorem Env.mem_hiddenLists_consAnonList {held : List Value} {Ω : Env} {η : Lifetime} :
    η ∈ (Env.consAnonList held Ω).hiddenLists ↔
      (∃ v ∈ held, η ∈ v.hiddenLists) ∨ η ∈ Ω.hiddenLists := by
  rw [Env.mem_hiddenLists, Env.mem_hiddenLists, Env.bindings_consAnonList]
  constructor
  · rintro ⟨p, hp, hη⟩
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      exact Or.inl ⟨v, hv, hη⟩
    · exact Or.inr ⟨p, hp, hη⟩
  · rintro (⟨v, hv, hη⟩ | ⟨p, hp, hη⟩)
    · exact ⟨(.anon, v), List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), hη⟩
    · exact ⟨p, List.mem_append_right _ hp, hη⟩

/-- Held operand values sit in the current frame. -/
theorem Env.outFrames_consAnonList (held : List Value) (Ω : Env) :
    (Env.consAnonList held Ω).outFrames = Ω.outFrames := by
  induction held with
  | nil => rfl
  | cons v vs ih => exact ih

/-! ### Transports of the framing rule -/

/-- **The framing rule transports across a write inside the current frame** that lists no
    new hidden lifetime. -/
theorem Env.OuterFramesViewFrozen.envWrite_of_lt {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesViewFrozen Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : π.pos < Ω.curFrame.bindings.length)
    (hlists : new.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ Ω' := by
  have hsub : Ω'.hiddenLists ⊆ Ω.hiddenLists := hwrite.hiddenLists_subset_of hlists
  cases hwrite with
  | base _ _ hΩ =>
      subst hΩ
      exact h.update_of_lt hlt hsub

/-- **The framing rule transports across an environment write** that lists no new hidden
    lifetime, as long as an outer named root is rewritten into a value that satisfies the
    rule again. -/
theorem Env.OuterFramesViewFrozen.envWrite {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesViewFrozen Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlists : new.hiddenLists ⊆ Ω.hiddenLists)
    (hnew : ∀ {root out : Value} (x : String), Ω.lookup π.pos = some root →
      Write root π.projs new out →
      (.named x, root) ∈ Ω.outFrames.bindings →
      root.toBC.lifetimes ⊆ Γ.frozen →
      root.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists) →
      out.toBC.lifetimes ⊆ Γ.frozen ∧
        out.InitsFrozen Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)) :
    Env.OuterFramesViewFrozen Γ Ω' := by
  have hsub : Ω'.hiddenLists ⊆ Ω.hiddenLists := hwrite.hiddenLists_subset_of hlists
  cases hwrite with
  | @base root out hlook hwr hΩ =>
      subst hΩ
      exact h.update hlook hsub (fun x hx hview hinits => hnew x hlook hwr hx hview hinits)

/-- **The framing rule of an environment with held values** only depends on the outer
    frames of the persistent base and on the lists of the held values and of the base. -/
theorem Env.OuterFramesViewFrozen.consAnonList {Γ : LftCtx} {held held' : List Value}
    {Ω Ω' : Env}
    (h : Env.OuterFramesViewFrozen Γ (Env.consAnonList held Ω))
    (hout : Ω'.outFrames = Ω.outFrames)
    (hlists : (Env.consAnonList held' Ω').hiddenLists ⊆
      (Env.consAnonList held Ω).hiddenLists) :
    Env.OuterFramesViewFrozen Γ (Env.consAnonList held' Ω') :=
  h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)
    (fun x v hmem => by
      rw [Env.outFrames_consAnonList, hout] at hmem
      rwa [Env.outFrames_consAnonList])

/-- Holding one more operand value whose lists are already lists of the environment keeps
    the first two conjuncts of the framing rule (`Env.OuterFramesViewFrozen.pushAnon`). -/
theorem Env.OuterFramesViewFrozen.consHeld {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.OuterFramesViewFrozen Γ (Env.consAnonList held Ω)) (v : Value)
    (hv : v.hiddenLists ⊆ (Env.consAnonList held Ω).hiddenLists) :
    Env.OuterFramesViewFrozen Γ (Env.consAnonList (v :: held) Ω) :=
  h.pushAnon v hv

/-- `Env.OuterFramesViewFrozen.consHeld` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.consHeld {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.OuterFramesInitsKept Γ (Env.consAnonList held Ω)) (v : Value)
    (hv : v.hiddenLists ⊆ (Env.consAnonList held Ω).hiddenLists) :
    Env.OuterFramesInitsKept Γ (Env.consAnonList (v :: held) Ω) :=
  h.pushAnon v hv

/-- A literal lists no hidden lifetime. -/
theorem Value.hiddenLists_lit_subset (q : Option (SymbolId × Bool)) (l : Literal)
    (S : Finset Lifetime) : (Value.lit q l).hiddenLists ⊆ S := by
  rw [Value.hiddenLists_leaf (Or.inl ⟨q, l, rfl⟩)]
  exact Finset.empty_subset _

/-- A bottom without content lists no hidden lifetime. -/
theorem Value.hiddenLists_botNone_subset (τ : BC.Value) (S : Finset Lifetime) :
    (Value.bot none τ).hiddenLists ⊆ S := by
  rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr ⟨τ, rfl⟩)))))))))]
  exact Finset.empty_subset _

/-- Replacing the held values by values whose lists are lists of the environment with the
    former held values lists no new hidden lifetime. -/
theorem Env.hiddenLists_consAnonList_mono {held held' : List Value} {Ω : Env}
    (h : ∀ v ∈ held', v.hiddenLists ⊆ (Env.consAnonList held Ω).hiddenLists) :
    (Env.consAnonList held' Ω).hiddenLists ⊆ (Env.consAnonList held Ω).hiddenLists := by
  intro η hη
  rcases Env.mem_hiddenLists_consAnonList.mp hη with ⟨v, hv, hηv⟩ | hηΩ
  · exact h v hv hηv
  · exact Env.mem_hiddenLists_consAnonList.mpr (Or.inr hηΩ)

/-- A held value is listed by the environment with its held values. -/
theorem Env.hiddenLists_held_subset {held : List Value} {Ω : Env} {v : Value}
    (hv : v ∈ held) : v.hiddenLists ⊆ (Env.consAnonList held Ω).hiddenLists :=
  fun _ hη => Env.mem_hiddenLists_consAnonList.mpr (Or.inl ⟨v, hv, hη⟩)

/-- The lists of a value read in `Ω` are lists of `Ω`. -/
theorem EnvRead.hiddenLists_subset {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v) :
    v.hiddenLists ⊆ Ω.hiddenLists := by
  cases h with
  | base hl hr => exact hr.hiddenLists_subset.trans (Env.hiddenLists_subset_of_lookup hl)

/-- Lists of an environment written in its current frame and then extended by a held
    value whose lists were lists of the original environment. -/
theorem Env.hiddenLists_writeHold {E E' : Env} {π : Path} {nv v : Value}
    (hwr : EnvWrite E π nv E') (hnv : nv.hiddenLists ⊆ E.hiddenLists)
    (hv : v.hiddenLists ⊆ E.hiddenLists) :
    (E'.pushAnon v).hiddenLists ⊆ E.hiddenLists := by
  intro η hη
  obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
  rw [Env.bindings_pushAnon] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hv hηp
  · exact hwr.hiddenLists_subset_of hnv (Env.mem_hiddenLists.mpr ⟨p, hp, hηp⟩)

/-- The outer frames of an environment written in its current frame and then extended by
    a held value are those of the original environment. -/
theorem Env.outFrames_writeHold {E E' : Env} {π : Path} {nv v : Value}
    (hwr : EnvWrite E π nv E') (hlt : π.pos < E.curFrame.bindings.length) :
    (E'.pushAnon v).outFrames.bindings = E.outFrames.bindings := by
  cases hwr with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.outFrames_bindings_update_of_lt E _ _ hlt

/-- **The framing rule transports across a move out of the current frame**: a write in the
    current frame followed by holding the moved value, both listing only lists of the
    original environment. -/
theorem Env.OuterFramesViewFrozen.writeHold {Γ : LftCtx} {E E' : Env} {π : Path}
    {nv v : Value} (h : Env.OuterFramesViewFrozen Γ E) (hwr : EnvWrite E π nv E')
    (hlt : π.pos < E.curFrame.bindings.length) (hnv : nv.hiddenLists ⊆ E.hiddenLists)
    (hv : v.hiddenLists ⊆ E.hiddenLists) :
    Env.OuterFramesViewFrozen Γ (E'.pushAnon v) :=
  h.of_subset (subset_refl _)
    (Finset.sdiff_subset_sdiff (subset_refl _) (Env.hiddenLists_writeHold hwr hnv hv))
    (fun x w hm => by rwa [Env.outFrames_writeHold hwr hlt] at hm)

/-- `Env.OuterFramesViewFrozen.writeHold` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.writeHold {Γ : LftCtx} {E E' : Env} {π : Path}
    {nv v : Value} (h : Env.OuterFramesInitsKept Γ E) (hwr : EnvWrite E π nv E')
    (hlt : π.pos < E.curFrame.bindings.length) (hnv : nv.hiddenLists ⊆ E.hiddenLists)
    (hv : v.hiddenLists ⊆ E.hiddenLists) :
    Env.OuterFramesInitsKept Γ (E'.pushAnon v) :=
  h.of_subset (subset_refl _)
    (Finset.sdiff_subset_sdiff (subset_refl _) (Env.hiddenLists_writeHold hwr hnv hv))
    (fun x w hm => by rwa [Env.outFrames_writeHold hwr hlt] at hm)

/-! ### Inversion of `inits_frozen` (leaf clauses) -/

theorem Value.InitsFrozen.shrBorrow_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (h : Value.InitsFrozen Γ X (.shrBorrow ℓ α₀ τ₀ α τ)) : α = none ∨ α₀ ∈ Γ.frozen := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.virtualMutLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime}
    {α₀ α : Lifetime} {v₀ : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Value.InitsFrozen Γ X (.virtualMutLoan α₀ α v₀ τ_f τs)) : α₀ ∈ Γ.frozen := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsFrozen.resBorrow_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {res : Bool}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Value} {τs : List BC.Value} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f : BC.Value}
    (h : Value.InitsFrozen Γ X (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    α₀ ∈ Γ.frozen ∧ β₀ ∈ Γ.frozen := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα, hβ⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact ⟨hα, hβ⟩

theorem Value.InitsFrozen.cyclicResLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (h : Value.InitsFrozen Γ X (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)) :
    β₀ ∈ Γ.frozen := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩, h⟩
  exact h

end BorrowCheck.LLBCA

end
