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

end BorrowCheck.LLBCA

end
