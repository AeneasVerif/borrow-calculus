/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.Held — held-value stack infrastructure.

  Operand evaluation for tuples holds already-evaluated components as anonymous bindings while the
  next operand runs (see `EvalOp.pair`). This file threads a *held prefix* `held : List Value`
  through the operand simulation: the simulated environment is `Env.consAnonList held Ω_base`,
  where the held values are exempt from droppability. Position and lookup shift lemmas here lift
  place-access and write machinery from the base to the full held-prefixed environment.
-/
import BorrowCheck.LLBCA.Proofs.Sim.Place

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

/-! ### Position/lookup shifts for a held prefix -/

theorem findVarPos_consAnon (v : Value) (Ω : Env) (x : String) :
    (Env.consAnon v Ω).findVarPos x = (Ω.findVarPos x).map (· + 1) := by
  simp only [Env.findVarPos, Env.consAnon, List.findIdx?_cons]
  have : ((⟨.anon, .bot (.lit .bool)⟩ : TypedBinder).binder == BC.Binder.named x) = false := by simp
  rw [this]; simp

theorem findVarPos_consAnonList (held : List Value) (Ω : Env) (x : String) {i : Nat}
    (h : Ω.findVarPos x = some i) :
    (Env.consAnonList held Ω).findVarPos x = some (held.length + i) := by
  induction held with
  | nil => simpa using h
  | cons v vs ih =>
      rw [Env.consAnonList_cons, findVarPos_consAnon, ih]
      simp only [Option.map_some, List.length_cons]
      congr 1; omega

theorem lookup_consAnonList (held : List Value) (Ω : Env) (i : Nat) :
    (Env.consAnonList held Ω).lookup (held.length + i) = Ω.lookup i := by
  induction held with
  | nil => simp
  | cons v vs ih =>
      simp only [Env.consAnonList_cons, List.length_cons]
      have : vs.length + 1 + i = (vs.length + i) + 1 := by omega
      rw [this, consAnon_lookup_succ, ih]

theorem consAnonList_append (xs ys : List Value) (Ω : Env) :
    Env.consAnonList (xs ++ ys) Ω =
      Env.consAnonList xs (Env.consAnonList ys Ω) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, Env.consAnonList_cons, ih]

/-- A base binding is a binding of the held-prefixed environment. -/
theorem mem_consAnonList_of_mem {held : List Value} {Ω : Env} {p : TypedBinder × Value}
    (h : p ∈ Ω.bindings) : p ∈ (Env.consAnonList held Ω).bindings := by
  induction held with
  | nil => simpa using h
  | cons v vs ih => simp only [Env.consAnonList_cons, Env.consAnon, List.mem_cons]; exact Or.inr ih

/-- Reading the held-prefixed environment at a shifted position is reading the base. -/
theorem consAnonList_envRead_add {held : List Value} {Ω : Env} {i : Nat} {projs : PathElems}
    {r : Value} :
    EnvRead (Env.consAnonList held Ω) ⟨held.length + i, projs⟩ r ↔ EnvRead Ω ⟨i, projs⟩ r := by
  induction held with
  | nil => simp
  | cons v vs ih =>
      simp only [Env.consAnonList_cons, List.length_cons]
      have hrw : vs.length + 1 + i = (vs.length + i) + 1 := by omega
      rw [hrw, consAnon_envRead_succ, ih]

/-! ### `.mut` place-access simulation under a held prefix -/

/-- `.mut` place evaluation is independent of the environment and the starting position (it never
    jumps), so it can be re-based to any environment and position. -/
theorem placeEval_mut_posShift {Γ : LftCtx} {Ω Ω' : Env} {v v' : Value}
    {P : BC.Projs} {π π' : Path} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') (hk : k = .mut) (q : Nat) :
    PlaceEval Γ Ω' ⟨q, π.projs⟩ v P k v' ⟨q, π'.projs⟩ := by
  induction h with
  | base hP hv => exact PlaceEval.base hP hv
  | derefBox hv hP _ ih => exact PlaceEval.derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hallow _ ih =>
      exact PlaceEval.derefMutBorrow hv hP (Or.inl hk) (ih hk)
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      rw [hk] at hkcap
      cases hkcap
  | derefShrBorrow _ _ _ hallow _ _ =>
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterDeadMutBorrow _ hallow _ _ =>
      subst hk
      rcases hallow with h | ⟨β, h⟩
      · cases h
      · cases h
  | enterDeadShrBorrow _ hallow _ _ =>
      subst hk
      rcases hallow with h | ⟨β, h⟩
      · cases h
      · cases h
  | enterSharedLoan _ hkne _ _ => exact absurd hk hkne
  | enterVirtualMutLoan _ hallow _ _ =>
      subst hk
      rcases hallow with h | ⟨β, h⟩
      · cases h
      · cases h
  | enterFakeMutLoan hv _ ih =>
      exact PlaceEval.enterFakeMutLoan hv (ih hk)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hk)
  | fieldTuple hv hlookup hP _ ih =>
      exact PlaceEval.fieldTuple hv hlookup hP (ih hk)

  | fieldAdt hv hlookup hP _ ih =>
      exact PlaceEval.fieldAdt hv hlookup hP (ih hk)

/-- Lift a `.mut` place from the base to the held-prefixed environment (position shifts by the
    held length). -/
theorem place_mut_lift {Ω_base : Env} {held : List Value} {p : BC.Place} {v : Value} {i : Nat}
    {Pi : PathElems} {Γ : LftCtx} (h : Place Γ Ω_base p .mut v ⟨i, Pi⟩) :
    Place Γ (Env.consAnonList held Ω_base) p .mut v ⟨held.length + i, Pi⟩ := by
  cases h with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hπ, _⟩ := placeEval_mut_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hi0, hPi'⟩ := hπ; subst hi0; subst hPi'
      refine Place.base (findVarPos_consAnonList held Ω_base p.var hfind)
        ((lookup_consAnonList held Ω_base _).trans hlook) ?_
      simpa using placeEval_mut_posShift (Ω' := Env.consAnonList held Ω_base) hpe rfl (held.length + _)

/-- The folded-ADT side condition survives the shift by a held prefix. -/
theorem Env.UnfoldedPath.consAnonList {Ω : Env} {held : List Value}
    {i : Nat} {Pi : PathElems}
    (h : Env.UnfoldedPath Ω ⟨i, Pi⟩) :
    Env.UnfoldedPath (Env.consAnonList held Ω) ⟨held.length + i, Pi⟩ := by
  intro root hroot
  exact h root ((lookup_consAnonList held Ω i).symm.trans hroot)

/-! ### Writes under a held prefix -/

/-- Updating `consAnon w Ω` at a successor position updates only the tail. -/
theorem update_consAnon (w : Value) (Ω : Env) (i : Nat) (v : Value) :
    (Env.consAnon w Ω).update (i + 1) v = Env.consAnon w (Ω.update i v) := by
  unfold Env.consAnon Env.update
  simp only [List.getElem?_cons_succ]
  cases Ω.bindings[i]? with
  | none => rfl
  | some bt => simp

/-- Updating the held-prefixed environment at a shifted position updates only the base. -/
theorem update_consAnonList (held : List Value) (Ω : Env) (i : Nat) (v : Value) :
    (Env.consAnonList held Ω).update (held.length + i) v = Env.consAnonList held (Ω.update i v) := by
  induction held with
  | nil => simp
  | cons w vs ih =>
      simp only [Env.consAnonList_cons, List.length_cons]
      have hrw : vs.length + 1 + i = (vs.length + i) + 1 := by omega
      rw [hrw, update_consAnon, ih]

/-- A write to the held-prefixed environment at a shifted position is a base write (the held
    prefix is preserved). -/
theorem envWrite_consAnonList_inv {Ω_base Ω_out : Env} {held : List Value} {i : Nat}
    {Pi : PathElems} {nv : Value}
    (hw : EnvWrite (Env.consAnonList held Ω_base) ⟨held.length + i, Pi⟩ nv Ω_out) :
    ∃ Ω_base', Ω_out = Env.consAnonList held Ω_base' ∧
               EnvWrite Ω_base ⟨i, Pi⟩ nv Ω_base' := by
  cases hw with
  | @base v_old v' hl hwrite hout =>
      refine ⟨Ω_base.update i v', ?_, EnvWrite.base ?_ hwrite rfl⟩
      · rw [hout]; exact update_consAnonList held Ω_base i v'
      · exact (lookup_consAnonList held Ω_base i).symm.trans hl

end BorrowCheck.LLBCA
