/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.Held — held-value stack infrastructure.

  Operand evaluation for tuples holds already-evaluated components as anonymous bindings while the
  next operand runs (see `EvalOp.pair`). This file threads a *held prefix* `held : List Value`
  through the operand simulation: the simulated environment is `Env.consAnonList held Ω_base`,
  where the held values are exempt from droppability. Position and lookup shift lemmas here lift
  place-access and write machinery from the base to the full held-prefixed environment.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.MutablePaths

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.HiddenCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Position/lookup shifts for a held prefix -/

private theorem findVarPos_consAnon (v : Value) (Ω : Env) (x : String) :
    (Env.consAnon v Ω).findVarPos x = (Ω.findVarPos x).map (· + 1) := by
  simp only [Env.findVarPos, Env.curFrame_consAnon, Env.bindings_consAnon,
    List.findIdx?_cons]
  have : ((.anon : Binder) == BC.Binder.named x) = false := by simp
  rw [this]; simp

private theorem findVarPos_consAnonList (held : List Value) (Ω : Env) (x : String) {i : Nat}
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
theorem mem_consAnonList_of_mem {held : List Value} {Ω : Env} {p : Binder × Value}
    (h : p ∈ Ω.bindings) : p ∈ (Env.consAnonList held Ω).bindings := by
  induction held with
  | nil => simpa using h
  | cons v vs ih =>
      simp only [Env.consAnonList_cons, Env.bindings_consAnon, List.mem_cons]
      exact Or.inr ih

/-- Reading the held-prefixed environment at a shifted position is reading the base. -/
private theorem consAnonList_envRead_add {held : List Value} {Ω : Env} {i : Nat} {projs : PathElems}
    {r : Value} :
    EnvRead (Env.consAnonList held Ω) ⟨held.length + i, projs⟩ r ↔ EnvRead Ω ⟨i, projs⟩ r := by
  induction held with
  | nil => simp
  | cons v vs ih =>
      simp only [Env.consAnonList_cons, List.length_cons]
      have hrw : vs.length + 1 + i = (vs.length + i) + 1 := by omega
      rw [hrw, consAnon_envRead_succ, ih]

/-! ### `.mut` place-access simulation under a held prefix -/

/-- Shift a place evaluation from the base environment into the held-prefixed
    one.

    This is a genuine environment map rather than a re-basing to an arbitrary
    environment and position: `PlaceProj-CyclicMutableLoan` reads the
    environment, so a `.mut` place evaluation is not environment-independent.
    The map is all the only caller needs. -/
private theorem PlaceEval.consAnonListShift {Γ : LftCtx} {Ω : Env} {held : List Value}
    {v v' : Value} {P : BC.Projs} {π π' : Path} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ (Env.consAnonList held Ω)
      ⟨held.length + π.pos, π.projs⟩ v P k v'
      ⟨held.length + π'.pos, π'.projs⟩ :=
  h.mapEnv (fun ρ => ⟨held.length + ρ.pos, ρ.projs⟩)
    (fun _ _ => rfl)
    (fun hread => consAnonList_envRead_add.mpr hread)
    (fun hread => consAnonList_envRead_add.mpr hread)
    (fun hread => consAnonList_envRead_add.mpr hread)

/-- Lift a `.mut` place from the base to the held-prefixed environment (position shifts by the
    held length). -/
theorem place_mut_lift {Ω_base : Env} {held : List Value} {p : BC.Place} {v : Value} {i : Nat}
    {Pi : PathElems} {Γ : LftCtx} (h : Place Γ Ω_base p .mut v ⟨i, Pi⟩) :
    Place Γ (Env.consAnonList held Ω_base) p .mut v ⟨held.length + i, Pi⟩ := by
  cases h with
  | base hfind hlook hpe =>
      have hpe' := (hpe.consAnonListShift (held := held)).changeCtx_of_ne_deref
        (Γ' := Env.hctx Γ (Env.consAnonList held Ω_base)) (fun _ h => by cases h)
      exact Place.base (findVarPos_consAnonList held Ω_base p.var hfind)
        ((lookup_consAnonList held Ω_base _).trans hlook)
        (by simpa using hpe')

/-- The folded-ADT side condition survives the shift by a held prefix. -/
theorem Env.UnfoldedPath.consAnonList {Ω : Env} {held : List Value}
    {i : Nat} {Pi : PathElems}
    (h : Env.UnfoldedPath Ω ⟨i, Pi⟩) :
    Env.UnfoldedPath (Env.consAnonList held Ω) ⟨held.length + i, Pi⟩ := by
  intro root hroot
  exact h root ((lookup_consAnonList held Ω i).symm.trans hroot)

theorem Env.MutablePath.consAnonList {Ω : Env} {held : List Value}
    {i : Nat} {Pi : PathElems} {v : Value}
    (h : Env.MutablePath Ω ⟨i, Pi⟩ v) :
    Env.MutablePath (Env.consAnonList held Ω) ⟨held.length + i, Pi⟩ v := by
  intro root hroot
  exact h root ((lookup_consAnonList held Ω i).symm.trans hroot)

/-! ### Writes under a held prefix -/

/-- Updating `consAnon w Ω` at a successor position updates only the tail. -/
theorem update_consAnon (w : Value) (Ω : Env) (i : Nat) (v : Value) :
    (Env.consAnon w Ω).update (i + 1) v = Env.consAnon w (Ω.update i v) := by
  unfold Env.consAnon Env.update
  simp [Env.updateElems]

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

@[simp] theorem Env.toBC_pushAnon
    (Ω : Env) (v : Value) :
    (Ω.pushAnon v).toBC = Ω.toBC := by
  rfl

theorem EnvWrite.consAnonList {Ω Ω' : Env}
    {held : List Value} {i : Nat}
    {Pi : PathElems} {v : Value}
    (h : EnvWrite Ω ⟨i, Pi⟩ v Ω') :
    EnvWrite (Env.consAnonList held Ω)
      ⟨held.length + i, Pi⟩ v
      (Env.consAnonList held Ω') := by
  cases h with
  | base hlook hwrite hΩ =>
      subst hΩ
      exact EnvWrite.base
        ((lookup_consAnonList held Ω i).trans hlook)
        hwrite
        (update_consAnonList held Ω i _).symm

/-- The held values carry no hidden, unprotected (`Env.prot`) initial lifetime that BC would see
    once they are written into a named binding: `hidden_pinned` for the held prefix. Proof-side:
    the operand and rvalue simulations output it for their results, which `hidden_pinned` does not
    cover. -/
def Env.HeldPinned (Γ : BC.LftCtx) (held : List Value) (Ω : Env) : Prop :=
  ∀ v ∈ held, ∀ a ∈ v.initLfts, a ∈ (Env.consAnonList held Ω).hidden →
    a ∈ Env.prot Γ (Env.consAnonList held Ω)

/-- Clause 2 of `Env.HeldPinned` (design v16 §6.5, P33, lemma HELD): every unpinned mutable
    borrow of a held value, at a position that is pinnable for its initial lifetime `α₀` once the
    value is named, has `α₀` protected when it is hidden. The held counterpart of
    `Env.HiddenPinned2` (L7.2). Proof-side. -/
def Env.HeldPinned2 (Γ : BC.LftCtx) (held : List Value) (Ω : Env) : Prop :=
  ∀ v ∈ held, ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    v.PinnableAlong (fun η => η = α₀ ∨ η ∈ (Env.consAnonList held Ω).chain α₀) P →
    α₀ ∈ (Env.consAnonList held Ω).hidden → α₀ ∈ Env.prot Γ (Env.consAnonList held Ω)

/-- Stage-7 alias of `Env.HeldPinned2` (flipped at S7d). -/
@[reducible] def Env.HeldPinned2W (Γ : BC.LftCtx) (held : List Value) (Ω : Env) : Prop :=
  Env.HeldPinned2 Γ held Ω

/-- Producers state P33 on its real body (`Env.HeldPinned2`). -/
theorem Env.HeldPinned2W.ofReal {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.HeldPinned2 Γ held Ω) : Env.HeldPinned2W Γ held Ω :=
  h

end BorrowCheck.LLBCA

end
