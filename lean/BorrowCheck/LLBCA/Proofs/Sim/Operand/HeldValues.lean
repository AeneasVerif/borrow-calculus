/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldValues — held-value stack infrastructure.

  Operand evaluation for tuples holds already-evaluated components as anonymous bindings while the
  next operand runs (see `EvalOp.pair`). This file threads a *held prefix* `held : List Value`
  through the operand simulation: the simulated environment is `Env.consAnonList held Ω_base`,
  where the held values are exempt from droppability but the *base* `Ω_base` satisfies the full
  `EnvSubtype`. Position/lookup shift lemmas here lift the place-access and write machinery from the
  base to the full (held-prefixed) environment.
-/
import BorrowCheck.LLBCA.Proofs.Sim.MoveInfra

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
theorem placeEval_mut_posShift {Ω Ω' : Env} {v v' : Value} {P : BC.Projs} {π π' : Path}
    {k : Capa} (h : PlaceEval Ω π v P k v' π') (hk : k = .mut) (q : Nat) :
    PlaceEval Ω' ⟨q, π.projs⟩ v P k v' ⟨q, π'.projs⟩ := by
  induction h with
  | base hP hv => exact PlaceEval.base hP hv
  | derefBox hv hP _ ih => exact PlaceEval.derefBox hv hP (ih hk)
  | derefMutBorrow hv hP _ ih => exact PlaceEval.derefMutBorrow hv hP (ih hk)
  | derefShrBorrow _ _ _ _ _ => simp at hk
  | enterSharedLoan _ hkne _ _ => exact absurd hk hkne
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hk)
  | fieldFst hv hP _ ih => exact PlaceEval.fieldFst hv hP (ih hk)
  | fieldSnd hv hP _ ih => exact PlaceEval.fieldSnd hv hP (ih hk)

/-- Lift a `.mut` place from the base to the held-prefixed environment (position shifts by the
    held length). -/
theorem place_mut_lift {Ω_base : Env} {held : List Value} {p : BC.Place} {v : Value} {i : Nat}
    {Pi : PathElems} (h : Place Ω_base p .mut v ⟨i, Pi⟩) :
    Place (Env.consAnonList held Ω_base) p .mut v ⟨held.length + i, Pi⟩ := by
  cases h with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hπ, _⟩ := placeEval_mut_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hi0, hPi'⟩ := hπ; subst hi0; subst hPi'
      refine Place.base (findVarPos_consAnonList held Ω_base p.var hfind)
        ((lookup_consAnonList held Ω_base _).trans hlook) ?_
      simpa using placeEval_mut_posShift (Ω' := Env.consAnonList held Ω_base) hpe rfl (held.length + _)

/-- **Place-access simulation for `.mut`, under a held prefix.** The place is resolved in the base
    (`EnvSubtype Ω_base Ω_r`), producing a *base* place; its all-liveness comes from the
    well-formedness of the full (held-prefixed) environment. -/
theorem access_sim_mut_held {Γ : LftCtx} {Ω_base : Env} {Ω_r : BC.Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : PathElems} {held : List Value}
    (hwf : Env.WellFormed Γ (Env.consAnonList held Ω_base)) (hsub : EnvSubtype Γ Ω_base Ω_r)
    (hbc : BC.EnvAccess Ω_r p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l, Place Ω_base p .mut v ⟨i_l, Pi⟩ ∧ HasType Γ v τ ∧ Value.AllLive Γ v := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath; subst hPi
      obtain ⟨i_base, v_bind, hf_base, hl_base, hty⟩ := bindingsSubtype_resolve hsub hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_base
      have hmem : pr ∈ (Env.consAnonList held Ω_base).bindings :=
        mem_consAnonList_of_mem (List.mem_of_getElem? hpr)
      have hal : Value.AllLive Γ v_bind := hpr2 ▸ hwf.allLive pr hmem
      obtain ⟨v', hpe, hty', hal'⟩ :=
        placeEval_sim_mut (Ω_l := Ω_base) hwf.lftWf hacc rfl v_bind ⟨i_base, []⟩ hty hal
      exact ⟨v', i_base, Place.base hf_base hl_base (by simpa using hpe), hty', hal'⟩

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
