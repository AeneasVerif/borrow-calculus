module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Basic

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Variable lookup through the environment relation -/

theorem findVarPos_cons_self (Ω : LLBC.Env) (x : String) (v : LLBC.Value) :
    (Ω.cons (.named x) v).findVarPos x = some 0 := by
  simp [LLBC.Env.findVarPos, LLBC.Env.curFrame, LLBC.Env.cons, List.findIdx?_cons]

theorem findVarPos_cons_of_ne (Ω : LLBC.Env) (x : String) (b : LLBC.Binder)
    (v : LLBC.Value) (hb : b ≠ .named x) :
    (Ω.cons b v).findVarPos x = (Ω.findVarPos x).map (· + 1) := by
  simp [LLBC.Env.findVarPos, LLBC.Env.curFrame, LLBC.Env.cons, List.findIdx?_cons, hb]

theorem findVarPos_pushFrame (Ω : LLBC.Env) (x : String) :
    Ω.pushFrame.findVarPos x = none := by
  simp [LLBC.Env.findVarPos, LLBC.Env.curFrame, LLBC.Env.pushFrame]

theorem findVarPos_empty (x : String) : LLBC.Env.empty.findVarPos x = none := by
  simp [LLBC.Env.findVarPos, LLBC.Env.curFrame, LLBC.Env.empty]

theorem lookup_cons_zero (Ω : LLBC.Env) (b : LLBC.Binder) (v : LLBC.Value) :
    (Ω.cons b v).lookup 0 = some v := by
  simp [LLBC.Env.lookup, LLBC.Env.cons]

theorem lookup_cons_succ (Ω : LLBC.Env) (b : LLBC.Binder) (v : LLBC.Value) (i : Nat) :
    (Ω.cons b v).lookup (i + 1) = Ω.lookup i := by
  simp [LLBC.Env.lookup, LLBC.Env.cons]

variable {D : BC.DeclCtx} {H : Heap} {Ω : LLBC.Env} {σ : IdSubst}

/-- A variable of the current LLBC frame is matched by the same variable of
    the current PL frame, with related contents. -/
theorem EnvRel.lookupVar {m : Nat} {Ω_l : Env} {Ω_r : LLBC.Env}
    (h : EnvRel D H Ω σ m Ω_l Ω_r) (hm : 0 < m) {x : String} {i : Nat}
    {v_r : LLBC.Value} (hpos : Ω_r.findVarPos x = some i)
    (hlook : Ω_r.lookup i = some v_r) :
    ∃ id_block v_l, Ω_l.lookup x = some id_block ∧ HeapRead H ⟨id_block, []⟩ v_l ∧
      Rel D H Ω σ m ⟨id_block, []⟩ v_l v_r := by
  induction h generalizing i v_r with
  | envZero hm0 =>
      subst hm0
      exact absurd hm (Nat.lt_irrefl 0)
  | empty _ _ hr =>
      subst hr
      rw [findVarPos_empty] at hpos
      cases hpos
  | frame _ _ hr _ _ =>
      subst hr
      rw [findVarPos_pushFrame] at hpos
      cases hpos
  | @binder m' n Ω_l Ω'_l Ω_r Ω'_r y id_block v_l v_r' hm' hl hr hread hrel _ ih =>
      subst hl hr hm'
      by_cases hxy : x = y
      · subst hxy
        rw [findVarPos_cons_self] at hpos
        cases hpos
        rw [lookup_cons_zero] at hlook
        cases hlook
        exact ⟨id_block, v_l, by simp [Env.lookup], hread, hrel⟩
      · have hb : BC.Binder.named y ≠ .named x := by
          intro he
          injection he with he
          exact hxy he.symm
        rw [findVarPos_cons_of_ne _ _ _ _ hb] at hpos
        obtain ⟨j, hj, hij⟩ := Option.map_eq_some_iff.mp hpos
        subst hij
        rw [lookup_cons_succ] at hlook
        obtain ⟨id_block', v_l', hlk, hread', hrel'⟩ := ih (Nat.succ_pos n) hj hlook
        exact ⟨id_block', v_l', by simp [Env.lookup, hxy, hlk], hread', hrel'⟩
  | @anon m' n Ω_l Ω_r Ω'_r v_r' hm' hr _ ih =>
      subst hr hm'
      have hb : BC.Binder.anon ≠ .named x := by
        intro he
        cases he
      rw [findVarPos_cons_of_ne _ _ _ _ hb] at hpos
      obtain ⟨j, hj, hij⟩ := Option.map_eq_some_iff.mp hpos
      subst hij
      rw [lookup_cons_succ] at hlook
      exact ih (Nat.succ_pos n) hj hlook

end BorrowCheck.PL.Sim

end
