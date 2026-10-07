module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Free

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Place correspondence with storage locations

`Place.sim` strengthened: the PL path of the place is the `Loc` of the LLBC path. -/

variable {D : BC.DeclCtx} {Ω : LLBC.Env} {σ : IdSubst}

theorem PlaceEval.simLoc {Ω_l : Env} {S : State} (hinv : EnvInv D Ω)
    {ρ ρ' : LLBC.Path} {v w : LLBC.Value} {P : BC.Projs} {k : LLBC.Capa}
    (h : LLBC.PlaceEval Ω ρ v P k w ρ') {π : Path} {v_l : Value}
    (hrel : ∀ n, Rel D S.heap Ω σ n π v_l v) (hread₀ : LLBC.EnvRead Ω ρ v)
    (hloc₀ : Loc Ω_l Ω σ ρ π) :
    ∃ w_l π', PlaceEval D S π v_l P w_l π' ∧ (∀ n, Rel D S.heap Ω σ n π' w_l w) ∧
      Loc Ω_l Ω σ ρ' π' := by
  induction h generalizing π v_l with
  | base hP hw hπ =>
      subst hP hw hπ
      exact ⟨v_l, π, PlaceEval.base rfl rfl rfl, hrel, hloc₀⟩
  | @derefBox π_r π'_r v w v₀ id_box P Q k hv hP _ ih =>
      subst hv hP
      obtain ⟨id_block, τ, v_t, hl, hσ, hread, _⟩ := (hrel 1).box_inv
      subst hl
      have hall : ∀ n, Rel D S.heap Ω σ n ⟨id_block, []⟩ v_t v₀ := by
        intro n
        obtain ⟨id_block', τ', v_t', hl', _, hread', hrel'⟩ := (hrel (n + 1)).box_inv
        cases hl'
        cases HeapRead.deterministic hread hread'
        exact hrel'
      obtain ⟨τ_r, hτ, hptr⟩ := (hrel 1).layoutCompat.ptr_box
      have hcompat := (hall 1).compatible_of_layout hτ
      obtain ⟨w_l, π', hpl, hw, hlc⟩ := ih hall
        (hread₀.append (.derefBox rfl rfl (.base rfl rfl))) (.box hread₀ hσ rfl rfl)
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw, hlc⟩
  | @derefMutBorrow π_r π'_r v w v₀ ℓ P Q k hv hP _ ih =>
      subst hv hP
      obtain ⟨π_b, τ, v_t, hl, hσ, hread, _⟩ := (hrel 1).mutBorrow_inv
      subst hl
      have hall : ∀ n, Rel D S.heap Ω σ n π_b v_t v₀ := by
        intro n
        obtain ⟨π_b', τ', v_t', hl', _, hread', hrel'⟩ := (hrel (n + 1)).mutBorrow_inv
        cases hl'
        cases HeapRead.deterministic hread hread'
        exact hrel'
      obtain ⟨τ_r, hτ, hptr⟩ := (hrel 1).layoutCompat.ptr_mutBorrow
      have hcompat := (hall 1).compatible_of_layout hτ
      obtain ⟨w_l, π', hpl, hw, hlc⟩ := ih hall
        (hread₀.append (.mutBorrow rfl rfl (.base rfl rfl))) (.mutBorrow hread₀ hσ rfl)
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw, hlc⟩
  | @derefShrBorrow π_r π_s π'_r v v_s w ℓ τ_r P Q k hv hP _ hloan _ ih =>
      subst hv hP
      obtain ⟨π_b, τ, hl, hσ, htarget⟩ := (hrel 1).shrBorrow_inv
      subst hl
      obtain ⟨v_t, hread, hcompat, _⟩ := (htarget _ _ hloan).elim
      have hall : ∀ n, Rel D S.heap Ω σ n π_b v_t v_s := by
        intro n
        obtain ⟨π_b', τ', hl', _, htarget'⟩ := (hrel (n + 1)).shrBorrow_inv
        cases hl'
        obtain ⟨v_t', hread', _, hrel'⟩ := (htarget' _ _ hloan).elim
        cases HeapRead.deterministic hread hread'
        exact hrel'
      have hptr := (hrel 1).layoutCompat.ptr_shrBorrow
      obtain ⟨w_l, π', hpl, hw, hlc⟩ := ih hall
        (hloan.append (.shrLoan rfl rfl (.base rfl rfl)))
        (.transparentLoan (.loan hloan rfl hσ) hloan (.inl ⟨_, _, rfl⟩) rfl)
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw, hlc⟩
  | enterSharedLoan hv _ _ ih =>
      subst hv
      refine ih (fun n => ?_) (hread₀.append (.shrLoan rfl rfl (.base rfl rfl)))
        (.transparentLoan hloc₀ hread₀ (.inl ⟨_, _, rfl⟩) rfl)
      cases n with
      | zero => exact Rel.zero rfl
      | succ n => exact ((hrel (n + 1)).shrLoan_inv).2
  | @cyclicMutLoan π_r π_b π'_r v v_c w ℓ τ_l τ_b P k hv hborrow _ ih =>
      subst hv
      have hall : ∀ n, Rel D S.heap Ω σ n π v_l v_c := by
        intro n
        obtain ⟨ρ_b, τ_b', v_r, _, hborrow', hrel'⟩ := (hrel (n + 1)).cyclicMutLoan_inv
        have hρ := hinv.exclusiveUnique _ _ _ _ ℓ hborrow' hborrow rfl rfl
        subst hρ
        cases LLBC.EnvRead.deterministic hborrow' hborrow
        exact hrel'
      obtain ⟨_, _, _, hσ, _⟩ := (hrel 1).cyclicMutLoan_inv
      exact ih hall (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
        (.cyclicMutBorrow hborrow hσ rfl)
  | @cyclicResBorrow π_r π_l π'_r v v_c w ℓ τ τ_f P Q k hv hP hloan _ ih =>
      subst hv hP
      obtain ⟨π_b, τ_l, τ_f', v_t, v_r, ρ_l, hl, hσ, hloan', hread, hcompat, _⟩ :=
        (hrel 1).cyclicResBorrow_inv
      subst hl
      have hρ := hinv.loanUnique _ _ _ _ ℓ hloan' hloan rfl rfl
      subst hρ
      cases LLBC.EnvRead.deterministic hloan' hloan
      have hall : ∀ n, Rel D S.heap Ω σ n π_b v_t v_c := by
        intro n
        obtain ⟨π_b', τ_l', τ_f'', v_t', v_r', ρ_l', hl', _, hloan'', hread', _, hrel'⟩ :=
          (hrel (n + 1)).cyclicResBorrow_inv
        cases hl'
        cases HeapRead.deterministic hread hread'
        have hρ' := hinv.loanUnique _ _ _ _ ℓ hloan'' hloan rfl rfl
        subst hρ'
        cases LLBC.EnvRead.deterministic hloan'' hloan
        exact hrel'
      have hptr := (hrel 1).layoutCompat.ptr_cyclicResBorrow
      obtain ⟨w_l, π', hpl, hw, hlc⟩ := ih hall
        (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        (.transparentLoan (.loan hloan rfl hσ) hloan (.inr (.inr ⟨_, _, _, rfl⟩)) rfl)
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw, hlc⟩
  | enterReservedLoan hv _ ih =>
      subst hv
      refine ih (fun n => ?_) (hread₀.append (.resLoan rfl rfl (.base rfl rfl)))
        (.transparentLoan hloc₀ hread₀ (.inr (.inl ⟨_, _, _, rfl⟩)) rfl)
      cases n with
      | zero => exact Rel.zero rfl
      | succ n => exact ((hrel (n + 1)).resLoan_inv).2
  | @fieldTuple π_r π'_r v w v_f vs f P Q k hv hf hP _ ih =>
      subst hv hP
      obtain ⟨vs_l, hl, hlen, _⟩ := (hrel 1).tuple_inv
      subst hl
      have hf' : f < vs.length := (List.getElem?_eq_some_iff.mp hf).1
      have hfl : f < vs_l.length := hlen ▸ hf'
      have hall : ∀ n, Rel D S.heap Ω σ n (π ++ [PathElem.field f]) vs_l[f] v_f := by
        intro n
        cases n with
        | zero => exact Rel.zero rfl
        | succ n =>
            obtain ⟨vs_l', hl', hlen', hrel'⟩ := (hrel (n + 1)).tuple_inv
            cases hl'
            have hvf : vs[f] = v_f := (List.getElem?_eq_some_iff.mp hf).2
            have := hrel' f hfl
            rw [hvf] at this
            exact this
      have hrd : LLBC.Read (.tuple vs) [.field f] v_f := .fieldTuple rfl hf rfl (.base rfl rfl)
      obtain ⟨w_l, π', hpl, hw, hlc⟩ := ih hall (hread₀.append hrd)
        (.field hloc₀ hread₀ (.inl ⟨vs, rfl, hf'⟩) rfl rfl)
      exact ⟨w_l, π', PlaceEval.fieldTuple rfl (List.getElem?_eq_getElem hfl) rfl hpl, hw, hlc⟩
  | @fieldAdt π_r π'_r v w v_f T c τs vs f P Q k hv hf hP _ ih =>
      subst hv hP
      obtain ⟨vs_l, hl, hlen, _⟩ := (hrel 1).adt_inv
      subst hl
      have hf' : f < vs.length := (List.getElem?_eq_some_iff.mp hf).1
      have hfl : f < vs_l.length := hlen ▸ hf'
      have hall : ∀ n, Rel D S.heap Ω σ n (π ++ [PathElem.field f]) vs_l[f] v_f := by
        intro n
        cases n with
        | zero => exact Rel.zero rfl
        | succ n =>
            obtain ⟨vs_l', hl', hlen', hrel'⟩ := (hrel (n + 1)).adt_inv
            cases hl'
            have hvf : vs[f] = v_f := (List.getElem?_eq_some_iff.mp hf).2
            have := hrel' f hfl
            rw [hvf] at this
            exact this
      have hrd : LLBC.Read (.adt T c τs vs) [.field f] v_f := .fieldAdt rfl hf rfl (.base rfl rfl)
      obtain ⟨w_l, π', hpl, hw, hlc⟩ := ih hall (hread₀.append hrd)
        (.field hloc₀ hread₀ (.inr ⟨T, c, τs, vs, rfl, hf'⟩) rfl rfl)
      exact ⟨w_l, π', PlaceEval.fieldAdt rfl (List.getElem?_eq_getElem hfl) rfl hpl, hw, hlc⟩


theorem EnvRel.lookupVar_matched {H : Heap} {m : Nat} {Ω_l : Env} {Ω_r : LLBC.Env}
    (h : EnvRel D H Ω σ m Ω_l Ω_r) (hm : 0 < m) {x : String} {i : Nat}
    (hpos : Ω_r.findVarPos x = some i) :
    ∃ id_block, Ω_l.lookup x = some id_block ∧ MatchedBinder x id_block Ω_l Ω_r.elems i := by
  induction h generalizing i with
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
  | @binder m' n Ω_l Ω'_l Ω_r Ω'_r y id_block v_l v_r' hm' hl hr _ _ _ ih =>
      subst hl hr hm'
      by_cases hxy : x = y
      · subst hxy
        rw [findVarPos_cons_self] at hpos
        cases hpos
        exact ⟨id_block, by simp [Env.lookup], .here rfl rfl rfl⟩
      · have hb : BC.Binder.named y ≠ .named x := by
          intro he
          injection he with he
          exact hxy he.symm
        rw [findVarPos_cons_of_ne _ _ _ _ hb] at hpos
        obtain ⟨j, hj, hij⟩ := Option.map_eq_some_iff.mp hpos
        subst hij
        obtain ⟨id_block', hlk, hmb⟩ := ih (Nat.succ_pos n) hj
        exact ⟨id_block', by simp [Env.lookup, hxy, hlk], .binder rfl rfl hmb rfl⟩
  | @anon m' n Ω_l Ω_r Ω'_r v_r' hm' hr _ ih =>
      subst hr hm'
      have hb : BC.Binder.anon ≠ .named x := by
        intro he
        cases he
      rw [findVarPos_cons_of_ne _ _ _ _ hb] at hpos
      obtain ⟨j, hj, hij⟩ := Option.map_eq_some_iff.mp hpos
      subst hij
      obtain ⟨id_block', hlk, hmb⟩ := ih (Nat.succ_pos n) hj
      exact ⟨id_block', hlk, .anon rfl hmb rfl⟩

/-- `Place.sim` with the storage location of the place. -/
theorem Place.simLoc {S : State} (hinv : EnvInv D Ω)
    (hrel : ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    {p : BC.Place} {k : LLBC.Capa} {w : LLBC.Value} {ρ : LLBC.Path}
    (h : LLBC.Place Ω p k w ρ) :
    ∃ w_l π, PL.Place D S p w_l π ∧ (∀ n, Rel D S.heap Ω σ n π w_l w) ∧
      Loc S.env Ω σ ρ π := by
  cases h with
  | base hpos hlook heval =>
      obtain ⟨id_block, v_l, hlk, hread, hall⟩ := EnvRel.lookupVar_all hrel hpos hlook
      obtain ⟨id', hlk', hm⟩ := (hrel 1).lookupVar_matched (Nat.succ_pos 0) hpos
      rw [hlk] at hlk'
      cases hlk'
      obtain ⟨w_l, π, hpl, hw, hlc⟩ := PlaceEval.simLoc hinv heval hall (.base hlook (.base rfl rfl))
        (.binder hm rfl rfl)
      exact ⟨w_l, π, PL.Place.base hlk hread hpl, hw, hlc⟩

end BorrowCheck.PL.Sim

end
