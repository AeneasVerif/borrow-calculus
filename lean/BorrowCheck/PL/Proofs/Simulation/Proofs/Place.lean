module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Env
public import BorrowCheck.PL.Proofs.Simulation.Invariant
public import BorrowCheck.PL.Proofs.Determinism.Comparison
public import BorrowCheck.LLBC.Proofs.Lemmas.StatePreservation

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Place correspondence

An LLBC place evaluation from a value related at every depth is matched by a
PL place evaluation reaching a value related at every depth. -/

variable {D : BC.DeclCtx} {H : Heap} {Ω : LLBC.Env} {σ : IdSubst}

theorem ShrBorrowTarget.elim {n : Nat} {π' : Path} {τ_r : BC.Value} {v_r : LLBC.Value}
    (h : ShrBorrowTarget D H Ω σ n π' τ_r v_r) :
    ∃ v_l, HeapRead H π' v_l ∧ v_l.Compatible D τ_r ∧ Rel D H Ω σ n π' v_l v_r := by
  cases h with
  | intro hread hcompat hrel => exact ⟨_, hread, hcompat, hrel⟩

theorem Rel.compatible_of_layout {n : Nat} {π : Path} {v_l : Value} {v_r : LLBC.Value}
    {τ : BC.Value} (h : Rel D H Ω σ (n + 1) π v_l v_r) (hτ : v_r.layout D = some τ) :
    v_l.Compatible D τ := by
  obtain ⟨τ_l, τ_r, hl, hr, hc⟩ := h.layoutCompat
  rw [hτ] at hr
  cases hr
  exact ⟨τ_l, hl, hc⟩

theorem LayoutCompat.ptr_box {π : Path} {τ : BC.Value} {b : LLBC.BoxId}
    {v_r : LLBC.Value} (h : LayoutCompat D (.ptr π τ) (.box b v_r)) :
    ∃ τ_r, v_r.layout D = some τ_r ∧ IsPointerOf D τ τ_r := by
  obtain ⟨τ_l, τ_b, hl, hr, hc⟩ := h
  simp only [Value.layout, Option.some.injEq] at hl
  subst hl
  simp only [LLBC.Value.layout, Option.bind_eq_bind] at hr
  obtain ⟨τ_r, hτ, he⟩ := Option.bind_eq_some_iff.mp hr
  cases he
  exact ⟨τ_r, hτ, Or.inr (Or.inr (Or.inr hc))⟩

theorem LayoutCompat.ptr_mutBorrow {π : Path} {τ : BC.Value} {ℓ : LLBC.LoanId}
    {v_r : LLBC.Value} (h : LayoutCompat D (.ptr π τ) (.mutBorrow ℓ v_r)) :
    ∃ τ_r, v_r.layout D = some τ_r ∧ IsPointerOf D τ τ_r := by
  obtain ⟨τ_l, τ_b, hl, hr, hc⟩ := h
  simp only [Value.layout, Option.some.injEq] at hl
  subst hl
  simp only [LLBC.Value.layout, Option.bind_eq_bind] at hr
  obtain ⟨τ_r, hτ, he⟩ := Option.bind_eq_some_iff.mp hr
  cases he
  exact ⟨τ_r, hτ, Or.inl ⟨_, _, hc⟩⟩

theorem LayoutCompat.ptr_shrBorrow {π : Path} {τ τ_r : BC.Value} {ℓ : LLBC.LoanId}
    (h : LayoutCompat D (.ptr π τ) (.shrBorrow ℓ τ_r)) : IsPointerOf D τ τ_r := by
  obtain ⟨τ_l, τ_b, hl, hr, hc⟩ := h
  simp only [Value.layout, Option.some.injEq] at hl
  subst hl
  simp only [LLBC.Value.layout, Option.some.injEq] at hr
  subst hr
  exact Or.inr (Or.inl ⟨_, hc⟩)

theorem LayoutCompat.ptr_cyclicResBorrow {π : Path} {τ τ_r : BC.Value}
    {ℓ : LLBC.LoanId} (h : LayoutCompat D (.ptr π τ) (.cyclicResBorrow ℓ τ_r)) :
    IsPointerOf D τ τ_r := by
  obtain ⟨τ_l, τ_b, hl, hr, hc⟩ := h
  simp only [Value.layout, Option.some.injEq] at hl
  subst hl
  simp only [LLBC.Value.layout, Option.some.injEq] at hr
  subst hr
  exact Or.inl ⟨_, _, hc⟩

theorem PlaceEval.sim {S : State} (hinv : EnvInv D Ω)
    {ρ ρ' : LLBC.Path} {v w : LLBC.Value} {P : BC.Projs} {k : LLBC.Capa}
    (h : LLBC.PlaceEval Ω ρ v P k w ρ') {π : Path} {v_l : Value}
    (hrel : ∀ n, Rel D S.heap Ω σ n π v_l v) :
    ∃ w_l π', PlaceEval D S π v_l P w_l π' ∧ ∀ n, Rel D S.heap Ω σ n π' w_l w := by
  induction h generalizing π v_l with
  | base hP hw hπ =>
      subst hP hw hπ
      exact ⟨v_l, π, PlaceEval.base rfl rfl rfl, hrel⟩
  | @derefBox π_r π'_r v w v₀ id_box P Q k hv hP _ ih =>
      subst hv hP
      obtain ⟨id_block, τ, v_t, hl, _, hread, _⟩ := (hrel 1).box_inv
      subst hl
      have hall : ∀ n, Rel D S.heap Ω σ n ⟨id_block, []⟩ v_t v₀ := by
        intro n
        obtain ⟨id_block', τ', v_t', hl', _, hread', hrel'⟩ := (hrel (n + 1)).box_inv
        cases hl'
        cases HeapRead.deterministic hread hread'
        exact hrel'
      obtain ⟨τ_r, hτ, hptr⟩ := (hrel 1).layoutCompat.ptr_box
      have hcompat := (hall 1).compatible_of_layout hτ
      obtain ⟨w_l, π', hpl, hw⟩ := ih hall
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw⟩
  | @derefMutBorrow π_r π'_r v w v₀ ℓ P Q k hv hP _ ih =>
      subst hv hP
      obtain ⟨π_b, τ, v_t, hl, _, hread, _⟩ := (hrel 1).mutBorrow_inv
      subst hl
      have hall : ∀ n, Rel D S.heap Ω σ n π_b v_t v₀ := by
        intro n
        obtain ⟨π_b', τ', v_t', hl', _, hread', hrel'⟩ := (hrel (n + 1)).mutBorrow_inv
        cases hl'
        cases HeapRead.deterministic hread hread'
        exact hrel'
      obtain ⟨τ_r, hτ, hptr⟩ := (hrel 1).layoutCompat.ptr_mutBorrow
      have hcompat := (hall 1).compatible_of_layout hτ
      obtain ⟨w_l, π', hpl, hw⟩ := ih hall
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw⟩
  | @derefShrBorrow π_r π_s π'_r v v_s w ℓ τ_r P Q k hv hP _ hloan _ ih =>
      subst hv hP
      obtain ⟨π_b, τ, hl, _, htarget⟩ := (hrel 1).shrBorrow_inv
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
      obtain ⟨w_l, π', hpl, hw⟩ := ih hall
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw⟩
  | enterSharedLoan hv _ _ ih =>
      subst hv
      exact ih fun n => by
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
      exact ih hall
  | @cyclicResBorrow π_r π_l π'_r v v_c w ℓ τ τ_f P Q k hv hP hloan _ ih =>
      subst hv hP
      obtain ⟨π_b, τ_l, τ_f', v_t, v_r, ρ_l, hl, _, hloan', hread, hcompat, _⟩ :=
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
      obtain ⟨w_l, π', hpl, hw⟩ := ih hall
      exact ⟨w_l, π', PlaceEval.deref rfl rfl hread hptr hcompat hpl, hw⟩
  | enterReservedLoan hv _ ih =>
      subst hv
      exact ih fun n => by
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
      obtain ⟨w_l, π', hpl, hw⟩ := ih hall
      exact ⟨w_l, π', PlaceEval.fieldTuple rfl (List.getElem?_eq_getElem hfl) rfl hpl, hw⟩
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
      obtain ⟨w_l, π', hpl, hw⟩ := ih hall
      exact ⟨w_l, π', PlaceEval.fieldAdt rfl (List.getElem?_eq_getElem hfl) rfl hpl, hw⟩

/-- The root of a named variable is related at every depth. -/
theorem EnvRel.lookupVar_all {S : State} (hrel : ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    {x : String} {i : Nat} {v_r : LLBC.Value} (hpos : Ω.findVarPos x = some i)
    (hlook : Ω.lookup i = some v_r) :
    ∃ id_block v_l, S.env.lookup x = some id_block ∧
      HeapRead S.heap ⟨id_block, []⟩ v_l ∧
      ∀ n, Rel D S.heap Ω σ n ⟨id_block, []⟩ v_l v_r := by
  obtain ⟨id_block, v_l, hlk, hread, _⟩ := (hrel 1).lookupVar (Nat.succ_pos 0) hpos hlook
  refine ⟨id_block, v_l, hlk, hread, ?_⟩
  intro n
  cases n with
  | zero => exact Rel.zero rfl
  | succ n =>
      obtain ⟨id_block', v_l', hlk', hread', hrel'⟩ :=
        (hrel (n + 1)).lookupVar (Nat.succ_pos n) hpos hlook
      rw [hlk] at hlk'
      cases hlk'
      cases HeapRead.deterministic hread hread'
      exact hrel'

/-- Place correspondence: an LLBC place evaluation, with any capability, is
    matched by a PL place evaluation reaching a value related at every depth. -/
theorem Place.sim {S : State} (hinv : EnvInv D Ω)
    (hrel : ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    {p : BC.Place} {k : LLBC.Capa} {w : LLBC.Value} {ρ : LLBC.Path}
    (h : LLBC.Place Ω p k w ρ) :
    ∃ w_l π, PL.Place D S p w_l π ∧ ∀ n, Rel D S.heap Ω σ n π w_l w := by
  cases h with
  | base hpos hlook heval =>
      obtain ⟨id_block, v_l, hlk, hread, hall⟩ := EnvRel.lookupVar_all hrel hpos hlook
      obtain ⟨w_l, π, hpl, hw⟩ := PlaceEval.sim hinv heval hall
      exact ⟨w_l, π, PL.Place.base hlk hread hpl, hw⟩

end BorrowCheck.PL.Sim

end
