module

public import BorrowCheck.LLBCA.Proofs.RetargetLinks
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedPlace
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype

@[expose] public section


namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem List.take_set_eq_take {α : Type}
    (xs : List α) (i : Nat) (x : α) :
    (xs.set i x).take i = xs.take i := by
  induction xs generalizing i with
  | nil =>
      cases i <;> rfl
  | cons head tail ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp [ih]

private theorem List.mem_of_mem_take_self {α : Type}
    {x : α} {xs : List α} {n : Nat}
    (h : x ∈ xs.take n) : x ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons head tail ih =>
      cases n with
      | zero => simp at h
      | succ n =>
          simp only [List.take_succ_cons, List.mem_cons] at h ⊢
          exact h.imp_right ih

private theorem List.mem_of_mem_drop_self {α : Type}
    {x : α} {xs : List α} {n : Nat}
    (h : x ∈ xs.drop n) : x ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons head tail ih =>
      cases n with
      | zero => simpa using h
      | succ n =>
          exact List.mem_cons_of_mem head (ih h)

private theorem Value.tuple_loanSet_subset_of_mem
    {xs ys : List Value}
    (hmem : ∀ x ∈ xs, x ∈ ys) :
    (Value.tuple xs).loanSet ⊆ (Value.tuple ys).loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet_tuple, List.mem_toFinset] at hℓ ⊢
  induction xs with
  | nil => simp [Values.loans] at hℓ
  | cons x xs ih =>
      simp only [Values.loans, List.mem_append] at hℓ
      cases hℓ with
      | inl hx =>
          exact Values.loans_of_mem (hmem x (by simp)) hx
      | inr hxs =>
          exact ih (fun y hy => hmem y (by simp [hy])) hxs

private theorem writeRead_ancestor_descendable
    {root accessed mid : Value} {Pi Q : PathElems}
    (haccess : WriteRead root Pi accessed)
    (hmid : Read root Q mid)
    (hprefix : Q <+: Pi)
    (hne : Q ≠ Pi) :
    (∃ inner, mid = .box inner) ∨
    (∃ k α₀ α τ_p current,
      mid = .mutBorrow k α₀ α τ_p current) ∨
    (∃ inner τ, mid = .bot (some inner) τ) ∨
    (∃ vs, mid = .tuple vs) ∨
    (∃ k α inner, mid = .shrLoan k α inner) ∨
    (∃ α inner, mid = .fakeMutLoan α inner) ∨
    (∃ T n? cons αs τs vs,
      mid = .adt T n? cons αs τs vs) := by
  obtain ⟨suffix, rfl⟩ := hprefix
  obtain ⟨mid', hleft, hright⟩ := haccess.split
  have heq := Read.det hleft.toRead hmid
  subst mid'
  cases suffix with
  | nil => exact (hne (by simp)).elim
  | cons e suffix =>
      cases hright with
      | base hP hv => simp at hP
      | derefBox hv hP hinner =>
          exact Or.inl ⟨_, hv⟩
      | derefMutBorrow hv hP hinner =>
          exact Or.inr (Or.inl ⟨_, _, _, _, _, hv⟩)
      | shrLoan hv hP hinner =>
          exact Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨_, _, _, hv⟩))))
      | fakeMutLoan hv hP hinner =>
          exact Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩)))))
      | virtualBottom hv hP hinner =>
          exact Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩))
      | fieldTuple hv hlookup hP hinner =>
          exact Or.inr (Or.inr
            (Or.inr (Or.inl ⟨_, hv⟩)))

      | fieldAdt hv hlookup hP hinner =>
          exact Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, hv⟩)))))

/-- A `noShrDeref` place evaluation stays inside its own root binding.

    The `Env.ClosedCycles` hypothesis (with the `cycle`-freeness of the incoming
    path) is what rules out `PlaceProj-CyclicMutableLoan`, the only rule that
    *leaves* the root: WF-CYCLE puts every cyclic mutable loan strictly inside
    its own cyclic mutable borrow, so a `cycle`-free read never lands on one. -/
private theorem placeEval_shared_read
    {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {capa : Capa}
    (hclosed : Env.ClosedCycles Ω)
    (hpe : PlaceEval Γ Ω π v P capa v' π') :
    capa = .noShrDeref →
    EnvRead Ω π v → PathElem.cycle ∉ π.projs →
    ∃ Pi : PathElems,
      π' = ⟨π.pos, π.projs ++ Pi⟩ ∧
      WriteRead v Pi v' := by
  induction hpe with
  | base hP hv =>
      intro hcapa _ _
      subst hv
      exact ⟨[], by simp, WriteRead.base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP hinner ih =>
      intro hcapa hrd hnc
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
        (by obtain ⟨pos, projs⟩ := π
            exact (hv ▸ hrd).append (Read.derefBox rfl rfl (.base rfl rfl)))
        (by simpa using hnc)
      exact ⟨.deref :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        WriteRead.derefBox hv rfl hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p P Q k
      hv hP hallow hinner ih =>
      intro hcapa hrd hnc
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
        (by obtain ⟨pos, projs⟩ := π
            exact (hv ▸ hrd).append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
        (by simpa using hnc)
      exact ⟨.deref :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        WriteRead.derefMutBorrow hv rfl hread⟩
  | derefMutBorrowDerefCapa hv hP hk hle hinner ih =>
      intro hcapa
      subst hcapa
      cases hk
  | derefShrBorrow hv hloan hPk hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow, hle⟩
      · cases hallow
      · cases hallow
  | enterDeadMutBorrow hv hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | enterDeadShrBorrow hv hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | @enterSharedLoan π π' v v₀ v' ℓ α P k hv hk hinner ih =>
      intro hcapa hrd hnc
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
        (by obtain ⟨pos, projs⟩ := π
            exact (hv ▸ hrd).append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (by simpa using hnc)
      exact ⟨.loan :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        WriteRead.shrLoan hv rfl hread⟩
  | enterVirtualMutLoan hv hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow⟩
      · cases hallow
      · cases hallow
  | @enterFakeMutLoan π π' v v₀ v' α P k hv hinner ih =>
      intro hcapa hrd hnc
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
        (by obtain ⟨pos, projs⟩ := π
            exact (hv ▸ hrd).append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (by simpa using hnc)
      exact ⟨.loan :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        WriteRead.fakeMutLoan hv rfl hread⟩
  | cyclicMutLoan hv hborrow hinner ih =>
      /- `PlaceProj-CyclicMutableLoan` is the only rule that leaves the root
         binding, and WF-CYCLE forbids reaching a cyclic mutable loan along a
         `cycle`-free path. -/
      intro hcapa hrd hnc
      exact (hclosed.cyclicMutLoan_absurd hnc (hv ▸ hrd)).elim
  | @enterVirtualBottom π π' v v₀ v' τ P k hv hinner ih =>
      intro hcapa hrd hnc
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
        (by obtain ⟨pos, projs⟩ := π
            exact (hv ▸ hrd).append (Read.bot rfl rfl (.base rfl rfl)))
        (by simpa using hnc)
      exact ⟨.bot :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        WriteRead.virtualBottom hv rfl hread⟩
  | @fieldTuple π π' v v_i v' vs index P Q k hv hlookup hP hinner ih =>
      intro hcapa hrd hnc
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
        (by obtain ⟨pos, projs⟩ := π
            exact (hv ▸ hrd).append
              (Read.fieldTuple rfl hlookup rfl (.base rfl rfl)))
        (by simpa using hnc)
      exact ⟨.field index :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        WriteRead.fieldTuple hv hlookup rfl hread⟩

  | @fieldAdt π π' v υ_f v' T n? cons αs τs υs index P Q k
      hv hlookup hP hinner ih =>
      intro hcapa hrd hnc
      obtain ⟨Pi, hpath, hread⟩ := ih hcapa
        (by obtain ⟨pos, projs⟩ := π
            exact (hv ▸ hrd).append
              (Read.fieldAdt rfl hlookup rfl (.base rfl rfl)))
        (by simpa using hnc)
      exact ⟨.field index :: Pi, by
        rw [hpath]
        simp [List.append_assoc],
        WriteRead.fieldAdt hv hlookup rfl hread⟩

/-- A `noShrDeref` place reads its value at exactly the place's own path. -/
theorem place_noShrDeref_envRead {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v ⟨i, Pi⟩) :
    EnvRead Ω ⟨i, Pi⟩ v := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hpath, hread⟩ :=
        placeEval_shared_read hclosed hpe rfl
          (EnvRead.base hlook (.base rfl rfl)) (by simp)
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨hpos, hprojs⟩ := hpath
      subst hpos
      subst hprojs
      exact EnvRead.base hlook hread.toRead

theorem writeExists_of_place_shared
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v ⟨i, Pi⟩) :
    ∀ new, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ new Ω' := by
  intro new
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hpath, hread⟩ :=
        placeEval_shared_read hclosed hpe rfl
          (EnvRead.base hlook (.base rfl rfl)) (by simp)
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨hpos, hprojs⟩ := hpath
      subst hpos
      subst hprojs
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread.toRead new
      exact ⟨_, EnvWrite.base hlook hwrite rfl⟩

private theorem placeEval_toBC_noShrDeref {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hΓ : LftCtxWellFormed Γ) (hclosed : Env.ClosedCycles Ω)
    {σ : BC.Value} {P : BC.Projs}
    {capa : BC.Capa} {τ : BC.Value}
    {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P capa τ Pi) :
    capa = .noShrDeref →
    ∀ (v : Value) (pre : Path),
      EnvRead Ω pre v → PathElem.cycle ∉ pre.projs →
      v.WellFormed D Δ Γ →
      v.AllValidLifetimes Γ →
      ToBC v σ →
      ∃ v',
        PlaceEval Γ Ω pre v P .noShrDeref v'
          ⟨pre.pos, pre.projs ++ BC.PathElems.toLLBCA Pi⟩ ∧
        ToBC v' τ ∧ v.UnfoldedPath (BC.PathElems.toLLBCA Pi) := by
  induction hacc with
  | base hP hτ hPi =>
      intro hcapa v pre _ _ hwf hal hto
      subst hP
      subst hτ
      subst hPi
      exact ⟨v, by
        simpa using
          PlaceEval.base (Ω := Ω) (π := pre) rfl rfl,
        hto, .nil rfl⟩
  | derefBox hv hP hPi hinner ih =>
      intro hcapa v pre hrd hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨inner, rfl, htoInner⟩ :=
        (toBC_box_inv hto).resolve_right
          (fun hhidden => hiddenLoan_absurd hΓ hclosed hnc hrd hwf hal hhidden)
      obtain ⟨out, hpe, htoOut, hup⟩ :=
        ih hcapa inner (pre ++ [PathElem.deref])
          (by obtain ⟨pos, projs⟩ := pre
              exact hrd.append (Read.derefBox rfl rfl (.base rfl rfl)))
          (by simpa using hnc)
          hwf hal htoInner
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.derefBox
            (Ω := Ω) (π := pre) rfl rfl hpe,
        htoOut, .step rfl rfl (by simp) hup⟩
  | derefMutBorrow hv hP hPi hallow hinner ih =>
      intro hcapa v pre hrd hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv hto with
        ⟨k, α₀, current, rfl, htoCurrent⟩ |
        ⟨inner, rfl⟩ | ⟨ℓ, v_c, rfl⟩ | hhidden
      · obtain ⟨out, hpe, htoOut, hup⟩ :=
          ih hcapa current (pre ++ [PathElem.deref])
            (by obtain ⟨pos, projs⟩ := pre
                exact hrd.append
                  (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            hwf.2.2.1 hal.2.2.2 htoCurrent
        refine ⟨out, ?_, htoOut, .step rfl rfl (by simp) hup⟩
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow
            (Ω := Ω) (π := pre) rfl rfl
            (Or.inr (Or.inr rfl)) hpe
      · have hnone :=
          hwf.deadMutBorrow_lifetime_eq_none hΓ hal
        simp at hnone
      · /- A cyclic mutable borrow is a dead borrow: its lifetime is dead by
           well-formedness and live by `Value.AllValidLifetimes`. -/
        exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
      · exact (hiddenLoan_absurd hΓ hclosed hnc hrd hwf hal hhidden).elim
  | derefSharedBorrow hv hP hPi hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow, hle⟩
      · cases hallow
      · cases hallow
  | enterMutableLoan hv hdead hP hPi hinner ih =>
      intro hcapa v pre hrd hnc hwf hal hto
      subst hcapa
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutLoan_inv hto with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨ℓ, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨v_inner, rfl, htoInner⟩ | hhidden
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · /- A *visible* cyclic mutable loan has an optional lifetime, so the
           dead/live clash is unavailable; WF-CYCLE refutes it instead. -/
        exact (hclosed.cyclicMutLoan_absurd hnc hrd).elim
      · exact (hΓ.not_live_of_dead hdead hal.2.1).elim
      · obtain ⟨out, hpe, htoOut, hup⟩ :=
          ih rfl v_inner (pre ++ [PathElem.loan])
            (by obtain ⟨pos, projs⟩ := pre
                exact hrd.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            hwf hal.2 htoInner
        exact ⟨out, by
          simpa [List.append_assoc] using
            PlaceEval.enterFakeMutLoan
              (Ω := Ω) (π := pre) rfl hpe,
          htoOut, .step rfl rfl (by simp) hup⟩
      · exact (hiddenLoan_absurd hΓ hclosed hnc hrd hwf hal hhidden).elim
  | enterSharedLoan hv hk hP hPi hinner ih =>
      intro hcapa v pre hrd hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨k, inner, rfl, htoInner⟩ :=
        (toBC_shrLoan_inv hto).resolve_right
          (fun hhidden => hiddenLoan_absurd hΓ hclosed hnc hrd hwf hal hhidden)
      obtain ⟨out, hpe, htoOut, hup⟩ :=
        ih hcapa inner (pre ++ [PathElem.loan])
          (by obtain ⟨pos, projs⟩ := pre
              exact hrd.append (Read.shrLoan rfl rfl (.base rfl rfl)))
          (by simpa using hnc)
          hwf hal.2 htoInner
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.enterSharedLoan
            (Ω := Ω) (π := pre) rfl
            (by decide) hpe,
        htoOut, .step rfl rfl (by simp) hup⟩
  | fieldTuple hv hlookup hP hPi hinner ih =>
      rename_i sourceType componentType targetType types fieldIndex
        projs rest pathElems innerPath capa
      intro hcapa v pre hrd hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨vs, rfl, hlen, htos⟩ :=
        (toBC_tuple_inv hto).resolve_right
          (fun hhidden => hiddenLoan_absurd hΓ hclosed hnc hrd hwf hal hhidden)
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hiVs : fieldIndex < vs.length := by omega
      have htoComponent := htos fieldIndex hiVs hi
      rw [hget] at htoComponent
      obtain ⟨out, hpe, htoOut, hup⟩ :=
        ih hcapa vs[fieldIndex]
          (pre ++ [PathElem.field fieldIndex])
          (by obtain ⟨pos, projs⟩ := pre
              exact hrd.append (Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
          (by simpa using hnc)
          (Values.WellFormed.get hwf fieldIndex hiVs)
          (Values.AllValidLifetimes.get hal fieldIndex hiVs)
          htoComponent
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.fieldTuple
            (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe,
        htoOut, .step rfl (by simp [Value.childAt]) (by simp) hup⟩

  | @fieldCons v τ' υ_f T n αs τs υs f ps P ps' Pi k
      hv hlookup hP hPi hinner ih =>
      intro hcapa w pre hrd hnc hwf hal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨ws, rfl, hlen, htos⟩ :=
        (toBC_cons_inv hto).resolve_right
          (fun hhidden => hiddenLoan_absurd hΓ hclosed hnc hrd hwf hal hhidden)
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hiWs : f < ws.length := by omega
      have htoComponent := htos f hiWs hi
      rw [hget] at htoComponent
      obtain ⟨out, hpe, htoOut, hup⟩ :=
        ih hcapa ws[f] (pre ++ [PathElem.field f])
          (by obtain ⟨pos, projs⟩ := pre
              exact hrd.append (Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiWs) rfl (.base rfl rfl)))
          (by simpa using hnc)
          (Values.WellFormed.get hwf.2.1 f hiWs)
          (Values.AllValidLifetimes.get hal.2.2 f hiWs)
          htoComponent
      exact ⟨out, by
        simpa [List.append_assoc] using
          PlaceEval.fieldAdt
            (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiWs) rfl hpe,
        htoOut, .step rfl (by simp [Value.childAt]) (fun hv _ => by
            injection hv with _ hn hc _ _ _
            subst hn
            subst hc
            exact ⟨rfl, rfl⟩) hup⟩

theorem access_toBC_noShrDeref {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hbc :
      BC.EnvAccess Γ Ω.toBC p .noShrDeref τ
        ⟨i_r, Pi⟩) :
    ∃ v i_l,
      Place Γ Ω p .noShrDeref v ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      ToBC v τ ∧ Value.AllValidLifetimes Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨hpos, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, root, hfind_l, hlook_l, htoEq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨entry, hentry, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook_l
      have halRoot : root.AllValidLifetimes Γ :=
        hvalue ▸ hwf.allLive entry
          (List.mem_of_getElem? hentry)
      have hwfRoot : root.WellFormed D Δ Γ :=
        hvalue ▸ hwf.bindingsWf entry
          (List.mem_of_getElem? hentry)
      have htoRoot : ToBC root _ := ToBC.total (v := root) (by
        consindexed)
      rw [htoEq] at htoRoot
      obtain ⟨v, hpe, htoV, hup⟩ :=
        placeEval_toBC_noShrDeref
          hwf.lftWf hclosed hacc rfl root ⟨i_l, []⟩
          (EnvRead.base hlook_l (.base rfl rfl)) (by simp)
          hwfRoot halRoot htoRoot
      obtain ⟨Pi', hpath', hread⟩ :=
        placeEval_shared_read hclosed hpe rfl
          (EnvRead.base hlook_l (.base rfl rfl)) (by simp)
      refine ⟨v, i_l,
        Place.base hfind_l hlook_l (by simpa using hpe),
        htoV, Value.AllValidLifetimes.read halRoot hread.toRead, ?_⟩
      intro r hr
      have : r = root :=
        Option.some.inj (hr.symm.trans hlook_l)
      subst this
      exact hup

theorem envWrite_toBC_noShrDeref
    {Γ : LftCtx} {Ω Ω_l' : Env}
    {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems}
    {v new : Value} {τ nt : BC.Value}
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hacc :
      BC.EnvAccess Γ Ω.toBC p .noShrDeref τ
        ⟨i_r, Pi⟩)
    (hwrite : EnvWrite Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ new Ω_l')
    (hwriteBC :
      BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ nt Ω_r')
    (htoNew : ToBC new nt)
    (hcons : ∀ q ∈ Ω.bindings, q.2.ConsIndexed) :
    Ω_l'.toBC = Ω_r' := by
  cases hacc with
  | @base i_r₀ σ Pi₀ hfind_r hlook_r haccInner hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨hir, hPi⟩ := hpath
      subst hir
      subst hPi
      obtain ⟨i, root, hfind, hlook, htoEq⟩ :=
        Ω.toBC_resolve hfind_r hlook_r
      cases hpl with
      | @base i_l source hfind_l hlook_l hpe =>
          obtain ⟨Pi_l, hpath_l, hread_l⟩ :=
            placeEval_shared_read hclosed hpe rfl
              (EnvRead.base hlook_l (.base rfl rfl)) (by simp)
          simp only [Path.mk.injEq,
            List.nil_append] at hpath_l
          obtain ⟨hil, hPi_l⟩ := hpath_l
          subst hil
          subst hPi_l
          have hi : i = i_l :=
            Option.some.inj (hfind.symm.trans hfind_l)
          subst i
          have hsource : source = root :=
            Option.some.inj (hlook_l.symm.trans hlook)
          subst source
          cases hwrite with
          | @base old_l out_l hlook_wl hwrite_l hΩl =>
              have hold_l : root = old_l :=
                Option.some.inj
                  (hlook.symm.trans hlook_wl)
              subst old_l
              cases hwriteBC with
              | @base old_r out_r hlook_wr hwrite_r hΩr =>
                  subst hΩl
                  subst hΩr
                  have hσ :=
                    Option.some.inj
                      (hlook_r.symm.trans hlook_wr)
                  subst old_r
                  have htoOld : ToBC root σ := by
                    have hto := ToBC.total (v := root) (by
                      obtain ⟨q, hq, hqv⟩ :=
                        Option.map_eq_some_iff.mp hlook
                      have hqcons := hcons q (List.mem_of_getElem? hq)
                      rw [hqv] at hqcons
                      exact hqcons)
                    rw [htoEq] at hto
                    exact hto
                  have htoOut :=
                    write_toBC_along_access haccInner
                      (Or.inr rfl) htoOld htoNew
                      hread_l hwrite_l hwrite_r
                  obtain ⟨b_l, hget_l, hbval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wl
                  obtain ⟨b_r, hget_r, hbrval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wr
                  obtain ⟨x_r, old_r⟩ := b_r
                  subst hbval
                  subst hbrval
                  have hx : x_r = p.var := by
                    rw [BC.Env.findVarPos,
                      List.findIdx?_eq_some_iff_getElem] at hfind_r
                    obtain ⟨hlt, hp, hbefore⟩ := hfind_r
                    have hget :
                        Ω.toBC.bindings[i_r] =
                          (x_r, old_r) :=
                      Option.some.inj
                        ((List.getElem?_eq_getElem hlt).symm.trans
                          hget_r)
                    rw [hget] at hp
                    simpa using hp
                  subst x_r
                  have hupdate :=
                    bindingsToBC_update htoOut.toBC_eq
                      hfind_l hget_l hfind_r hget_r
                  change Ω.bindings[i_l]? = some b_l at hget_l
                  have hget_r' :
                      (bindingsToBC Ω.bindings)[i_r]? =
                        some (p.var, old_r) := hget_r
                  unfold Env.toBC Env.update
                    BC.Env.update
                  simp only [hget_l, hget_r']
                  exact congrArg BC.Env.mk hupdate

private theorem WriteRead.write_freshSharedLoan_subtype {Δ : TyVarCtx}
    {Γ : LftCtx} {root accessed out v_l : Value}
    {Pi : PathElems} {Λ : Finset LoanId}
    {ℓ : LoanId} {α : Lifetime}
    (hread : WriteRead root Pi accessed)
    (hwrite :
      Write root Pi (.shrLoan ℓ (some α) v_l) out)
    (hsub : Subtype D Δ Γ Λ accessed v_l)
    (hvalid : root.loanSet ⊆ Λ)
    (hfresh : ℓ ∉ Λ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hnoBot : PathElem.bot ∉ Pi)
    (hnoVar : PathElem.var ∉ Pi)
    (hpath : root.UnfoldedPath Pi) :
    Subtype D Δ Γ Λ root out := by
  generalize hnew :
    Value.shrLoan ℓ (some α) v_l = new at hwrite
  induction hwrite generalizing accessed Λ v_l with
  | base hPi hout =>
      subst hout
      cases hread with
      | base hPi' hvalue =>
          subst_vars
          refine Subtype.transRule hsub ?_
          rw [Finset.union_eq_left.mpr hvalid]
          exact Subtype.shrLoanRight rfl rfl hfresh
            hfreshValue (Subtype.refl rfl)
      | _ => simp_all
  | var hv hPi hout hinner ih =>
      subst hPi
      exact (hnoVar (by simp)).elim
  | @derefBox _ _ _ inner inner' _ _ hroot hPi
      hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | derefBox hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i inner headEq
          have hvalidInner : inner.loanSet ⊆ Λ := by
            simpa [Value.loanSet, Value.loans] using hvalid
          exact Subtype.box rfl rfl
            (ih hreadInner hsub hvalidInner hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar) (hpath.tail rfl) rfl)
      | _ => simp_all
  | @derefMutBorrow _ _ _ k α₀ α' τ_p current
      current' _ _ hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | derefMutBorrow hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i current k α₀ α' τ_p headEq
          have hk : k ∈ Λ := by
            exact hvalid (by
              simp [Value.loanSet, Value.loans])
          have hvalidInner : current.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by
              rw [Value.loanSet_mutBorrow]
              exact Finset.mem_insert_of_mem hj)
          have hinnerSub :=
            ih hreadInner hsub hvalidInner hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar) (hpath.tail rfl) rfl
          exact Subtype.mutBorrow rfl rfl
            (BC.LftLe.refl rfl) (BC.Subtype.refl rfl)
            (by simpa [Finset.insert_eq_of_mem hk] using
              hinnerSub)
      | _ => simp_all
  | deadMutBorrow hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | deadShrBorrow hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | virtualMutLoan hroot hPi hout hwriteInner ih =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | cyclicMutBorrow hroot hPi hout hwriteInner ih =>
      /- `WriteRead` has no `cycle` step: a place evaluation cannot enter a
         cyclic mutable borrow. -/
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | fakeMutLoan hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | fakeMutLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          exact Subtype.fakeMutLoan rfl rfl
            (BC.LftLe.refl rfl)
            (ih hreadInner hsub hvalid hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar) (hpath.tail rfl) rfl)
      | _ => simp_all
  | bot hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | @shrLoan _ _ _ current current' k β _ _ hroot
      hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | shrLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i current k β headEq
          have hk : k ∈ Λ := by
            exact hvalid (by
              simp [Value.loanSet, Value.loans])
          have hvalidInner : current.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by
              rw [Value.loanSet_shrLoan]
              exact Finset.mem_insert_of_mem hj)
          have hinnerSub :=
            ih hreadInner hsub hvalidInner hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar) (hpath.tail rfl) rfl
          exact Subtype.shrLoan rfl rfl
            (BC.LftLe.refl rfl)
            (by simpa [Finset.insert_eq_of_mem hk] using
              hinnerSub)
      | _ => simp_all
  | @fieldTuple _ _ _ component target vs index _ _
      hroot hlookup hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | @fieldTuple _ readComponent _ readValues readIndex
          _ readPi hroot' hlookup' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hiEq hrest
          injection hiEq with hiEq'
          subst hiEq'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst readComponent
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hvalidComponent : component.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by
              simpa [Value.loanSet, Value.loans] using
                Values.loans_of_getElem?_eq_some hlookup
                  (by simpa [Value.loanSet] using hj))
          have hcomponentSub :=
            ih hreadInner hsub hvalidComponent hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar)
              (hpath.tail (by simpa [Value.childAt] using hlookup)) rfl
          exact Subtype.tuple rfl rfl (by simp) (fun j hj => by
            by_cases hji : j = index
            · subst j
              have hother :
                  (Value.tuple
                    (readValues.take index ++
                      readValues.drop (index + 1))).loanSet ⊆
                    Λ := by
                exact Finset.Subset.trans
                  (Value.tuple_loanSet_subset_of_mem
                    (fun x hx => by
                      rcases List.mem_append.mp hx with hx | hx
                      · exact List.mem_of_mem_take_self hx
                      · exact List.mem_of_mem_drop_self hx))
                  hvalid
              have hprefix :
                  (Value.tuple
                    ((readValues.set index target).take index)).loanSet ⊆
                    Λ := by
                rw [List.take_set_eq_take]
                exact Finset.Subset.trans
                  (Value.tuple_loanSet_subset_of_mem
                    (fun x hx => List.mem_of_mem_take_self hx))
                  hvalid
              rw [Finset.union_eq_left.mpr hother,
                Finset.union_eq_left.mpr hprefix]
              simpa [List.getElem_set, hi, hget] using hcomponentSub
            · exact .refl (by
                simp [List.getElem_set_ne (fun h => hji h.symm)]))
      | _ => simp_all

  | @fieldAdt _ _ _ component target T n? consFlag αs τs vs
      index _ _ hroot hlookup hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      -- The side condition rules out a *folded* ADT here, so the `HasType`
      -- clause of `Subtype-Adt` (which would demand that the freshly inserted
      -- shared loan still have the declared field type, and is false) is
      -- vacuous, and the `cons' = true` clause is supplied by the constructor
      -- index the side condition also records.
      obtain ⟨hcons, hn?⟩ : consFlag = true ∧ n?.isSome := by
        subst hPi
        exact hpath.adt_cons
      subst hcons
      cases hread with
      | @fieldAdt _ readComponent _ _ _ _ _ _ readValues
          readIndex _ readPi hroot' hlookup' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hiEq hrest
          injection hiEq with hiEq'
          subst hiEq'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst readComponent
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hvalidComponent : component.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by
              simpa [Value.loanSet, Value.loans] using
                Values.loans_of_getElem?_eq_some hlookup
                  (by simpa [Value.loanSet] using hj))
          have hcomponentSub :=
            ih hreadInner hsub hvalidComponent hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar)
              (hpath.tail (by simpa [Value.childAt] using hlookup))
              rfl
          refine Subtype.adt rfl rfl (.refl rfl) (by simp)
            (fun j hj => ?_) (by simp) (fun _ => hn?)
          by_cases hji : j = index
          · subst j
            have hother :
                (Value.tuple
                  (readValues.take index ++
                    readValues.drop (index + 1))).loanSet ⊆
                  Λ := by
              exact Finset.Subset.trans
                (Value.tuple_loanSet_subset_of_mem
                  (fun x hx => by
                    rcases List.mem_append.mp hx with hx | hx
                    · exact List.mem_of_mem_take_self hx
                    · exact List.mem_of_mem_drop_self hx))
                hvalid
            have hprefix :
                (Value.tuple
                  ((readValues.set index target).take index)).loanSet ⊆
                  Λ := by
              rw [List.take_set_eq_take]
              exact Finset.Subset.trans
                (Value.tuple_loanSet_subset_of_mem
                  (fun x hx => List.mem_of_mem_take_self hx))
                hvalid
            rw [Finset.union_eq_left.mpr hother,
              Finset.union_eq_left.mpr hprefix]
            simpa [List.getElem_set, hi, hget] using hcomponentSub
          · exact .refl (by
              simp [List.getElem_set_ne (fun h => hji h.symm)])
      | _ => simp_all

private theorem Write.source_mutBorrow_of_target
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value}
    (hwrite :
      Write source Pi new
        (.mutBorrow k α₀ α τ_p current))
    (hPi : Pi ≠ []) :
    ∃ sourceCurrent,
      source = .mutBorrow k α₀ α τ_p sourceCurrent := by
  cases hwrite with
  | base hPi' hout => exact (hPi hPi').elim
  | derefMutBorrow hsource hpath hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Write.not_sharedBorrow_target_nonempty
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hwrite :
      Write source Pi new
        (.shrBorrow k P α₀ τ₀ α τ))
    (hPi : Pi ≠ []) :
    False := by
  cases hwrite with
  | base hPi' hout => exact hPi hPi'
  | _ => simp only [reduceCtorEq] at *

private theorem Write.mutBorrowLinked_freshSharedLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {root out accessed v_l : Value} {Pi : PathElems}
    {ℓ : LoanId} {α : Lifetime}
    (haccess : WriteRead root Pi accessed)
    (hwrite :
      Write root Pi (.shrLoan ℓ (some α) v_l) out)
    (hsource : root.MutBorrowLinked D Δ Γ Ω)
    (hvalue : v_l.MutBorrowLinked D Δ Γ Ω) :
    out.MutBorrowLinked D Δ Γ Ω := by
  intro Q k α₀ α' τ_p current hread
  rcases write_read_cases hwrite hread with
    ⟨hdisjoint, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, hPi, hsuffix, mid, hmid, hwriteMid⟩
  · exact hsource hreadSource
  · subst Q
    cases hreadNew with
    | shrLoan hv hP hinner =>
        injection hv
        subst_vars
        exact hvalue hinner
    | _ => simp only [reduceCtorEq] at *
  · have hprefix : Q <+: Pi := ⟨suffix, hPi.symm⟩
    have hne : Q ≠ Pi := by
      rintro rfl
      exact hsuffix (by simpa using hPi.symm)
    obtain ⟨sourceCurrent, hsourceEq⟩ :=
      hwriteMid.source_mutBorrow_of_target hsuffix
    subst mid
    exact hsource hmid

private theorem Write.sharedBorrowLinked_freshSharedLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    {root out accessed v_l : Value} {Pi : PathElems}
    {ℓ : LoanId} {α : Lifetime}
    (haccess : WriteRead root Pi accessed)
    (hwrite :
      Write root Pi (.shrLoan ℓ (some α) v_l) out)
    (hsource : root.SharedBorrowLinked D Δ Γ Ω)
    (hvalue : v_l.SharedBorrowLinked D Δ Γ Ω) :
    out.SharedBorrowLinked D Δ Γ Ω := by
  intro Q k P α₀ τ₀ α' τ hread
  rcases write_read_cases hwrite hread with
    ⟨hdisjoint, hreadSource⟩ |
    ⟨suffix, hQ, hreadNew⟩ |
    ⟨suffix, hPi, hsuffix, mid, hmid, hwriteMid⟩
  · exact hsource hreadSource
  · subst Q
    cases hreadNew with
    | shrLoan hv hP hinner =>
        injection hv
        subst_vars
        exact hvalue hinner
    | _ => simp only [reduceCtorEq] at *
  · have hprefix : Q <+: Pi := ⟨suffix, hPi.symm⟩
    have hne : Q ≠ Pi := by
      rintro rfl
      exact hsuffix (by simpa using hPi.symm)
    exact (hwriteMid.not_sharedBorrow_target_nonempty
      hsuffix).elim

private theorem list_split_at_shared
    {A : Type _} (xs : List A) (i : Nat) (a : A)
    (hget : xs[i]? = some a) :
    xs = xs.take i ++ a :: xs.drop (i + 1) := by
  have hlt : i < xs.length := by
    by_contra hnot
    rw [not_lt] at hnot
    rw [List.getElem?_eq_none hnot] at hget
    simp at hget
  have heq : xs[i] = a := by
    have hsome :=
      (List.getElem?_eq_getElem hlt).symm.trans hget
    exact Option.some.inj hsome
  have hdrop :
      xs.drop i = a :: xs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hlt, heq]
  conv_lhs =>
    rw [← List.take_append_drop i xs, hdrop]

private theorem BindingRetargets.reflAt {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {b : TypedBinder} {v : Value} {π : Path}
    (hread : EnvRead Ω π v) :
    BindingRetargets D Δ Γ Ω (b, v) (b, v) := by
  exact ⟨rfl, fun _ => rfl, Subtype.refl rfl,
    hwf.allLive_of_envRead hread,
    hwf.wellTyped_of_envRead hread,
    (hwf.wellTyped_of_envRead hread).mutLoanLinked,
    hwf.mutBorrowLinked_of_envRead hread,
    hwf.sharedBorrowLinked_of_envRead hread⟩

private theorem RetargetedBindings.reflFrom {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (pre suffix : List (TypedBinder × Value))
    (hbindings : Ω.bindings = pre ++ suffix)
    (Λ : Finset LoanId) :
    RetargetedBindings D Δ Γ Ω Λ suffix suffix := by
  induction suffix generalizing pre Λ with
  | nil =>
      exact RetargetedBindings.nil
  | cons entry tail ih =>
      obtain ⟨b, v⟩ := entry
      have hget :
          Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hlook : Ω.lookup pre.length = some v := by
        unfold Env.lookup
        rw [hget]
        rfl
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base hlook (Read.base rfl rfl)
      have htailBindings :
          Ω.bindings =
            (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      cases hb : b.binder with
      | anon =>
          exact RetargetedBindings.anon hb
            (BindingRetargets.reflAt hwf hread)
            (ih (pre ++ [(b, v)]) htailBindings Λ)
      | named x =>
          exact RetargetedBindings.named hb
            (BindingRetargets.reflAt hwf hread)
            (Subtype.refl rfl)
            (ih (pre ++ [(b, v)]) htailBindings
              (Λ ∪ v.loanSet))

private theorem RetargetedBindings.updateNamed {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {b : TypedBinder} {old out : Value}
    {x : String}
    (hget : Ω.bindings[i]? = some (b, old))
    (hb : b.binder = .named x)
    (hsub : Subtype D Δ Γ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes Γ out)
    (hwfOut : Value.WellFormed D Δ Γ out)
    (hmutOut : out.MutBorrowLinked D Δ Γ Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ Γ Ω) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings (Ω.update i out).bindings := by
  let pre := Ω.bindings.take i
  let tail := Ω.bindings.drop (i + 1)
  have hsplit :
      Ω.bindings = pre ++ (b, old) :: tail := by
    exact list_split_at_shared Ω.bindings i (b, old) hget
  have hlook : Ω.lookup i = some old := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hreadOld : EnvRead Ω ⟨i, []⟩ old :=
    EnvRead.base hlook (Read.base rfl rfl)
  have htargetRel :
      BindingRetargets D Δ Γ Ω (b, old) (b, out) := by
    refine ⟨rfl, ?_, hsub, halOut, hwfOut,
      hwfOut.mutLoanLinked, hmutOut, hsharedOut⟩
    intro hAnon
    rw [hb] at hAnon
    cases hAnon
  have htail :
      RetargetedBindings D Δ Γ Ω
        (Ω.loanSet ∪ out.loanSet) tail tail := by
    apply RetargetedBindings.reflFrom hwf
      (pre ++ [(b, old)]) tail
    simpa [List.append_assoc] using hsplit
  have hselected :
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        ((b, old) :: tail) ((b, out) :: tail) :=
    RetargetedBindings.named hb htargetRel hsub htail
  have hprefix :
      ∀ (before front : List (TypedBinder × Value)),
        Ω.bindings =
          before ++ front ++ (b, old) :: tail →
        RetargetedBindings D Δ Γ Ω Ω.loanSet
          (front ++ (b, old) :: tail)
          (front ++ (b, out) :: tail) := by
    intro before front
    induction front generalizing before with
    | nil =>
        intro hbindings
        exact hselected
    | cons entry rest ih =>
        intro hbindings
        obtain ⟨b₀, v₀⟩ := entry
        have hget₀ :
            Ω.bindings[before.length]? =
              some (b₀, v₀) := by
          rw [hbindings]
          simp
        have hlook₀ :
            Ω.lookup before.length = some v₀ := by
          unfold Env.lookup
          rw [hget₀]
          rfl
        have hread₀ :
            EnvRead Ω ⟨before.length, []⟩ v₀ :=
          EnvRead.base hlook₀ (Read.base rfl rfl)
        have hrestBindings :
            Ω.bindings =
              (before ++ [(b₀, v₀)]) ++
                rest ++ (b, old) :: tail := by
          simpa [List.append_assoc] using hbindings
        have hrest :=
          ih (before ++ [(b₀, v₀)]) hrestBindings
        have hsubset : v₀.loanSet ⊆ Ω.loanSet :=
          hread₀.loanSet_subset
        have hctx :
            Ω.loanSet ∪ v₀.loanSet = Ω.loanSet :=
          Finset.union_eq_left.mpr hsubset
        cases hb₀ : b₀.binder with
        | anon =>
            exact RetargetedBindings.anon hb₀
              (BindingRetargets.reflAt hwf hread₀)
              hrest
        | named y =>
            apply RetargetedBindings.named hb₀
              (BindingRetargets.reflAt hwf hread₀)
              (Subtype.refl rfl)
            simpa [hctx] using hrest
  have hrelation :=
    hprefix [] pre (by simpa [pre, tail] using hsplit)
  have hlt : i < Ω.bindings.length := by
    by_contra hnot
    rw [not_lt] at hnot
    rw [List.getElem?_eq_none hnot] at hget
    simp at hget
  have hpreLength : pre.length = i := by
    simp [pre, List.length_take, Nat.min_eq_left hlt.le]
  have henv :
      Ω = ⟨pre ++ (b, old) :: tail⟩ := by
    cases Ω
    congr
  have hupdate :
      (Ω.update i out).bindings =
        pre ++ (b, out) :: tail := by
    rw [henv, ← hpreLength, Env.update_prefix_head]
  rw [hsplit, hupdate]
  exact hrelation

private theorem sharedLoan_write_retargetedBindings {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v_a v_l : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a ⟨i, Pi⟩)
    (hsub : Subtype D Δ Γ Ω.loanSet v_a v_l)
    (hal_l : Value.AllValidLifetimes Γ v_l)
    (hmut_l : v_l.MutBorrowLinked D Δ Γ Ω)
    (hshared_l : v_l.SharedBorrowLinked D Δ Γ Ω)
    (hα : BC.LftLive Γ α)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.shrLoan ℓ (some α) v_l) Ω')
    (hnoBot : PathElem.bot ∉ Pi)
    (hnoVar : PathElem.var ∉ Pi)
    (hpath : Env.UnfoldedPath Ω ⟨i, Pi⟩) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadA⟩ :=
        placeEval_shared_read hclosed hpe rfl
          (EnvRead.base hlook (.base rfl rfl)) (by simp)
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          change Ω.lookup i = some old at hlook'
          obtain rfl : old = _ :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst hΩ
          obtain ⟨binding, hget⟩ :
              ∃ binding,
                Ω.bindings[i]? = some (binding, old) := by
            have hlookup := hlook
            unfold Env.lookup at hlookup
            rcases hentry : Ω.bindings[i]? with
              _ | ⟨binding, value⟩
            · rw [hentry] at hlookup
              simp at hlookup
            · rw [hentry] at hlookup
              simp only [Option.map_some] at hlookup
              injection hlookup with hvalue
              subst value
              exact ⟨binding, rfl⟩
          have hb : binding.binder = .named p.var := by
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hnamed, hbefore⟩ := hfind
            have hentry :=
              Option.some.inj
                ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hnamed
            simpa using hnamed
          have hrootRead : EnvRead Ω ⟨i, []⟩ old :=
            EnvRead.base hlook (Read.base rfl rfl)
          have hrootSub : Subtype D Δ Γ Ω.loanSet old out :=
            hreadA.write_freshSharedLoan_subtype
              hwriteValue hsub hrootRead.loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot hnoVar (hpath old hlook)
          have hwfOut : out.WellFormed D Δ Γ :=
            (hwf.wellTyped_of_envRead hrootRead).subtype hwf.declsWf
              hrootSub
          have halOut : out.AllValidLifetimes Γ :=
            Value.AllValidLifetimes.write
              (hwf.allLive_of_envRead hrootRead)
              hwriteValue
              ⟨by simpa [BC.LftLiveOpt] using hα, hal_l⟩
          have hmutOut : out.MutBorrowLinked D Δ Γ Ω :=
            hwriteValue.mutBorrowLinked_freshSharedLoan
              hreadA
              (hwf.mutBorrowLinked_of_envRead hrootRead)
              hmut_l
          have hsharedOut : out.SharedBorrowLinked D Δ Γ Ω :=
            hwriteValue.sharedBorrowLinked_freshSharedLoan
              hreadA
              (hwf.sharedBorrowLinked_of_envRead hrootRead)
              hshared_l
          exact RetargetedBindings.updateNamed hwf hget hb
            hrootSub halOut hwfOut hmutOut hsharedOut

theorem sharedLoan_write_preserves {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v_a v_l : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a ⟨i, Pi⟩)
    (hsub : Subtype D Δ Γ Ω.loanSet v_a v_l)
    (hal_l : Value.AllValidLifetimes Γ v_l)
    (hmut_l : v_l.MutBorrowLinked D Δ Γ Ω)
    (hshared_l : v_l.SharedBorrowLinked D Δ Γ Ω)
    (hα : BC.LftLive Γ α)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.shrLoan ℓ (some α) v_l) Ω')
    (hunfolded : Env.UnfoldedPath Ω ⟨i, Pi⟩) :
    PathElem.bot ∉ Pi →
    PathElem.var ∉ Pi →
    Env.WellFormedAndLive D Δ Γ Ω' := by
  intro hnoBot hnoVar
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadA⟩ :=
        placeEval_shared_read hclosed hpe rfl
          (EnvRead.base hlook (.base rfl rfl)) (by simp)
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          change Ω.lookup i = some old at hlook'
          obtain rfl : old = _ :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst hΩ
          obtain ⟨binding, hget⟩ :
              ∃ binding,
                Ω.bindings[i]? = some (binding, old) := by
            have hlookup := hlook
            unfold Env.lookup at hlookup
            rcases hentry : Ω.bindings[i]? with
              _ | ⟨binding, value⟩
            · rw [hentry] at hlookup
              simp at hlookup
            · rw [hentry] at hlookup
              simp only [Option.map_some] at hlookup
              injection hlookup with hvalue
              subst value
              exact ⟨binding, rfl⟩
          have hb : binding.binder = .named p.var := by
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hnamed, hbefore⟩ := hfind
            have hentry :=
              Option.some.inj
                ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hnamed
            simpa using hnamed
          have hrootRead : EnvRead Ω ⟨i, []⟩ old :=
            EnvRead.base hlook (Read.base rfl rfl)
          have hrootSub : Subtype D Δ Γ Ω.loanSet old out :=
            hreadA.write_freshSharedLoan_subtype
              hwriteValue hsub hrootRead.loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot hnoVar (hunfolded old hlook)
          have hwfOut : out.WellFormed D Δ Γ :=
            (hwf.wellTyped_of_envRead hrootRead).subtype hwf.declsWf hrootSub
          have halOut : out.AllValidLifetimes Γ :=
            Value.AllValidLifetimes.write
              (hwf.allLive_of_envRead hrootRead)
              hwriteValue
              ⟨by simpa [BC.LftLiveOpt] using hα, hal_l⟩
          have hmutOut : out.MutBorrowLinked D Δ Γ Ω :=
            hwriteValue.mutBorrowLinked_freshSharedLoan
              hreadA
              (hwf.mutBorrowLinked_of_envRead hrootRead)
              hmut_l
          have hsharedOut : out.SharedBorrowLinked D Δ Γ Ω :=
            hwriteValue.sharedBorrowLinked_freshSharedLoan
              hreadA
              (hwf.sharedBorrowLinked_of_envRead hrootRead)
              hshared_l
          have hbindings :=
            RetargetedBindings.updateNamed hwf hget hb
              hrootSub halOut hwfOut hmutOut hsharedOut
          exact hbindings.wellFormedAndLive hwf.declsWf hwf

theorem Env.AnonDroppable.write_place_shared {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v new : Value} {π : Path}
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v π)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.AnonDroppable D Δ Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ :=
        placeEval_shared_read hclosed hpe rfl
          (EnvRead.base hlook (.base rfl rfl)) (by simp)
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hb : b.binder = .named p.var := by
            rw [Env.findVarPos,
              List.findIdx?_eq_some_iff_getElem] at hfind
            obtain ⟨hlt, hnamed, hbefore⟩ := hfind
            have hentry :=
              Option.some.inj
                ((List.getElem?_eq_getElem hlt).symm.trans hget)
            rw [hentry] at hnamed
            simpa using hnamed
          intro b' v' hmem hAnon
          apply hdrop
          · unfold Env.update at hmem
            rw [hget] at hmem
            exact List.mem_of_mem_set_named
              hget hb hmem hAnon
          · exact hAnon

end BorrowCheck.LLBCA

end
