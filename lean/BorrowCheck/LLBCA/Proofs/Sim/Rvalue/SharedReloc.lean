module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.LLBCA.Proofs.RetargetLinks
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedPlace
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedPathSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Write
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section


namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem List.take_set_eq_take {α : Type}
    (xs : List α) (i : Nat) (x : α) :
    (xs.set i x).take i = xs.take i := by
  induction xs generalizing i with
  | nil =>
      cases i with
      | zero => rfl
      | succ i => rfl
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

/-- Local two-family cycle closure supplies the actual root-local path. -/
private theorem placeEval_shared_read
    {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {capa : Capa}
    (hclosed : v.ClosedCycles)
    (hpe : PlaceEval Γ Ω π v P capa v' π') :
    capa = .noShrDeref →
    ∃ Pi : PathElems,
      π' = ⟨π.pos, π.projs ++ Pi⟩ ∧
      WriteRead v Pi v' := by
  exact hpe.noShrDeref_writeRead hclosed

/-- A `noShrDeref` place reads its value at exactly the place's own path. -/
theorem place_noShrDeref_envRead {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v ⟨i, Pi⟩) :
    EnvRead Ω ⟨i, Pi⟩ v := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hpath, hread⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨hpos, hprojs⟩ := hpath
      subst hpos
      subst hprojs
      exact EnvRead.base hlook hread.toRead

/-- A `.noShrDeref` place lies in the binding of its variable. -/
theorem place_noShrDeref_findVarPos {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v ⟨i, Pi⟩) :
    Ω.findVarPos p.var = some i := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hpath, -⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨hpos, -⟩ := hpath
      subst hpos
      exact hfind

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
        placeEval_shared_read (hclosed.root hlook) hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨hpos, hprojs⟩ := hpath
      subst hpos
      subst hprojs
      obtain ⟨out, hwrite⟩ :=
        read_write_exists hread.toRead new
      exact ⟨_, EnvWrite.base hlook hwrite rfl⟩

/-- The three hidden-loan alternatives of the `ToBC` inversions, refuted once
    the leading hidden shared loans have been peeled off (§2.4).

    Unlike `Sim/Paths/Access.lean`'s `∅`-indexed refutation, the shared-loan
    alternative is **not** refutable from well-formedness here: the
    `noShrDeref` descent enters shared loans, so the index is not `∅` and a
    hidden shared loan below a visible one is legal at `allowDead = false`. It
    is discharged by `Value.HiddenPeel.notHidden` instead — the descent enters
    such a loan and records the extra `loan` projection, which is exactly what
    `Value.RealizesPath` accounts for. -/
private theorem hidden_absurd_peeled {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Ω : Env} {π : Path} {v : Value} {τ : BC.Ty}
    (hclosed : Env.ClosedCycles Ω)
    (hnc : PathElem.cycle ∉ π.projs) (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ Α) (hal : Value.AllValidLifetimes Γ v)
    (hguard : ∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
      v ≠ .shrLoan false ℓ α u)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨ v.HiddenShrLoan τ ∨ v.ReservedImage τ)
    (hreserved : v.ReservedImage τ → False) :
    False := by
  rcases h with hhid | hcyc | ⟨ℓ_h, α_h, w_h, hv_h, -⟩ | hr
  · exact hiddenLoan_absurd hclosed hnc hread hwf hal (Or.inl hhid)
  · exact hiddenLoan_absurd hclosed hnc hread hwf hal (Or.inr hcyc)
  · exact hguard ℓ_h α_h w_h hv_h
  · exact hreserved hr

/-- The peel only crosses `loan` projections, so it cannot introduce a
    `cycle`. -/
private theorem peel_cycle_not_mem {pre : Path} {Pi_h : PathElems}
    {v w : Value} (hnc : PathElem.cycle ∉ pre.projs)
    (hpeel : Value.HiddenPeel v Pi_h w) :
    PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs := by
  intro hmem
  rcases List.mem_append.mp hmem with hmem | hmem
  · exact hnc hmem
  · exact absurd (hpeel.mem_loan _ hmem) (by simp)

/-- A lifetime live and nonempty in `Γ` is live and nonempty in `Env.hctx Γ Ω`. -/
private theorem BC.LftLiveNonempty.hctx_live {Γ : LftCtx} {Ω : Env} {α : Option Lifetime}
    (h : BC.LftLiveOpt Γ α) : BC.LftLiveOpt (Env.hctx Γ Ω) α := by
  cases α with
  | none => exact h.elim
  | some a => exact (Env.hctx_live_mem_iff Γ Ω a).mpr (.inl h)

/-- **BC `noShrDeref` access is matched by LLBCα place evaluation.**

    Unlike its `mut` counterpart (`placeEval_toBC_mut`) this descent *enters*
    shared loans, so the enclosing-shared-loan index `Α` grows and a **hidden**
    shared loan below a visible one is legal at `allowDead = false`. Such a loan
    is invisible to BC (`toBC`'s hidden-SL case) but `PlaceProj-Enter-SharedLoan`
    still records a `loan` projection for it, so the LLBCα path is strictly
    longer than `ι(Π)`. §2.4: the conclusion therefore no longer pins the path
    to `ι(Π)` — it produces a path that *realises* `Π` (`Value.RealizesPath`).
    The well-formedness premise is existential in `Α`, since the descent moves
    the index. -/
private theorem placeEval_toBC_noShrDeref {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hclosed : Env.ClosedCycles Ω)
    {σ : BC.Ty} {P : BC.Projs}
    {capa : BC.Capa} {τ : BC.Ty}
    {Pi : BC.PathElems}
    (hacc : BC.Ty.PlaceProj Γ σ P capa τ Pi) :
    capa = .noDerefShr → (∀ a ∈ σ.lifetimes, a ∉ Ω.hidden) →
    ∀ (v : Value) (pre : Path),
      EnvRead Ω pre v → PathElem.cycle ∉ pre.projs →
      (∃ Α : BC.LftSet, v.WellFormed D Δ (Env.hctx Γ Ω) Α) →
      v.AllValidLifetimes (Env.hctx Γ Ω) →
      v.ClosedCycles →
      v.toBC = σ →
      ∃ (v' : Value) (Pi_l : PathElems),
        PlaceEval (Env.hctx Γ Ω) Ω pre v P .noShrDeref v' ⟨pre.pos, pre.projs ++ Pi_l⟩ ∧
        v'.toBC = τ ∧ v.UnfoldedPath Pi_l ∧ v.RealizesPath Pi Pi_l ∧
        (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
          v' ≠ .shrLoan false ℓ α u) := by
  induction hacc with
  | base hP hτ hPi =>
      /- §2.4: the accessed value is peeled here too, so the result is never a
         hidden shared loan — BC would not see it, and every consumer inverts
         `ToBC` on the result. -/
      intro hcapa hnh v pre hrd hnc hwf hal hlocal hto
      subst hP
      subst hτ
      subst hPi
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel v
      refine ⟨w, Pi_h, ?_, hpeel.toBC hto,
        by simpa using hpeel.unfoldedPath (Value.UnfoldedPath.nil rfl),
        by simpa using hpeel.realizesPath (Value.RealizesPath.nil rfl rfl),
        hpeel.notHidden⟩
      refine hpeel.placeEval (by decide) ?_
      exact PlaceEval.base
        (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl rfl
  | derefBox hv hP hPi hinner ih =>
      intro hcapa hnh v pre hrd hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨Α_v, hwfv⟩ := hwf
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel v
      have hrdW := hpeel.envRead hrd
      have hncW :
          PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs :=
        peel_cycle_not_mem hnc hpeel
      have hwfW := hpeel.wellFormed hwfv
      have halW := hpeel.allValidLifetimes hal
      have hlocalW := hpeel.closedCycles hlocal
      have htoW := hpeel.toBC hto
      obtain ⟨inner, rfl, htoInner⟩ :=
        (toBC_box_inv hwfW.fnPtrShaped htoW).resolve_right
          (fun hhidden =>
            hidden_absurd_peeled hclosed hncW hrdW hwfW halW
              hpeel.notHidden hhidden (fun hr => hr.not_plain hwfW halW trivial))
      obtain ⟨out, Pi_l, hpe, htoOut, hup, hreal, hnh⟩ :=
        ih hcapa (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) inner ((⟨pre.pos, pre.projs ++ Pi_h⟩ : Path) ++ [PathElem.deref])
          (hrdW.append (Read.derefBox rfl rfl (.base rfl rfl)))
          (by simpa using hncW)
          ⟨Α_v, hwfW⟩ halW (hlocalW.child (e := .deref) trivial rfl) htoInner
      refine ⟨out, Pi_h ++ (PathElem.deref :: Pi_l), ?_,
        htoOut,
        hpeel.unfoldedPath (.step rfl rfl (by simp) hup),
        hpeel.realizesPath
          (Value.RealizesPath.step (by simp) rfl
            (by simp [Value.childAt, BC.PathElem.toLLBCA]) rfl hreal
            (by simp [Value.ImagePathStep])),
        hnh⟩
      refine hpeel.placeEval (by decide) ?_
      simpa [List.append_assoc] using
        PlaceEval.derefBox
          (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl rfl hpe
  | derefMutBorrow hv hP hPi hallow hinner ih =>
      intro hcapa hnh v pre hrd hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨Α_v, hwfv⟩ := hwf
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel v
      have hrdW := hpeel.envRead hrd
      have hncW :
          PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs :=
        peel_cycle_not_mem hnc hpeel
      have hwfW := hpeel.wellFormed hwfv
      have halW := hpeel.allValidLifetimes hal
      have hlocalW := hpeel.closedCycles hlocal
      have htoW := hpeel.toBC hto
      rcases toBC_mutBorrow_inv (α := some _) hwfW.fnPtrShaped htoW with
        ⟨k, α₀, τ₀, current, rfl, htoCurrent⟩ |
        ⟨τ_p_0, τ_c_0, v?, rfl⟩ | ⟨ℓ, A, τ_p_0, τ_c_0, v_c, rfl⟩ | ⟨_, _, _, _, rfl⟩ | hhidden
      · obtain ⟨out, Pi_l, hpe, htoOut, hup, hreal, hnh⟩ :=
          ih hcapa (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) current ((⟨pre.pos, pre.projs ++ Pi_h⟩ : Path) ++ [PathElem.deref])
            (hrdW.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (by simpa using hncW)
            ⟨_, hwfW.2.2.2.1⟩ halW.2.2.2.2
            (hlocalW.child (e := .deref) trivial rfl) htoCurrent
        refine ⟨out, Pi_h ++ (PathElem.deref :: Pi_l), ?_,
          htoOut,
          hpeel.unfoldedPath (.step rfl rfl (by simp) hup),
          hpeel.realizesPath
            (Value.RealizesPath.step (by simp) rfl
              (by simp [Value.childAt, BC.PathElem.toLLBCA]) rfl hreal
              (by simp [Value.ImagePathStep])),
        hnh⟩
        refine hpeel.placeEval (by decide) ?_
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow
            (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl rfl
            (Or.inr (Or.inr rfl)) hpe
      · have hnone :=
          hwfW.deadMutBorrow_lifetime_eq_none halW
        simp at hnone
      · /- A cyclic mutable borrow is a dead borrow: its lifetime is dead by
           well-formedness and live by `Value.AllValidLifetimes`. -/
        exact (hwfW.2.1.not_live (BC.LftValid_some.mp halW.1)).elim
      · exact (hwfW.2.2.2.2.2.2.not_live (BC.LftValid_some.mp halW.2.1)).elim
      · exact
          (hidden_absurd_peeled hclosed hncW hrdW hwfW halW
            hpeel.notHidden hhidden (fun hr => hr.not_mutBorrow hwfW halW hlocalW)).elim
  | derefShrBorrow hv hP hPi hallow hinner ih =>
      intro hcapa
      subst hcapa
      rcases hallow with hallow | ⟨β, hallow, hle⟩
      · cases hallow
      · cases hallow
  | enterMutLoan hv hdead hP hPi hinner ih =>
      intro hcapa hnh v pre hrd hnc hwf hal hlocal hto
      subst hcapa
      subst hv
      subst hP
      subst hPi
      obtain ⟨Α_v, hwfv⟩ := hwf
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel v
      have hrdW := hpeel.envRead hrd
      have hncW :
          PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs :=
        peel_cycle_not_mem hnc hpeel
      have hwfW := hpeel.wellFormed hwfv
      have halW := hpeel.allValidLifetimes hal
      have hlocalW := hpeel.closedCycles hlocal
      have htoW := hpeel.toBC hto
      rcases toBC_mutLoan_inv hwfW.fnPtrShaped htoW with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨ℓ, A, α, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨α', v_inner, rfl, -, htoInner⟩ | hhidden
      · obtain rfl := BC.LftVar.monadLift_eq_some_free.mp hα
        exact (BC.LftDead.hctx_iff.mpr (BC.LftDead.extend_nil_of_not_mem hdead fun b hb => by
          cases hb
          exact hnh _ (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
          |>.not_live halW.2.1).elim
      · /- A *visible* cyclic mutable loan has an optional lifetime, so the
           dead/live clash is unavailable; WF-CYCLE refutes it instead. -/
        exact (hclosed.cyclicMutLoan_absurd hncW hrdW).elim
      · obtain rfl := BC.LftVar.monadLift_eq_some_free.mp hα
        exact (BC.LftDead.hctx_iff.mpr (BC.LftDead.extend_nil_of_not_mem hdead fun b hb => by
          cases hb
          exact hnh _ (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
          |>.not_live halW.2.1).elim
      · obtain ⟨out, Pi_l, hpe, htoOut, hup, hreal, hnh⟩ :=
          ih rfl (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) v_inner ((⟨pre.pos, pre.projs ++ Pi_h⟩ : Path) ++ [PathElem.loan])
            (hrdW.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
            (by simpa using hncW)
            ⟨Α_v, hwfW⟩ halW.2 (hlocalW.child (e := .loan) trivial rfl) htoInner
        refine ⟨out, Pi_h ++ (PathElem.loan :: Pi_l), ?_,
          htoOut,
          hpeel.unfoldedPath (.step rfl rfl (by simp) hup),
          hpeel.realizesPath
            (Value.RealizesPath.step (by simp) rfl
              (by simp [Value.childAt, BC.PathElem.toLLBCA]) rfl hreal
              (by simp [Value.ImagePathStep])),
        hnh⟩
        refine hpeel.placeEval (by decide) ?_
        simpa [List.append_assoc] using
          PlaceEval.enterFakeMutLoan
            (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl hpe
      · exact
          (hidden_absurd_peeled hclosed hncW hrdW hwfW halW
            hpeel.notHidden hhidden (fun hr => hr.not_dead_mutLoan hwfW halW
              (BC.LftDead.hctx_iff.mpr (BC.LftDead.extend_nil_of_not_mem hdead fun b hb => by
                subst hb
                exact hnh _ (by
                  simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))))).elim
  | enterResLoan hv hl hk hP hPi hinner ih =>
      intro hcapa hnh v pre hrd hnc hwf hal hlocal hto
      subst hcapa
      subst hv
      subst hP
      subst hPi
      obtain ⟨Α_v, hwfv⟩ := hwf
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel v
      have hrdW := hpeel.envRead hrd
      have hncW :
          PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs :=
        peel_cycle_not_mem hnc hpeel
      have hwfW := hpeel.wellFormed hwfv
      have halW := hpeel.allValidLifetimes hal
      have hlocalW := hpeel.closedCycles hlocal
      have htoW := hpeel.toBC hto
      obtain ⟨a, rfl, ℓ, a₀, current, vis, b₀, b, f₀, ts, rfl, hβ, hcurrent, hlatest⟩ :=
        Value.toBC_liveResLoan_inv hwfW halW hlocalW hpeel.notHidden htoW
          (BC.LftLiveNonempty.hctx_live hl)
      obtain ⟨out, Pi_l, hpe, htoOut, hup, hreal, hnh⟩ :=
        ih rfl (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) current ((⟨pre.pos, pre.projs ++ Pi_h⟩ : Path) ++ [PathElem.loan])
          (hrdW.append (Read.resLoan rfl rfl (.base rfl rfl)))
          (by simpa using hncW) ⟨_, hwfW.2.2.2.1⟩ halW.2.2.2.2.1
          (hlocalW.child (e := .loan) trivial rfl) hcurrent
      refine ⟨out, Pi_h ++ (PathElem.loan :: Pi_l), ?_, htoOut,
        hpeel.unfoldedPath (.step rfl rfl (by simp) hup),
        hpeel.realizesPath
          (.step (by simp) rfl (by simp [Value.childAt, BC.PathElem.toLLBCA])
            rfl hreal (by simp [Value.ImagePathStep])), hnh⟩
      refine hpeel.placeEval (by decide) ?_
      simpa [List.append_assoc] using
        PlaceEval.enterReservedLoan
          (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl
          (.inr (.inr (.inl rfl))) hpe
  | enterShrLoan hv hk hP hPi hinner ih =>
      /- §2.4: the hidden-shared-loan alternative of `toBC_shrLoan_inv` is **not**
         refutable from well-formedness here — below a visible shared loan `Α` is
         nonempty and such a loan is legal — so it is peeled off instead, and the
         `loan` projections it costs are recorded by `Value.RealizesPath`. -/
      intro hcapa hnh v pre hrd hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨Α_v, hwfv⟩ := hwf
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel v
      have hrdW := hpeel.envRead hrd
      have hncW :
          PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs :=
        peel_cycle_not_mem hnc hpeel
      have hwfW := hpeel.wellFormed hwfv
      have halW := hpeel.allValidLifetimes hal
      have hlocalW := hpeel.closedCycles hlocal
      have htoW := hpeel.toBC hto
      obtain ⟨α', -, k, inner, rfl, htoInner⟩ :=
        (toBC_shrLoan_inv_lftVar hwfW.fnPtrShaped htoW).resolve_right
          (fun hhidden =>
            hidden_absurd_peeled hclosed hncW hrdW hwfW halW
              hpeel.notHidden hhidden (fun hr => hr.not_plain hwfW halW trivial))
      simp only [Value.WellFormed, if_true] at hwfW
      obtain ⟨out, Pi_l, hpe, htoOut, hup, hreal, hnh⟩ :=
        ih hcapa (fun a ha => hnh a (by simp [BC.Ty.lifetimes, ha])) inner ((⟨pre.pos, pre.projs ++ Pi_h⟩ : Path) ++ [PathElem.loan])
          (hrdW.append (Read.shrLoan rfl rfl (.base rfl rfl)))
          (by simpa using hncW)
          ⟨_, hwfW.2⟩ halW.2 (hlocalW.child (e := .loan) trivial rfl) htoInner
      refine ⟨out, Pi_h ++ (PathElem.loan :: Pi_l), ?_,
        htoOut,
        hpeel.unfoldedPath (.step rfl rfl (by simp) hup),
        hpeel.realizesPath
          (Value.RealizesPath.step (by simp) rfl
            (by simp [Value.childAt, BC.PathElem.toLLBCA]) rfl hreal
            (by simp [Value.ImagePathStep])),
        hnh⟩
      refine hpeel.placeEval (by decide) ?_
      simpa [List.append_assoc] using
        PlaceEval.enterSharedLoan
          (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl
          (by decide) hpe
  | fieldTuple hv hlookup hP hPi hinner ih =>
      rename_i sourceType componentType targetType types fieldIndex
        projs rest pathElems innerPath capa
      intro hcapa hnh v pre hrd hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨Α_v, hwfv⟩ := hwf
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel v
      have hrdW := hpeel.envRead hrd
      have hncW :
          PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs :=
        peel_cycle_not_mem hnc hpeel
      have hwfW := hpeel.wellFormed hwfv
      have halW := hpeel.allValidLifetimes hal
      have hlocalW := hpeel.closedCycles hlocal
      have htoW := hpeel.toBC hto
      obtain ⟨vs, rfl, hlen, htos⟩ :=
        (toBC_tuple_inv hwfW.fnPtrShaped htoW).resolve_right
          (fun hhidden =>
            hidden_absurd_peeled hclosed hncW hrdW hwfW halW
              hpeel.notHidden hhidden (fun hr => hr.not_plain hwfW halW trivial))
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hiVs : fieldIndex < vs.length := by omega
      have htoComponent := htos fieldIndex hiVs hi
      rw [hget] at htoComponent
      obtain ⟨out, Pi_l, hpe, htoOut, hup, hreal, hnh⟩ :=
        ih hcapa (fun a ha => hnh a (by
            simp only [BC.Ty.lifetimes]
            exact BC.Tys.lifetimes_subset_foldl (List.mem_of_getElem? hlookup) ha))
          vs[fieldIndex]
          ((⟨pre.pos, pre.projs ++ Pi_h⟩ : Path) ++ [PathElem.field fieldIndex])
          (hrdW.append (Read.fieldTuple rfl
            (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
          (by simpa using hncW)
          ⟨Α_v, Values.WellFormed.get hwfW fieldIndex hiVs⟩
          (Values.AllValidLifetimes.get halW fieldIndex hiVs)
          (hlocalW.child (e := .field fieldIndex) trivial
            (by simp [Value.childAt, List.getElem?_eq_getElem hiVs]))
          htoComponent
      refine ⟨out, Pi_h ++ (PathElem.field fieldIndex :: Pi_l), ?_,
        htoOut,
        hpeel.unfoldedPath
          (.step rfl (by simp [Value.childAt, List.getElem?_eq_getElem hiVs])
            (by simp) hup),
        hpeel.realizesPath
          (Value.RealizesPath.step (by simp) rfl
            (by simp [Value.childAt, BC.PathElem.toLLBCA,
              List.getElem?_eq_getElem hiVs]) rfl hreal (by simp [Value.ImagePathStep])),
        hnh⟩
      refine hpeel.placeEval (by decide) ?_
      simpa [List.append_assoc] using
        PlaceEval.fieldTuple
          (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl
          (List.getElem?_eq_getElem hiVs) rfl hpe
  | @fieldCons v τ' υ_f T n τs υs f ps P ps' Pi k
      hv hlookup hP hPi hinner ih =>
      intro hcapa hnh w₀ pre hrd hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      obtain ⟨Α_v, hwfv⟩ := hwf
      obtain ⟨Pi_h, w, hpeel⟩ := Value.exists_hiddenPeel w₀
      have hrdW := hpeel.envRead hrd
      have hncW :
          PathElem.cycle ∉ (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path).projs :=
        peel_cycle_not_mem hnc hpeel
      have hwfW := hpeel.wellFormed hwfv
      have halW := hpeel.allValidLifetimes hal
      have hlocalW := hpeel.closedCycles hlocal
      have htoW := hpeel.toBC hto
      obtain ⟨αs?, ws, ηs, ζ, φ, rfl, hlen, htos⟩ :=
        (toBC_cons_inv hwfW.fnPtrShaped htoW).resolve_right
          (fun hhidden =>
            hidden_absurd_peeled hclosed hncW hrdW hwfW halW
              hpeel.notHidden hhidden (fun hr => hr.not_plain hwfW halW trivial))
      have hnone : αs? = none := by
        obtain ⟨Td, hd, hshape, _⟩ := hwfW
        exact hshape.mp rfl
      subst αs?
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hiWs : f < ws.length := by omega
      have htoComponent := htos f hiWs hi
      rw [hget] at htoComponent
      obtain ⟨out, Pi_l, hpe, htoOut, hup, hreal, hnh⟩ :=
        ih hcapa (fun a ha => hnh a (by
            simp only [BC.Ty.lifetimes]
            exact BC.Tys.lifetimes_subset_foldl (List.mem_of_getElem? hlookup) ha)) ws[f] ((⟨pre.pos, pre.projs ++ Pi_h⟩ : Path) ++ [PathElem.field f])
          (hrdW.append (Read.fieldAdt rfl
            (List.getElem?_eq_getElem hiWs) rfl (.base rfl rfl)))
          (by simpa using hncW)
          ⟨Α_v, Values.WellFormed.get hwfW.adt_values f hiWs⟩
          (Values.AllValidLifetimes.get halW.2 f hiWs)
          (hlocalW.child (e := .field f) trivial
            (by simp [Value.childAt, List.getElem?_eq_getElem hiWs]))
          htoComponent
      refine ⟨out, Pi_h ++ (PathElem.field f :: Pi_l), ?_,
        htoOut,
        hpeel.unfoldedPath
          (.step rfl (by simp [Value.childAt, List.getElem?_eq_getElem hiWs])
            (fun hv _ => by
              injection hv with _ hn hc _ _ _
              subst hn
              subst hc
              exact rfl) hup),
        hpeel.realizesPath
          (Value.RealizesPath.step (by simp) rfl
            (by simp [Value.childAt, BC.PathElem.toLLBCA,
              List.getElem?_eq_getElem hiWs]) rfl hreal (by simp [Value.ImagePathStep])),
        hnh⟩
      refine hpeel.placeEval (by decide) ?_
      simpa [List.append_assoc] using
        PlaceEval.fieldAdt
          (Ω := Ω) (π := (⟨pre.pos, pre.projs ++ Pi_h⟩ : Path)) rfl
          (List.getElem?_eq_getElem hiWs) rfl hpe

/-- **§2.4.** The LLBCα path is no longer `ι(Π)`: it is produced by the
    conclusion, together with the fact that it *realises* `Π` in the root
    binding (`Value.RealizesPath`). The realisation is stated over every
    position because the LLBCα position `i_l` is only produced here. -/
theorem access_toBC_noShrDeref {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Ty} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hbc :
      BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr τ
        ⟨i_r, Pi⟩) :
    ∃ (v : Value) (i_l : Nat) (Pi_l : PathElems),
      Place Γ Ω p .noShrDeref v ⟨i_l, Pi_l⟩ ∧
      v.toBC = τ ∧ Value.AllValidLifetimes (Env.hctx Γ Ω) v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩ ∧
      (∀ r, Ω.lookup i_l = some r → r.RealizesPath Pi Pi_l) ∧
      (∀ (ℓ : LoanId) (α : Option Lifetime) (u : Value),
        v ≠ .shrLoan false ℓ α u) := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨hpos, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, root, hfind_l, hlook_l, htoEq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨entry, hentry, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook_l
      have halRoot : root.AllValidLifetimes (Env.hctx Γ Ω) :=
        Value.AllValidLifetimes.hctx_iff.mpr <| Value.AllValidLifetimes.hctx_iff.mp <|
          hvalue ▸ hwf.allLive entry
          (List.mem_of_getElem? hentry)
      have hwfRoot : root.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
        hvalue ▸ hwf.bindingsWf entry
          (List.mem_of_getElem? hentry)
      have htoRoot := htoEq
      have hnhRoot : ∀ a ∈ root.toBC.lifetimes, a ∉ Ω.hidden :=
        hhw.not_mem_named (Env.named_mem_of_findVarPos hfind_l hlook_l)
      obtain ⟨v, Pi_l, hpe, htoV, hup, hreal, hnh⟩ :=
        placeEval_toBC_noShrDeref
          hclosed hacc rfl (htoRoot ▸ hnhRoot) root ⟨i_l, []⟩
          (EnvRead.base hlook_l (.base rfl rfl)) (by simp)
          ⟨∅, hwfRoot⟩ halRoot (hclosed.root hlook_l) htoRoot
      obtain ⟨Pi', hpath', hread⟩ :=
        placeEval_shared_read (hclosed.root hlook_l) hpe rfl
      refine ⟨v, i_l, Pi_l,
        Place.base hfind_l hlook_l (by
          simpa using hpe.changeCtx_of_ne_deref (Γ' := Env.hctx Γ Ω) (fun _ h => by cases h)),
        htoV, Value.AllValidLifetimes.read halRoot hread.toRead, ?_, ?_, hnh⟩
      · intro r hr
        have : r = root :=
          Option.some.inj (hr.symm.trans hlook_l)
        subst this
        exact hup
      · intro r hr
        have : r = root :=
          Option.some.inj (hr.symm.trans hlook_l)
        subst this
        exact hreal

/-- **§2.4.** `hreal` replaces the old `ι(Π)` pinning: the LLBCα path only has
    to *realise* the BC path in the root binding this write goes through. -/
theorem envWrite_toBC_noShrDeref
    {Γ : LftCtx} {Ω Ω_l' : Env}
    {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems} {Pi_l : PathElems}
    {v new : Value} {τ nt : BC.Ty}
    (hclosed : Env.ClosedCycles Ω)
    (hreal : ∀ r, Ω.lookup i_l = some r → r.RealizesPath Pi Pi_l)
    (hpl : Place Γ Ω p .noShrDeref v ⟨i_l, Pi_l⟩)
    (hacc :
      BC.Env.PlaceProj Γ Ω.toBC p .noDerefShr τ
        ⟨i_r, Pi⟩)
    (hwrite : EnvWrite Ω ⟨i_l, Pi_l⟩ new Ω_l')
    (hwriteBC :
      BC.Env.Write Ω.toBC ⟨i_r, Pi⟩ nt Ω_r')
    (htoNew : new.toBC = nt) :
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
            placeEval_shared_read (hclosed.root hlook_l) hpe rfl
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
                  have htoOld : root.toBC = σ := htoEq
                  have htoOut :=
                    write_toBC_along_access haccInner
                      (Or.inr rfl) htoOld htoNew
                      hread_l hwrite_l hwrite_r
                      (hreal root hlook)
                  obtain ⟨b_l, hget_l, hbval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wl
                  obtain ⟨b_r, hget_r, hbrval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wr
                  obtain ⟨x_r, old_r⟩ := b_r
                  subst hbval
                  subst hbrval
                  have hx : x_r = p.var := by
                    rw [BC.Env.pos,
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
                  have hget_lc :
                      Ω.curFrame.bindings[i_l]? = some b_l := by
                    rw [Env.curFrame_bindings_getElem?_of_findVarPos hfind_l]
                    exact hget_l
                  have hupdate :=
                    bindingsToBC_update htoOut
                      hfind_l hget_lc hfind_r hget_r
                  have hget_r' :
                      (bindingsToBC Ω.curFrame.bindings)[i_r]? =
                        some (p.var, old_r) := hget_r
                  unfold Env.toBC
                  rw [Env.curFrame_bindings_update Ω i_l out_l hget_lc]
                  unfold BC.Env.update
                  simp only [hget_r']
                  exact congrArg BC.Env.mk hupdate

private theorem WriteRead.write_freshSharedLoan_subtype {Δ : TyVarCtx}
    {Γ : LftCtx} {root accessed out v_l : Value}
    {Pi : PathElems} {Α : BC.LftSet} {Λ : Finset LoanId}
    {ℓ : LoanId} {α : Lifetime}
    (hread : WriteRead root Pi accessed)
    (hwrite :
      Write root Pi (.shrLoan true ℓ (some α) v_l) out)
    (hsub : Subtype D Δ Γ ∅ Λ accessed v_l)
    (hvalid : root.loanSet ⊆ Λ)
    (hfresh : ℓ ∉ Λ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hnoBot : PathElem.bot ∉ Pi)
    (hnoVar : PathElem.var ∉ Pi)
    (hpath : root.UnfoldedPath Pi)
    (hsupport : root.ImageSupportedPath Pi)
    /- §2.4: a *hidden* shared loan on the write path is legal, and rebuilding
       it needs `Subtype-SharedLoan`'s target-side side condition. That
       condition is exactly the hidden-shared-loan clause of
       `Value.WellFormed`, at the very index the induction threads, so it is
       supplied by the root's well-formedness rather than excluded. -/
    (hwfRoot : root.WellFormed D Δ Γ Α) :
    Subtype D Δ Γ Α Λ root out := by
  generalize hnew :
    Value.shrLoan true ℓ (some α) v_l = new at hwrite
  induction hwrite generalizing accessed Λ v_l Α with
  | ifThenElse hroot hPi hout hinner ih =>
      subst hroot; subst hPi
      cases hread with
      | ifThenElse hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hhead hrest
          subst hrest
          have hchild := ih hreadInner hsub hvalid hfresh hfreshValue
            (by simpa using hnoBot) (by simpa using hnoVar)
            (hpath.tail rfl) (hsupport.tail rfl) hwfRoot.1 rfl
          exact .ifThenElse rfl rfl hchild (.refl)
      | base hp hv => cases hp
      | derefBox hv | derefMutBorrow hv | shrLoan hv | fakeMutLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | virtualBottom hv | deadMutBorrow hv | deadShrBorrow hv
      | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv
  | @resLoan _ _ _ current current' res vis k a₀ b₀ b a p f ts P Q
      hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      subst hPi
      have himage := hsupport.imageStep (by intros; simp)
      have hreserved : res = true := by
        cases res with
        | false => simp [Value.ImagePathStep] at himage
        | true => rfl
      subst res
      cases hread with
      | resLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hhead hrest
          subst hrest
          rename_i current vis k a₀ b₀ b a p f ts
          have hk : k ∈ Λ := hvalid (by simp [Value.loanSet, Value.loans])
          have hvalidInner : current.loanSet ⊆ Λ := by
            intro j hj
            apply hvalid
            simp only [Value.loanSet, Value.loans, List.toFinset_cons, Finset.mem_insert]
            exact Or.inr (by simpa only [Value.loanSet] using hj)
          have hinnerSub := ih hreadInner hsub hvalidInner hfresh hfreshValue
            (by simpa using hnoBot) (by simpa using hnoVar) (hpath.tail rfl)
            (hsupport.tail rfl) hwfRoot.2.2.2.1 rfl
          refine .resLoan rfl rfl (.refl) (.refl) (.refl)
            ?_ (List.prefix_refl _) hwfRoot.2.2.2.2.2.2.1 ?_ ?_ ?_
            hwfRoot.2.2.2.2.2.2.2.2.1
          · simpa only [Finset.insert_eq_of_mem hk] using hinnerSub
          · intro he; cases he
          · intro he; cases he
          · intro he; cases he
      | _ => simp_all only [reduceCtorEq, List.cons_ne_nil]
  | activatedResLoan hroot hPi hout hwriteInner ih
  | activatedResBorrow hroot hPi hout hwriteInner ih
  | cyclicResLoan hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hPi
      have himage := hsupport.imageStep (by intros; simp)
      simp only [Value.ImagePathStep] at himage
  | base hPi hout =>
      subst hout
      cases hread with
      | base hPi' hvalue =>
          subst_vars
          refine Subtype.transRule
            (hsub.mono_alpha (Finset.empty_subset _)) ?_
          rw [Finset.union_eq_left.mpr hvalid]
          exact Subtype.shrLoanRight rfl rfl hfresh
            hfreshValue (by simp) (Subtype.refl rfl)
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
              (by simpa using hnoVar) (hpath.tail rfl)
              (hsupport.tail rfl)
              (by simpa only [Value.WellFormed] using hwfRoot) rfl)
      | _ => simp_all
  | @derefMutBorrow _ _ _ k α₀ α' τ_p_0 τ_p current
      current' _ _ hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | derefMutBorrow hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i current k α₀ α' τ_p_0 τ_p headEq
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
              (by simpa using hnoVar) (hpath.tail rfl)
              (hsupport.tail rfl)
              (by simpa only [Value.WellFormed] using hwfRoot.2.2.2.1) rfl
          exact Subtype.mutBorrow rfl rfl
            (BC.LftLe.refl) (BC.SubtypeM.refl)
            (by simpa [Finset.insert_eq_of_mem hk] using
              hinnerSub)
      | _ => simp_all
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
  | pinnedMutBorrow hroot hPi hout hwriteInner ih =>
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
            (BC.LftLe.refl)
            (ih hreadInner hsub hvalid hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar) (hpath.tail rfl)
              (hsupport.tail rfl)
              (by simpa only [Value.WellFormed] using hwfRoot) rfl)
      | _ => simp_all
  | bot hroot hPi hout hwriteInner ih
  | deadMutBorrow hroot hPi hout hwriteInner ih
  | deadShrBorrow hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | @shrLoan _ _ _ current current' visL k β _ _ hroot
      hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | shrLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          rename_i current visL k β headEq
          /- §2.4: the loan on the write path may be *hidden*. Its own
             `Value.WellFormed` clause is exactly `Subtype-SharedLoan`'s
             target-side side condition at the ambient index, so rebuilding the
             loan is possible either way. -/
          have hcond := hwfRoot.1
          have hinnerWf := hwfRoot.2
          have hk : k ∈ Λ := by
            exact hvalid (by
              simp [Value.loanSet, Value.loans])
          have hvalidInner : current.loanSet ⊆ Λ := by
            intro j hj
            exact hvalid (by
              rw [Value.loanSet_shrLoan]
              exact Finset.mem_insert_of_mem hj)
          have hinnerSub :=
            ih (Α := if visL then insert β Α else Α)
              hreadInner hsub hvalidInner hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar) (hpath.tail rfl)
              (hsupport.tail rfl)
              hinnerWf rfl
          refine Subtype.shrLoan rfl rfl (BC.LftLe.refl) ?_
            (by simpa [Finset.insert_eq_of_mem hk] using hinnerSub)
          intro hhidden
          rcases hcond hhidden with ⟨hbad, -⟩ | ⟨γ, hγ, hle, -⟩
          · exact absurd hbad (by simp)
          · exact Or.inr ⟨γ, hγ, hle⟩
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
            ih (Α := Α) hreadInner hsub hvalidComponent hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar)
              (hpath.tail (by simpa [Value.childAt] using hlookup))
              (hsupport.tail (by simpa [Value.childAt] using hlookup))
              (by
                have hcomp :=
                  Values.WellFormed.get
                    (by simpa only [Value.WellFormed] using hwfRoot) index hi
                rwa [hget] at hcomp) rfl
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

  | @fieldAdt _ _ _ component target T n consFlag αs τs vs _ _ _
      index _ _ hroot hlookup hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      /- The side condition rules out a folded ADT, making Subtype-Adt's
         folded-field HasType clause vacuous for the inserted shared loan. -/
      have hcons : consFlag = true := by
        subst hPi
        exact hpath.adt_cons
      subst hcons
      obtain ⟨Td, hd, hshape, -, -, -, hconsW, -⟩ := id hwfRoot
      have hnone : αs = none := hshape.mp rfl
      obtain ⟨hηnil, hζnone, hφfalse⟩ := hconsW rfl
      subst αs hηnil hζnone hφfalse
      cases hread with
      | @fieldAdt _ readComponent _ _ _ _ _ _ readValues
          _ _ _ readIndex _ readPi hroot' hlookup' hPi' hreadInner =>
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
            ih (Α := Α) hreadInner hsub hvalidComponent hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar)
              (hpath.tail (by simpa [Value.childAt] using hlookup))
              (hsupport.tail (by simpa [Value.childAt] using hlookup))
              (by
                have hcomp :=
                  Values.WellFormed.get
                    hwfRoot.adt_values
                    index hi
                rwa [hget] at hcomp)
              rfl
          refine Subtype.adt rfl rfl (by simp) (by simp) rfl
            (fun _ _ => .refl) (by simp) (by simp) (by simp) (by simp) (by simp)
            (by simp) (fun j hj => ?_) (by simp)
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
  | @fieldVariants _ _ _ component target T n τs vs V index _ _ hroot hlookup hPi hout
      hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | @fieldVariants _ readComponent _ _ _ _ readValues _ readIndex _ readPi hroot' hlookup' hPi'
          hreadInner =>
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
            ih (Α := Α) hreadInner hsub hvalidComponent hfresh
              hfreshValue (by simpa using hnoBot)
              (by simpa using hnoVar)
              (hpath.tail (by simpa [Value.childAt] using hlookup))
              (hsupport.tail (by simpa [Value.childAt] using hlookup))
              (by
                have hcomp := Values.WellFormed.get hwfRoot.2.2 index hi
                rwa [hget] at hcomp)
              rfl
          obtain ⟨T_dF, hdF, -, hbcF, -⟩ := hwfRoot.2.1
          refine Subtype.variants_same hdF hbcF.toL hwfRoot.1 (by simp) (fun j hj => ?_)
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
    {τ_p_0 τ_p : BC.Ty} {current : Value}
    (hwrite :
      Write source Pi new
        (.mutBorrow k α₀ α τ_p_0 τ_p current))
    (hPi : Pi ≠ []) :
    ∃ sourceCurrent,
      source = .mutBorrow k α₀ α τ_p_0 τ_p sourceCurrent := by
  cases hwrite with
  | base hPi' hout => exact (hPi hPi').elim
  | derefMutBorrow hsource hpath hout hinner =>
      injection hout
      subst_vars
      exact ⟨_, rfl⟩
  | _ => simp only [reduceCtorEq] at *

/-- **The strict mode survives the shared-loan write** (closes wave z7's §2.3
    residue).

    `Value.WellFormed.subtype` only concludes at `allowDead = true`, while
    `BindingRetargets` — and hence `Env.SimInvariant` — needs the default mode.
    Every mode-*independent* conjunct (`CompatType`, `HasType`, `Forgettable`,
    the BC-side obligations) is read off the permissive-mode well-formedness of
    the result; only the recursive conjuncts are rebuilt, the written leaf from
    `v_l` and every untouched sibling from the source. No `Α = ∅` obstruction
    arises, because the loan the write inserts is *visible*: it never has to be
    justified by deadness. -/
private theorem write_freshSharedLoan_wellFormed {Δ : TyVarCtx} {Γ : LftCtx}
    {root accessed out v_l : Value} {Pi : PathElems} {Α : BC.LftSet}
    {ℓ : LoanId} {α : Lifetime}
    (hread : WriteRead root Pi accessed)
    (hwrite : Write root Pi (.shrLoan true ℓ (some α) v_l) out)
    (hwfRoot : root.WellFormed D Δ Γ Α)
    (hwfOut : out.WellFormed D Δ Γ Α true)
    /- The payload's well formedness is required at the index the write position
       carries, not at `∅`: the accessed value may sit under visible shared
       loans, and `Rv-SharedBorrow-Fresh` writes it back unchanged. Supplying
       it as a *transport* from the accessed value covers both the identity
       case (`v_l = accessed`) and any caller holding it at `∅`, via
       `Value.WellFormed.mono_alpha`. -/
    (hwf_l : ∀ {Α' : BC.LftSet},
      accessed.WellFormed D Δ Γ Α' → v_l.WellFormed D Δ Γ Α')
    (hnoBot : PathElem.bot ∉ Pi)
    (hnoVar : PathElem.var ∉ Pi) :
    out.WellFormed D Δ Γ Α := by
  generalize hnew :
    Value.shrLoan true ℓ (some α) v_l = new at hwrite
  induction hwrite generalizing Α with
  | ifThenElse hroot hPi hout hinner ih =>
      subst hroot; subst hPi
      cases hread with
      | ifThenElse hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hhead hrest
          subst hrest
          exact ⟨ih hreadInner hwfRoot.1 hwfOut.1
            (by simpa using hnoBot) (by simpa using hnoVar) rfl, hwfOut.2⟩
      | base hp hv => cases hp
      | derefBox hv | derefMutBorrow hv | shrLoan hv | fakeMutLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv
      | virtualBottom hv | deadMutBorrow hv | deadShrBorrow hv
      | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv
  | resLoan hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | resLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hhead hrest
          subst hrest
          exact ⟨hwfOut.1, hwfOut.2.1, hwfOut.2.2.1,
            ih hreadInner hwfRoot.2.2.2.1 hwfOut.2.2.2.1
              (by simpa using hnoBot) (by simpa using hnoVar) rfl, hwfOut.2.2.2.2⟩
      | _ => simp_all
  | activatedResLoan hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | activatedResLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hhead hrest
          subst hrest
          exact ⟨hwfOut.1, hwfOut.2.1,
            ih hreadInner hwfRoot.2.2.1 hwfOut.2.2.1
              (by simpa using hnoBot) (by simpa using hnoVar) rfl, hwfOut.2.2.2⟩
      | _ => simp_all
  | activatedResBorrow hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | activatedResBorrow hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hhead hrest
          subst hrest
          exact ⟨hwfOut.1,
            ih hreadInner hwfRoot.2.1 hwfOut.2.1
              (by simpa using hnoBot) (by simpa using hnoVar) rfl, hwfOut.2.2⟩
      | _ => simp_all
  | cyclicResLoan hroot hPi hout hwriteInner ih =>
      cases hread with
      | _ => simp_all
  | base hPi hout =>
      subst hout
      subst hnew
      cases hread with
      | base hPi' hvalue =>
          subst hvalue
          refine ⟨by simp, ?_⟩
          exact (hwf_l hwfRoot).mono_alpha (Finset.subset_insert _ _)
      | _ => simp_all
  | var hv hPi hout hinner ih =>
      subst hPi
      exact (hnoVar (by simp)).elim
  | derefBox hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | derefBox hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          exact ih hreadInner
            (by simpa only [Value.WellFormed] using hwfRoot)
            (by simpa only [Value.WellFormed] using hwfOut)
            (by simpa using hnoBot) (by simpa using hnoVar) rfl
      | _ => simp_all
  | derefMutBorrow hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | derefMutBorrow hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          exact ⟨hwfOut.1, hwfOut.2.1, hwfOut.2.2.1,
            ih hreadInner hwfRoot.2.2.2.1 hwfOut.2.2.2.1
              (by simpa using hnoBot) (by simpa using hnoVar) rfl,
            hwfOut.2.2.2.2⟩
      | _ => simp_all
  | virtualMutLoan hroot hPi hout hwriteInner ih =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | cyclicMutBorrow hroot hPi hout hwriteInner ih =>
      cases hread with
      | base _ hv => simp_all
      | _ => simp_all
  | pinnedMutBorrow hroot hPi hout hwriteInner ih =>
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
          exact ih hreadInner
            (by simpa only [Value.WellFormed] using hwfRoot)
            (by simpa only [Value.WellFormed] using hwfOut)
            (by simpa using hnoBot) (by simpa using hnoVar) rfl
      | _ => simp_all
  | bot hroot hPi hout hwriteInner ih
  | deadMutBorrow hroot hPi hout hwriteInner ih
  | deadShrBorrow hroot hPi hout hwriteInner ih =>
      exact (hnoBot (by rw [hPi]; simp)).elim
  | shrLoan hroot hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | shrLoan hroot' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with _ hrest
          subst hrest
          exact ⟨hwfRoot.1,
            ih hreadInner hwfRoot.2 hwfOut.2
              (by simpa using hnoBot) (by simpa using hnoVar) rfl⟩
      | _ => simp_all
  | fieldTuple hroot hlookup hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | @fieldTuple _ readComponent _ readValues readIndex _ readPi
          hroot' hlookup' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hiEq hrest
          injection hiEq with hiEq'
          subst hiEq'
          subst hrest
          obtain rfl :=
            Option.some.inj (hlookup.symm.trans hlookup')
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          refine Values.WellFormed.set
            (by simpa only [Value.WellFormed] using hwfRoot) hi ?_
          have hcompRoot :=
            Values.WellFormed.get
              (by simpa only [Value.WellFormed] using hwfRoot) _ hi
          have hcompOut :=
            Values.WellFormed.get
              (by simpa only [Value.WellFormed] using hwfOut) _
              (by simpa using hi)
          rw [hget] at hcompRoot
          rw [List.getElem_set_self (by simpa using hi)] at hcompOut
          exact ih hreadInner hcompRoot hcompOut
            (by simpa using hnoBot) (by simpa using hnoVar) rfl
      | _ => simp_all
  | fieldAdt hroot hlookup hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | @fieldAdt _ readComponent _ _ _ _ _ _ readValues _ _ _ readIndex _ readPi
          hroot' hlookup' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hiEq hrest
          injection hiEq with hiEq'
          subst hiEq'
          subst hrest
          obtain rfl :=
            Option.some.inj (hlookup.symm.trans hlookup')
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          have hcompRoot :=
            Values.WellFormed.get hwfRoot.adt_values _ hi
          have hcompOut :=
            Values.WellFormed.get hwfOut.adt_values _ (by simpa using hi)
          obtain ⟨T_d, hd, hshape, hα, hτ, hn, hcons, hnc, hlen, hcompat, hhas, -, hargs⟩ :=
            hwfOut
          refine ⟨T_d, hd, hshape, hα, hτ, hn, hcons, hnc, hlen, hcompat, hhas,
            Values.WellFormed.set hwfRoot.adt_values hi ?_, hargs⟩
          rw [hget] at hcompRoot
          rw [List.getElem_set_self (by simpa using hi)] at hcompOut
          exact ih hreadInner hcompRoot hcompOut
            (by simpa using hnoBot) (by simpa using hnoVar) rfl
      | _ => simp_all
  | fieldVariants hroot hlookup hPi hout hwriteInner ih =>
      subst hroot
      subst hout
      cases hread with
      | @fieldVariants _ readComponent _ _ _ _ readValues _ readIndex _ readPi
          hroot' hlookup' hPi' hreadInner =>
          injection hroot'
          subst_vars
          injection hPi' with hiEq hrest
          injection hiEq with hiEq'
          subst hiEq'
          subst hrest
          obtain rfl :=
            Option.some.inj (hlookup.symm.trans hlookup')
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          refine ⟨hwfOut.1, hwfOut.2.1, Values.WellFormed.set hwfRoot.2.2 hi ?_⟩
          have hcompRoot :=
            Values.WellFormed.get hwfRoot.2.2 _ hi
          have hcompOut :=
            Values.WellFormed.get hwfOut.2.2 _ (by simpa using hi)
          rw [hget] at hcompRoot
          rw [List.getElem_set_self (by simpa using hi)] at hcompOut
          exact ih hreadInner hcompRoot hcompOut
            (by simpa using hnoBot) (by simpa using hnoVar) rfl
      | _ => simp_all

private theorem Write.not_sharedBorrow_target_nonempty
    {source new : Value} {Pi : PathElems}
    {k : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hwrite :
      Write source Pi new
        (.shrBorrow k α₀ τ₀ α τ))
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
      Write root Pi (.shrLoan true ℓ (some α) v_l) out)
    (hsource : root.MutBorrowLinked D Δ Γ Ω)
    (hvalue : v_l.MutBorrowLinked D Δ Γ Ω) :
    out.MutBorrowLinked D Δ Γ Ω := by
  intro Q k α₀ α' τ_p_0 τ_p current hread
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
      Write root Pi (.shrLoan true ℓ (some α) v_l) out)
    (hsource : root.SharedBorrowLinked D Δ Γ Ω)
    (hvalue : v_l.SharedBorrowLinked D Δ Γ Ω) :
    out.SharedBorrowLinked D Δ Γ Ω := by
  intro Q k α₀ τ₀ α' τ hread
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
    {b : Binder} {v : Value} {π : Path}
    (hread : EnvRead Ω π v)
    /- `BindingRetargets` pins its well-formedness at `Α = ∅`, which
       `Env.WellFormedAndLive.wellFormed_of_envRead_hctx` cannot supply (it is
       existential in the index), so the binding's own `∅`-well-formedness is
       taken as a hypothesis. -/
    (hwfv : v.WellFormed D Δ (Env.hctx Γ Ω) ∅) :
    BindingRetargets D Δ Γ Ω (b, v) (b, v) := by
  exact ⟨rfl, fun _ hforget => hforget, Subtype.refl rfl,
    hwf.allLive_read_hctx hread,
    hwfv,
    hwfv.mutLoanLinked (hD := hwf.declsWf),
    hwf.mutBorrowLinked_hctx_of_envRead hread,
    hwf.sharedBorrowLinked_hctx_of_envRead hread, Value.ACKept.refl _⟩

private theorem RetargetedBindings.reflFrom {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (pre suffix : List (Binder × Value))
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
      have hwfv : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      exact RetargetedBindings.cons
        (BindingRetargets.reflAt hwf hread hwfv)
        (Subtype.refl rfl)
        (ih (pre ++ [(b, v)]) htailBindings
          (Λ ∪ v.loanSet))

/-- Assemble a root retargeting from its chosen subtype and preserved local
    invariants, including anonymous droppability. Other bindings are unchanged. -/
theorem RetargetedBindings.updateAt {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {b : Binder} {old out : Value}
    (hget : Ω.bindings[i]? = some (b, old))
    (hforget : b = .anon → Forgettable D Δ (Env.hctx Γ Ω) ∅ false out)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω) (hac : old.ACKept out) :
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
    exact ⟨rfl, fun hAnon _ => hforget hAnon, hsub, halOut, hwfOut,
      hwfOut.mutLoanLinked (hD := hwf.declsWf), hmutOut, hsharedOut, hac⟩
  have htail :
      RetargetedBindings D Δ Γ Ω
        (Ω.loanSet ∪ out.loanSet) tail tail := by
    apply RetargetedBindings.reflFrom hwf
      (pre ++ [(b, old)]) tail
    simpa [List.append_assoc] using hsplit
  have hselected :
      RetargetedBindings D Δ Γ Ω Ω.loanSet
        ((b, old) :: tail) ((b, out) :: tail) :=
    RetargetedBindings.cons htargetRel hsub htail
  have hprefix :
      ∀ (before front : List (Binder × Value)),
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
        have hwfv₀ : v₀.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
          hwf.bindingsWf (b₀, v₀) (List.mem_of_getElem? hget₀)
        apply RetargetedBindings.cons
          (BindingRetargets.reflAt hwf hread₀ hwfv₀)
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
  have hupdate :
      (Ω.update i out).bindings =
        pre ++ (b, out) :: tail := by
    rw [Env.bindings_update Ω i out hget, hsplit, ← hpreLength]
    simp
  rw [hsplit, hupdate]
  exact hrelation

/-- Named-root specialization of checked binding retargeting. -/
theorem RetargetedBindings.updateNamed {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {b : Binder} {old out : Value} {x : String}
    (hget : Ω.bindings[i]? = some (b, old))
    (hb : b = .named x)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes (Env.hctx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω) (hac : old.ACKept out) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings (Ω.update i out).bindings := by
  apply updateAt hwf hget _ hsub halOut hwfOut hmutOut hsharedOut hac
  intro hAnon
  rw [hb] at hAnon
  cases hAnon

private theorem sharedLoan_write_retargetedBindings {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v_a v_l : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a ⟨i, Pi⟩)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v_a v_l)
    /- The payload's strict-mode well formedness, supplied as a *transport*
       from the accessed value. `Rv-SharedBorrow-Fresh` writes the accessed
       value itself, so the caller discharges this with `id`; a caller holding
       `v_l.WellFormed D Δ Γ ∅` outright discharges it with
       `fun _ => hwf_l.mono_alpha (Finset.empty_subset _)`. Stating it at a
       fixed `∅` is unproducible when the borrowed place lies under a live
       visible shared loan. -/
    (hwf_l : ∀ {Α : BC.LftSet},
      v_a.WellFormed D Δ (Env.hctx Γ Ω) Α → v_l.WellFormed D Δ (Env.hctx Γ Ω) Α)
    (hal_l : Value.AllValidLifetimes (Env.hctx Γ Ω) v_l)
    (hmut_l : v_l.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hshared_l : v_l.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hac_l : v_a.ACKept v_l)
    (hα : BC.LftLive Γ α)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.shrLoan true ℓ (some α) v_l) Ω')
    (hnoBot : PathElem.bot ∉ Pi)
    (hnoVar : PathElem.var ∉ Pi)
    (hsupport : ∀ r, Ω.lookup i = some r → r.ImageSupportedPath Pi)
    (hpath : Env.UnfoldedPath Ω ⟨i, Pi⟩) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω'.bindings := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadA⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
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
          have hb : binding = .named p.var :=
            Env.binder_of_findVarPos hfind hget
          have hrootRead : EnvRead Ω ⟨i, []⟩ old :=
            EnvRead.base hlook (Read.base rfl rfl)
          have hwfRoot : old.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            hwf.bindingsWf (binding, old) (List.mem_of_getElem? hget)
          have hrootSub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out :=
            hreadA.write_freshSharedLoan_subtype
              hwriteValue hsub hrootRead.loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot hnoVar (hpath old hlook) (hsupport old hlook) hwfRoot
          have hwfOut : out.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            write_freshSharedLoan_wellFormed hreadA hwriteValue hwfRoot
              (Value.WellFormed.subtype (hHL := hrootRead.hiddenLive_hctx _) hwf.declsWf hwfRoot hrootSub)
              hwf_l hnoBot hnoVar
          have halOut : out.AllValidLifetimes (Env.hctx Γ Ω) :=
            Value.AllValidLifetimes.write
              (hwf.allLive_read_hctx hrootRead)
              hwriteValue
              ⟨BC.LftValid_some.mpr
                (Env.extend_live_subset_hctx Γ Ω _ (BC.LftCtx.live_extend_nil (X := Ω.hidden) hα)),
                hal_l⟩
          have hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
            hwriteValue.mutBorrowLinked_freshSharedLoan
              hreadA
              (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
              hmut_l
          have hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
            hwriteValue.sharedBorrowLinked_freshSharedLoan
              hreadA
              (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
              hshared_l
          exact RetargetedBindings.updateNamed hwf hget hb
            hrootSub halOut hwfOut hmutOut hsharedOut
            (hwriteValue.acKept hreadA.toRead hnoBot hac_l)

theorem sharedLoan_write_preserves {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v_a v_l : Value}
    {i : Nat} {Pi : PathElems} {ℓ : LoanId}
    {α : Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v_a ⟨i, Pi⟩)
    (hsub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet v_a v_l)
    /- The payload's strict-mode well formedness, supplied as a *transport*
       from the accessed value. `Rv-SharedBorrow-Fresh` writes the accessed
       value itself, so the caller discharges this with `id`; a caller holding
       `v_l.WellFormed D Δ Γ ∅` outright discharges it with
       `fun _ => hwf_l.mono_alpha (Finset.empty_subset _)`. Stating it at a
       fixed `∅` is unproducible when the borrowed place lies under a live
       visible shared loan. -/
    (hwf_l : ∀ {Α : BC.LftSet},
      v_a.WellFormed D Δ (Env.hctx Γ Ω) Α → v_l.WellFormed D Δ (Env.hctx Γ Ω) Α)
    (hal_l : Value.AllValidLifetimes (Env.hctx Γ Ω) v_l)
    (hmut_l : v_l.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hshared_l : v_l.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω)
    (hac_l : v_a.ACKept v_l)
    (hα : BC.LftLive Γ α)
    (hfreshΩ : Ω.FreshLoan ℓ)
    (hfreshValue : ℓ ∉ v_l.loanSet)
    (hhid_l : v_l.hidden = v_a.hidden)
    (hwrite :
      EnvWrite Ω ⟨i, Pi⟩
        (.shrLoan true ℓ (some α) v_l) Ω')
    (hunfolded : Env.UnfoldedPath Ω ⟨i, Pi⟩) :
    (∀ r, Ω.lookup i = some r → r.ImageSupportedPath Pi) →
    PathElem.bot ∉ Pi →
    PathElem.var ∉ Pi →
    Env.WellFormedAndLive D Δ Γ Ω' := by
  intro hsupport hnoBot hnoVar
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadA⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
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
          have hb : binding = .named p.var :=
            Env.binder_of_findVarPos hfind hget
          have hrootRead : EnvRead Ω ⟨i, []⟩ old :=
            EnvRead.base hlook (Read.base rfl rfl)
          have hwfRoot : old.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            hwf.bindingsWf (binding, old) (List.mem_of_getElem? hget)
          have hrootSub : Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out :=
            hreadA.write_freshSharedLoan_subtype
              hwriteValue hsub hrootRead.loanSet_subset
              (by
                unfold Env.FreshLoan at hfreshΩ
                simpa [Env.loanSet] using hfreshΩ)
              hfreshValue hnoBot hnoVar (hunfolded old hlook) (hsupport old hlook) hwfRoot
          have hwfOut : out.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            write_freshSharedLoan_wellFormed hreadA hwriteValue hwfRoot
              (Value.WellFormed.subtype (hHL := hrootRead.hiddenLive_hctx _) hwf.declsWf hwfRoot hrootSub)
              hwf_l hnoBot hnoVar
          have halOut : out.AllValidLifetimes (Env.hctx Γ Ω) :=
            Value.AllValidLifetimes.write
              (hwf.allLive_read_hctx hrootRead)
              hwriteValue
              ⟨BC.LftValid_some.mpr
                (Env.extend_live_subset_hctx Γ Ω _ (BC.LftCtx.live_extend_nil (X := Ω.hidden) hα)),
                hal_l⟩
          have hmutOut : out.MutBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
            hwriteValue.mutBorrowLinked_freshSharedLoan
              hreadA
              (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
              hmut_l
          have hsharedOut : out.SharedBorrowLinked D Δ (Env.hctx Γ Ω) Ω :=
            hwriteValue.sharedBorrowLinked_freshSharedLoan
              hreadA
              (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
              hshared_l
          have hbindings :=
            RetargetedBindings.updateNamed hwf hget hb
              hrootSub halOut hwfOut hmutOut hsharedOut
              (hwriteValue.acKept hreadA.toRead hnoBot hac_l)
          have hhidΩ : (Ω.update i out).hidden = Ω.hidden :=
            EnvWrite.hidden_eq (.base hlook hwriteValue rfl) (EnvRead.base hlook hreadA.toRead)
              (by simpa only [Value.hidden] using hhid_l)
          exact hbindings.wellFormedAndLive_of_hidden_eq hwf.declsWf hwf.mono_allowDead

/-- The `Env.OuterFramesFrozen` counterpart of
    `Env.AnonDroppable.write_place_shared`: a `.noShrDeref` place resolves its
    base with `Env.findVarPos`, so it addresses the current frame and the outer
    frames survive untouched (`doc/Proofs/llbca.typ`, § Environments). -/
theorem Env.OuterFramesFrozen.write_place_shared
    {Γ K : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v new : Value} {π : Path}
    (hfrozen : Env.OuterFramesFrozen K Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v π)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.OuterFramesFrozen K Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          exact hfrozen.update_of_lt
            (Env.lt_curFrame_length_of_findVarPos hfind)

/-- Twin of `Env.OuterFramesFrozen.write_place_shared` for the stored `outer_anchor` (round m151D). -/
theorem Env.OuterAnchAtP_m160A.write_place_shared
    {Γ : LftCtx} {K : Finset Lifetime} {Ω Ω' : Env}
    {p : BC.Place} {v new : Value} {π : Path}
    (hfrozen : Env.OuterAnchAtP_m160A K Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .noShrDeref v π)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.OuterAnchAtP_m160A K Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          exact hfrozen.update_of_lt
            (Env.lt_curFrame_length_of_findVarPos hfind)

/-- `outer_revealed_covered` across a write through a `.noShrDeref` place (current frame) followed
    by the push of an anonymous binding, when the hidden lifetimes and `Γ^Ω` are kept. -/
theorem Env.OuterRevealedCovered.write_place_shared {Δ : TyVarCtx} {Γ Γp : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v new w : Value} {π : Path}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γp Ω p .noShrDeref v π) (hwrite : EnvWrite Ω π new Ω')
    (hhid : ∀ a, a ∈ (Env.consAnon w Ω').hidden ↔ a ∈ Ω.hidden)
    (hH : Env.hctx Γ (Env.consAnon w Ω') = Env.hctx Γ Ω) :
    Env.OuterRevealedCovered D Δ Γ (Env.consAnon w Ω') := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          refine h.of_outFrames_hctx (fun q hq => ?_) hhid (id hH)
          rw [show (Env.consAnon w (Ω.update _ out)).outFrames = (Ω.update _ out).outFrames from
            Env.outFrames_consAnonList [w] _,
            Env.outFrames_bindings_update_of_lt _ _ _
              (Env.lt_curFrame_length_of_findVarPos hfind)] at hq
          exact hq

theorem Env.AnonDroppable.write_place_shared {Δ : TyVarCtx}
    {Γ Γp : LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {v new : Value} {π : Path}
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γp Ω p .noShrDeref v π)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.AnonDroppable D Δ Γ Ω' := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi, hpath, hread⟩ :=
        placeEval_shared_read (hclosed.root hlook) hpe rfl
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          subst hΩ
          simp only [List.nil_append] at hpath
          obtain ⟨rfl, rfl⟩ := hpath
          obtain ⟨⟨b, old⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hb : b = .named p.var :=
            Env.binder_of_findVarPos hfind hget
          intro b' v' hmem hAnon
          apply hdrop
          · rw [Env.bindings_update _ _ _ hget] at hmem
            exact List.mem_of_mem_set_named
              hget hb hmem hAnon
          · exact hAnon

end BorrowCheck.LLBCA

end
