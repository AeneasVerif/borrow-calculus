module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Rvalue
public import BorrowCheck.PL.Proofs.Renaming
public import BorrowCheck.LLBC.EvalStatement

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Assignments and `free` -/

variable {D : BC.DeclCtx}

/-- The store of an assignment-like statement, from a virtual state with one pending
    root `tmp ↦ v_rv` (PL value `v_l` in the pending block `φ`). -/
theorem VInv.store {S₁ : State} {Ω₁ Ω₂ : LLBC.Env} {p : BC.Place} {tmp : String}
    {φ : BlockId} {v_l : Value} {v_rv v_dest : LLBC.Value} {ρ : LLBC.Path}
    (hvi : VInv D S₁ tmp (S₁.heap.update φ (.value v_l)) [.binding tmp φ]
      (Ω₁.cons (.named tmp) v_rv))
    (hφ : φ ∉ S₁.heap.dom) (hpv : p.var ≠ tmp)
    (hplace : LLBC.Place Ω₁ p .mut v_dest ρ)
    (hover : LLBC.Overwritable (LLBC.Env.consAnon v_rv Ω₁) v_dest)
    (hcompat : LLBC.ValuesCompatible D v_rv v_dest)
    (hwrite : LLBC.EnvWrite Ω₁ ρ v_rv Ω₂) :
    ∃ H₂ x_d π, PL.Place D S₁ p x_d π ∧ PL.ValuesCompatible D v_l x_d ∧
      PL.StateWrite D S₁ π v_l ⟨H₂, S₁.env⟩ ∧
      EnvInv D (Ω₂.pushAnon v_dest) ∧ (⟨H₂, S₁.env⟩ : State).Closed ∧ ∃ σ : IdSubst,
        Separated S₁.env (Ω₂.pushAnon v_dest) σ ∧
        ∀ n, EnvRel D H₂ (Ω₂.pushAnon v_dest) σ n S₁.env (Ω₂.pushAnon v_dest) := by
  obtain ⟨σ, hn⟩ := hvi.nInv
  have hpl' : LLBC.Place (Ω₁.cons (.named tmp) v_rv) p .mut v_dest (shift ρ) :=
    Place.shift (fun h => hpv (BC.Binder.named.inj h).symm) hplace
  obtain ⟨x_d, π, hpl, hrelπ, hloc⟩ := hvi.place hn hpv hpl'
  have hdl : LayoutCompat D x_d v_dest := (hrelπ 1).localOK.1
  have hw : WSetup D Ω₁ Ω₂ tmp ρ v_rv v_dest :=
    ⟨hn.env, hplace.read_at_output, Ren.overwritable hover ((Ren.refl tmp Ω₁).consAnon v_rv),
      hcompat, hwrite⟩
  have hvl : v_l.ids ⊆ S₁.heap.dom := hvi.vals φ v_l (Heap.lookup_update_self _ _ _)
  obtain ⟨Hr₂, hW, henv', hcl', σ', hsep', hrel'⟩ :=
    sim_store hw hn hvi.closed hvl hφ hloc hpl.read hdl
  have hvc : PL.ValuesCompatible D v_l x_d := by
    obtain ⟨τd, τvd, hxl, hvd, c1⟩ := hdl
    obtain ⟨τv, τw, hv, hw', c2⟩ := hcompat
    obtain ⟨τl, τv', hl, hv', c3⟩ := hn.rootLay
    have hw'' : v_dest.layout D = some τw := hw'
    have hv'' : v_rv.layout D = some τv := hv
    rw [hvd] at hw''
    cases hw''
    rw [hv''] at hv'
    cases hv'
    exact ⟨τl, τd, hl, hxl, .trans c3 (.trans c2 (.symm c1))⟩
  exact ⟨Hr₂, x_d, π, hpl, hvc, ⟨hW, rfl⟩, henv', hcl', σ', hsep', hrel'⟩

theorem Assign.sim {S : State} {Ω Ω₁ Ω₂ : LLBC.Env} {n : Nat} {p : BC.Place}
    {rv : BC.Rvalue} {v_rv v_dest : LLBC.Value} {ρ : LLBC.Path}
    (hD : D.WellFormed)
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hrv : LLBC.EvalRv D Ω rv v_rv Ω₁) (hplace : LLBC.Place Ω₁ p .mut v_dest ρ)
    (hover : LLBC.Overwritable (LLBC.Env.consAnon v_rv Ω₁) v_dest)
    (hcompat : LLBC.ValuesCompatible D v_rv v_dest)
    (hwrite : LLBC.EnvWrite Ω₁ ρ v_rv Ω₂) :
    ∃ S', PL.EvalStmt D S n (.assign p rv) (.state .unit S') ∧
      EnvInv D (Ω₂.pushAnon v_dest) ∧ S'.Closed ∧ ∃ σ : IdSubst,
        Separated S'.env (Ω₂.pushAnon v_dest) σ ∧
        ∀ n, EnvRel D S'.heap (Ω₂.pushAnon v_dest) σ n S'.env (Ω₂.pushAnon v_dest) := by
  obtain ⟨tmp, htmp⟩ := fresh_string (p.var :: rvVars rv)
  have hx : tmp ∉ rvVars rv := fun h => htmp (List.mem_cons_of_mem _ h)
  have hpv : p.var ≠ tmp := fun h => htmp (h ▸ List.mem_cons_self ..)
  obtain ⟨v_l, S₁, φ, hev, henv₁, hφ, hvi⟩ := EvalRv.simV hD hinv hrv hx
  obtain ⟨Hr₂, x_d, π, hpl, hvc, hW, henv', hcl', σ', hsep', hrel'⟩ :=
    VInv.store hvi hφ hpv hplace hover hcompat hwrite
  exact ⟨⟨Hr₂, S₁.env⟩, PL.EvalStmt.assign rfl hev hpl hvc hW rfl, henv', hcl', σ', hsep', hrel'⟩

theorem Free.sim {S : State} {Ω Ω₁ : LLBC.Env} {n : Nat} {p : BC.Place}
    {v : LLBC.Value} {id_box : LLBC.BoxId} {ρ : LLBC.Path} {τ_bot : BC.Value}
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hplace : LLBC.Place Ω p .mut (.box id_box v) ρ)
    (hover : LLBC.Overwritable Ω v)
    (hcompat : (LLBC.Value.box id_box v).Compatible D τ_bot)
    (hwrite : LLBC.EnvWrite Ω ρ (.bot τ_bot) Ω₁) :
    ∃ S', PL.EvalStmt D S n (.free p) (.state .unit S') ∧
      EnvInv D (Ω₁.pushAnon v) ∧ S'.Closed ∧ ∃ σ : IdSubst,
        Separated S'.env (Ω₁.pushAnon v) σ ∧
        ∀ n, EnvRel D S'.heap (Ω₁.pushAnon v) σ n S'.env (Ω₁.pushAnon v) := by
  exact sim_free hinv hplace hover hcompat hwrite

end BorrowCheck.PL.Sim

end
