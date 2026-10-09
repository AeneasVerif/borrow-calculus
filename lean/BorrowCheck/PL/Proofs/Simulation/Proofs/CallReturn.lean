module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.PopFrame

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Call-Body-Return: move of the output, frame pop and store

The output is moved into a pending root `tmp` (`EvalOp.simV`); the callee frame is then
popped below it (`popEnvInv`, `popSep`, `popEnvRel`) and the result stored (`VInv.store`). -/

variable {D : BC.DeclCtx}

theorem freeAll_lookup_value {H : Heap} : ∀ {Ec : Env} {i : BlockId} {v : Value},
    (freeAll H Ec).lookup i = some (.value v) → H.lookup i = some (.value v)
  | [], _, _, h => h
  | .frame :: Ec, _, _, h => freeAll_lookup_value (Ec := Ec) h
  | .binding _ j :: Ec, i, _, h => by
      simp only [freeAll] at h
      by_cases hij : i = j
      · subst hij
        rw [Heap.lookup_update_self] at h
        cases h
      · rw [Heap.lookup_update_ne _ _ hij] at h
        exact freeAll_lookup_value h

theorem AlignedPre.noFrame {Ec : Env} {Rc : List LLBC.EnvElem} (h : AlignedPre Ec Rc) :
    ∀ e ∈ Rc, e ≠ .frame := by
  induction h with
  | nil => exact fun _ he => by cases he
  | binder _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact fun h => by cases h
      · exact ih e he
  | anon _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact fun h => by cases h
      · exact ih e he

theorem Overwritable.not_cml {Ω : LLBC.Env} {ℓ : LLBC.LoanId} {τ : BC.Value} :
    ¬ LLBC.Overwritable Ω (.cyclicMutLoan ℓ τ) := by
  intro h
  cases h with
  | lit h | bot h | tuple h | adt h | box h | mutBorrow h | shrBorrow h | cyclicMutBorrow h
  | resBorrow h | cyclicResBorrow h | shrLoan h | fnPtr h => cases h

theorem Overwritable.not_rl {Ω : LLBC.Env} {ℓ : LLBC.LoanId} {v : LLBC.Value} {τ : BC.Value} :
    ¬ LLBC.Overwritable Ω (.resLoan ℓ v τ) := by
  intro h
  cases h with
  | lit h | bot h | tuple h | adt h | box h | mutBorrow h | shrBorrow h | cyclicMutBorrow h
  | resBorrow h | cyclicResBorrow h | shrLoan h | fnPtr h => cases h

/-- The LLBC move of the output variable: it is a callee root, written with `⊥`. -/
theorem moveOut_inv {Ω₁ Ω₂ : LLBC.Env} {v_out : LLBC.Value} {Rc₁ R : List LLBC.EnvElem}
    (hΩ₁ : Ω₁.elems = Rc₁ ++ .frame :: R) (hRc₁ : ∀ e ∈ Rc₁, e ≠ .frame)
    (hover₁ : ∀ bv ∈ Ω₁.curFrame.bindings, LLBC.Overwritable Ω₁ bv.2)
    (hmove : LLBC.EvalOp D Ω₁ (.move BC.outPlace) v_out Ω₂) :
    ∃ i τ_bot, i < Rc₁.length ∧ Ω₁.lookup i = some v_out ∧
      LLBC.EnvWrite Ω₁ ⟨i, []⟩ (.bot τ_bot) Ω₂ ∧ Ω₂ = Ω₁.update i (.bot τ_bot) := by
  have hcur : Ω₁.curFrame.elems = Rc₁ := by
    simp only [LLBC.Env.curFrame]
    rw [hΩ₁]
    exact takeWhile_frame hRc₁
  cases hmove with
  | @move _ _ _ p v π τ_bot hop hpl _ _ hw =>
      cases hop
      cases hpl with
      | @base i v₀ hf hl hpe =>
          have hi : i < Rc₁.length := by
            simp only [LLBC.Env.findVarPos, hcur] at hf
            exact (List.findIdx?_eq_some_iff_getElem.mp hf).1
          have hov₀ : LLBC.Overwritable Ω₁ v₀ := by
            obtain ⟨e, he, hev⟩ := Option.bind_eq_some_iff.mp hl
            rw [hΩ₁, List.getElem?_append_left hi] at he
            cases e with
            | frame => cases hev
            | binding b u =>
                have hu : u = v₀ := Option.some.inj hev
                subst hu
                exact hover₁ (b, u) (mem_bindings_iff.mpr (by
                  rw [hcur]
                  exact List.mem_of_getElem? he))
          cases hpe with
          | base _ hv hπ =>
              subst hv hπ
              cases hw with
              | base hl' hwr hΩ' =>
                  rw [write_nil_inv hwr] at hΩ'
                  exact ⟨i, τ_bot, hi, hl, .base hl' hwr (by rw [write_nil_inv hwr]; exact hΩ'),
                    hΩ'⟩
          | derefBox _ hP => cases hP
          | derefMutBorrow _ hP => cases hP
          | derefShrBorrow _ hP => cases hP
          | enterSharedLoan _ hk => exact absurd rfl hk
          | cyclicMutLoan hv =>
              subst hv
              exact absurd hov₀ Overwritable.not_cml
          | cyclicResBorrow _ hP => cases hP
          | enterReservedLoan hv =>
              subst hv
              exact absurd hov₀ Overwritable.not_rl
          | fieldTuple _ _ hP => cases hP
          | fieldAdt _ _ hP => cases hP
  | copy hop => cases hop
  | lit hop => cases hop
  | tuple hop => cases hop
  | cons hop => cases hop

theorem modify_append_lt {α : Type} (f : α → α) : ∀ (l₁ l₂ : List α) (i : Nat), i < l₁.length →
    (l₁ ++ l₂).modify i f = l₁.modify i f ++ l₂
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => by simp
  | a :: l₁, l₂, i + 1, h => by
      rw [List.cons_append, List.modify_succ_cons, List.modify_succ_cons,
        modify_append_lt f l₁ l₂ i (by simpa using h), List.cons_append]

/-- Call-Body-Return after the callee body: move of the output, frame pop, store. -/
theorem CallReturn.sim (hD : D.WellFormed)
    {S₁ : State} {Ec E : Env} {Ω₁ Ω₂ Ω₄ : LLBC.Env} {p : BC.Place}
    {v_out v_dest : LLBC.Value} {ρ : LLBC.Path}
    (hinv : EnvInv D Ω₁ ∧ S₁.Closed ∧ ∃ σ : IdSubst, Separated S₁.env Ω₁ σ ∧
      ∀ n, EnvRel D S₁.heap Ω₁ σ n S₁.env Ω₁)
    (hS₁ : S₁.env = Ec ++ .frame :: E) (hEc : ∀ e ∈ Ec, e ≠ .frame)
    (hover₁ : ∀ bv ∈ Ω₁.curFrame.bindings, LLBC.Overwritable Ω₁ bv.2)
    (hmove : LLBC.EvalOp D Ω₁ (.move BC.outPlace) v_out Ω₂)
    (hplace : LLBC.Place Ω₂.popFrame p .mut v_dest ρ)
    (hover : LLBC.Overwritable (LLBC.Env.consAnon v_out Ω₂.popFrame) v_dest)
    (hcompat : LLBC.ValuesCompatible D v_out v_dest)
    (hwrite : LLBC.EnvWrite Ω₂.popFrame ρ v_out Ω₄) :
    ∃ v_l H₃ x_d π, PL.EvalOp D S₁ (.move BC.outPlace) v_l ∧
      PL.PopFrame S₁ ⟨freeAll S₁.heap Ec, E⟩ ∧ PL.Place D ⟨freeAll S₁.heap Ec, E⟩ p x_d π ∧
      PL.ValuesCompatible D v_l x_d ∧ PL.StateWrite D ⟨freeAll S₁.heap Ec, E⟩ π v_l ⟨H₃, E⟩ ∧
      EnvInv D (Ω₄.pushAnon v_dest) ∧ (⟨H₃, E⟩ : State).Closed ∧ ∃ σ : IdSubst,
        Separated E (Ω₄.pushAnon v_dest) σ ∧
        ∀ n, EnvRel D H₃ (Ω₄.pushAnon v_dest) σ n E (Ω₄.pushAnon v_dest) := by
  obtain ⟨H₁, env₁⟩ := S₁
  simp only at hS₁
  subst hS₁
  obtain ⟨tmp, htmp⟩ := fresh_string [BC.outVar, p.var]
  have hx : tmp ∉ opVars (.move BC.outPlace) := fun h => htmp (by
    simp only [opVars, BC.outPlace, List.mem_singleton] at h
    simp [h])
  have hpv : p.var ≠ tmp := fun h => htmp (by simp [h])
  have hcl := hinv.2.1
  have hal₁ : Aligned (Ec ++ .frame :: E) Ω₁.elems := by
    obtain ⟨_, _, σ, _, hrel⟩ := hinv
    exact (hrel 1).aligned
  obtain ⟨Rc₁, R, hΩ₁e, hRc₁, hpre₁, hal⟩ := hal₁.splitFrame rfl hEc
  obtain ⟨i, τ_bot, hi, hlook, hw, hΩ₂⟩ := moveOut_inv hΩ₁e hRc₁ hover₁ hmove
  obtain ⟨v_l, φ, hev, hφ, hvi⟩ := EvalOp.simV hD hmove (m := 0) (VInv.init hinv) hx
  have hcur : Ω₁.curFrame.elems = Rc₁ := by
    simp only [LLBC.Env.curFrame]
    rw [hΩ₁e]
    exact takeWhile_frame hRc₁
  have hpre : AlignedPre Ec (Rc₁.modify i (setv (.bot τ_bot))) := hpre₁.modify _ i
  have hRc := hpre.noFrame
  have hΩ₂e : Ω₂.elems = Rc₁.modify i (setv (.bot τ_bot)) ++ .frame :: R := by
    rw [hΩ₂, update_elems, hΩ₁e, modify_append_lt _ _ _ _ hi]
  have hov : ∀ (c : Nat) b u, (Rc₁.modify i (setv (.bot τ_bot)))[c]? =
      some (LLBC.EnvElem.binding b u) → LLBC.Overwritable Ω₁ u := by
    intro c b u hc
    rw [List.getElem?_modify] at hc
    cases he : Rc₁[c]? with
    | none =>
        rw [he] at hc
        cases hc
    | some e =>
        rw [he] at hc
        by_cases hic : i = c
        · subst hic
          cases e with
          | binding b₀ u₀ =>
              simp only [Option.map_eq_map, Option.map_some, if_true, setv,
                Option.some.injEq, LLBC.EnvElem.binding.injEq] at hc
              rw [← hc.2]
              exact .bot rfl
          | frame => exact absurd rfl (hRc₁ _ (List.mem_of_getElem? he))
        · simp only [Option.map_eq_map, Option.map_some, hic, if_false, Option.some.injEq] at hc
          subst hc
          exact hover₁ (b, u) (mem_bindings_iff.mpr (by
            rw [hcur]
            exact List.mem_of_getElem? he))
  generalize hRcd : Rc₁.modify i (setv (.bot τ_bot)) = Rc at hpre hRc hΩ₂e hov
  have hSB0 : ∀ ρ ℓ τ, LLBC.EnvRead (Ω₂.cons (.named tmp) v_out) ρ (.shrBorrow ℓ τ) →
      ∃ ρ', LLBC.EnvRead Ω₁ ρ' (.shrBorrow ℓ τ) := by
    intro ρ ℓ τ hr
    obtain ⟨j, X⟩ := ρ
    cases j with
    | zero => exact ⟨⟨i, X⟩, .base hlook (EnvRead.cons_zero.mp hr)⟩
    | succ j =>
        rcases EnvWrite.read_new hw (EnvRead.cons_succ.mp hr) with ⟨R', _, hR⟩ | ⟨u₀, hu₀, hcase⟩
        · cases (read_bot_inv hR).2
        · rcases hcase with ⟨R', hπ, hne, _⟩ | ⟨hu, _⟩
          · have h2 : [] = X ++ R' := congrArg LLBC.Path.projs hπ
            exact absurd (List.append_eq_nil_iff.mp h2.symm).2 hne
          · exact ⟨_, hu ▸ hu₀⟩
  obtain ⟨σ, hn⟩ := hvi.nInv
  obtain ⟨es₂⟩ := Ω₂
  simp only at hΩ₂e
  subst hΩ₂e
  have hφ₂ : φ ∉ (freeAll H₁ Ec).dom := fun h => by
    rcases freeAll_mem_dom h with h | ⟨x, hx⟩
    · exact hφ h
    · exact hφ (hcl.1 x φ (List.mem_append_left _ hx))
  have hH : ∀ q v, HeapRead (H₁.update φ (.value v_l)) q v →
      (∀ x, EnvElem.binding x q.id_block ∉ Ec) →
      HeapRead ((freeAll H₁ Ec).update φ (.value v_l)) q v := by
    intro q v hq hnot
    cases hq with
    | @base ib Pi w₀ hq hl hr =>
        subst hq
        refine .base rfl ?_ hr
        by_cases hb : ib = φ
        · subst hb
          rw [Heap.lookup_update_self] at hl ⊢
          exact hl
        · rw [Heap.lookup_update_ne _ _ hb] at hl ⊢
          rw [freeAll_lookup hnot]
          exact hl
  have hdom : ∀ j, j ∈ H₁.dom → j ∈ (freeAll H₁ Ec).dom := fun j hj => freeAll_dom_of_mem hj
  have hvi₂ : VInv D ⟨freeAll H₁ Ec, E⟩ tmp ((freeAll H₁ Ec).update φ (.value v_l))
      [.binding tmp φ] (popN tmp v_out Rc R) := {
    closed := ⟨fun x j hm => hdom j (hcl.1 x j (List.mem_append_right _ (List.mem_cons_of_mem _ hm))),
      fun j w hj => fun k hk => hdom k (hcl.2 j w (freeAll_lookup_value hj) hk)⟩
    ext := fun j hj => Heap.lookup_update_ne _ _ (fun he => hφ₂ (he ▸ hj))
    pend := fun x j hm => by
      simp only [List.mem_singleton, EnvElem.binding.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨rfl, hφ₂, Heap.mem_dom_update.mpr (.inl rfl)⟩
    noFrame := by simp
    dom := fun j hj => (Heap.mem_dom_update.mp hj).elim
      (fun h => .inr ⟨tmp, by simp [h]⟩) .inl
    vals := fun j w hj => by
      by_cases hjφ : j = φ
      · subst hjφ
        rw [Heap.lookup_update_self] at hj
        cases hj
        exact fun k hk => hdom k (hvi.vals j v_l (Heap.lookup_update_self _ _ _) hk)
      · rw [Heap.lookup_update_ne _ _ hjφ] at hj
        exact fun k hk => hdom k (hcl.2 j w (freeAll_lookup_value hj) hk)
    env := popEnvInv hn.env
    rel := ⟨σ, popSep hRc hpre hn.sep,
      popEnvRel hRc hpre hal hov hSB0 hn.env hn.sep hn.rel hn.σl hH⟩ }
  have hpop : (LLBC.Env.popFrame ⟨Rc ++ .frame :: R⟩).cons (.named tmp) v_out =
      popN tmp v_out Rc R := by
    simp only [LLBC.Env.popFrame, LLBC.Env.cons, popN]
    rw [popFrameElems_split hRc]
  rw [← hpop] at hvi₂
  obtain ⟨H₃, x_d, π, hpl, hvc, hW, henv', hcl', σ', hsep', hrel'⟩ :=
    VInv.store hvi₂ hφ₂ hpv hplace hover hcompat hwrite
  exact ⟨v_l, H₃, x_d, π, hev, popFrame_build H₁ E Ec hEc, hpl, hvc, hW, henv', hcl', σ', hsep',
    hrel'⟩

end BorrowCheck.PL.Sim

end
