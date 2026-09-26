module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupRunFraming

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem set_same {A : Type} {xs : List A} {i : Nat} {v : A}
    (h : xs[i]? = some v) : xs.set i v = xs := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  subst v
  exact List.set_getElem_self xs i hi

private theorem read_write_same {v w : Value} {P : PathElems}
    (hr : Read v P w) : Write v P w v := by
  induction hr with
  | base hp hv => exact .base hp hv.symm
  | var hv hp hr ih => exact .var hv hp hv ih
  | derefBox hv hp hr ih => exact .derefBox hv hp hv ih
  | derefMutBorrow hv hp hr ih => exact .derefMutBorrow hv hp hv ih
  | deadMutBorrow hv hp hr ih => exact .deadMutBorrow hv hp hv ih
  | deadShrBorrow hv hp hr ih => exact .deadShrBorrow hv hp hv ih
  | cyclicMutBorrow hv hp hr ih => exact .cyclicMutBorrow hv hp hv ih
  | virtualMutLoan hv hp hr ih => exact .virtualMutLoan hv hp hv ih
  | fakeMutLoan hv hp hr ih => exact .fakeMutLoan hv hp hv ih
  | bot hv hp hr ih => exact .bot hv hp hv ih
  | shrLoan hv hp hr ih => exact .shrLoan hv hp hv ih
  | resLoan hv hp hr ih => exact .resLoan hv hp hv ih
  | activatedResLoan hv hp hr ih => exact .activatedResLoan hv hp hv ih
  | activatedResBorrow hv hp hr ih => exact .activatedResBorrow hv hp hv ih
  | cyclicResLoan hv hp hr ih => exact .cyclicResLoan hv hp hv ih
  | fieldTuple hv hg hp hr ih =>
      exact .fieldTuple hv hg hp (by simpa only [set_same hg] using hv) ih
  | fieldAdt hv hg hp hr ih =>
      exact .fieldAdt hv hg hp (by simpa only [set_same hg] using hv) ih

private theorem update_same {Ω : Env} {i : Nat} {v : Value}
    (h : Ω.lookup i = some v) : Ω.update i v = Ω := by
  cases Ω with
  | mk es =>
      induction es generalizing i with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame =>
              exact congrArg (fun Ω : Env => Env.mk (.frame :: Ω.elems))
                (ih (by simpa [Env.lookup] using h))
          | binding b w =>
              cases i with
              | zero =>
                  have he : w = v := by simpa [Env.lookup] using h
                  subst w
                  rfl
              | succ i =>
                  exact congrArg (fun Ω : Env => Env.mk (.binding b w :: Ω.elems))
                    (ih (by simpa [Env.lookup] using h))

theorem write_same {Ω Ω' : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π v Ω') : Ω' = Ω := by
  cases hr with
  | base hl hv =>
      have hwself : EnvWrite Ω π v Ω :=
        .base hl (read_write_same hv) (update_same hl).symm
      exact hw.det hwself

theorem outer_read_allValid {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hv : ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes Γ)
    (hr : EnvRead Ω π v) (hout : ¬ π.pos < Ω.curFrame.bindings.length) :
    v.AllValidLifetimes Γ := by
  cases hr with
  | @base root hl hinner =>
      obtain ⟨⟨b, root'⟩, hg, he⟩ := Option.map_eq_some_iff.mp hl
      change root' = root at he
      subst root'
      rw [Ω.bindings_eq_curFrame_append,
        List.getElem?_append_right (by omega)] at hg
      have hm : (b, root) ∈ Ω.outFrames.bindings := by
        rw [Ω.outFrames_bindings]
        exact List.mem_of_getElem? hg
      exact Value.AllValidLifetimes.read (hv (b, root) hm) hinner

theorem closedCycles_outer_bindings {Ω : Env} (h : Ω.ClosedCycles) :
    ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles := by
  intro b hb
  rw [Ω.outFrames_bindings] at hb
  have hm : b ∈ Ω.bindings := by
    rw [Ω.bindings_eq_curFrame_append]
    exact List.mem_append_right _ hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hr : EnvRead Ω ⟨i, []⟩ b.2 :=
    .base (by simp [Env.lookup, hi]) (.base rfl rfl)
  exact h.envRead hr (fun _ _ => trivial)

private theorem dead_valid_none {Γ : BC.LftCtx} {α : Option Lifetime}
    (hd : BC.LftDead Γ α) (hv : BC.LftLiveOpt Γ α) : α = none := by
  cases α with
  | none => rfl
  | some a => exact (hd.not_live hv).elim

theorem disjoint_cycle_current {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α β : Option Lifetime} {τ_f τ_p τ_c : BC.Value} {τs : List BC.Value} {v : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hclosed : ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ α τ_f τs))
    (hdisj : Path.Disjoint π_b π_l) :
    π_l.pos < Ω.curFrame.bindings.length := by
  by_contra hout
  cases hl with
  | @base root hlook hinner =>
      obtain ⟨⟨b, root'⟩, hg, he⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at he
      subst root'
      rw [Ω.bindings_eq_curFrame_append,
        List.getElem?_append_right (by omega)] at hg
      have hm : (b, root) ∈ Ω.outFrames.bindings := by
        rw [Ω.outFrames_bindings]
        exact List.mem_of_getElem? hg
      obtain ⟨Q, γ, ρ_p, ρ_c, w, hborrow, hprefix⟩ :=
        (hclosed (b, root) hm).1 hinner
      have hb' : EnvRead Ω ⟨π_l.pos, Q⟩ (.cyclicMutBorrow ℓ γ ρ_p ρ_c w) :=
        .base hlook hborrow
      have heq := hwf.borrowUnique hb hb' rfl rfl
      have hp : π_b.IsPrefix π_l := by
        rw [← heq]
        refine ⟨rfl, ?_⟩
        obtain ⟨S, hs⟩ := hprefix
        exact ⟨PathElem.cycle :: S, by simpa [List.append_assoc] using hs⟩
      exact hdisj.1 hp

private theorem disjoint_reserved_current {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime} {f_l f_b p : BC.Value}
    {ts_l ts_b : List BC.Value} {current : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hclosed : ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ β₀ β_b f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b) :
    π_b.pos < Ω.curFrame.bindings.length := by
  by_contra hout
  cases hb with
  | @base root hlook hinner =>
      obtain ⟨⟨b, root'⟩, hg, he⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at he
      subst root'
      rw [Ω.bindings_eq_curFrame_append,
        List.getElem?_append_right (by omega)] at hg
      have hm : (b, root) ∈ Ω.outFrames.bindings := by
        rw [Ω.outFrames_bindings]
        exact List.mem_of_getElem? hg
      obtain ⟨Q, visible, β, f, ts, c, hloan, hprefix⟩ := (hclosed (b, root) hm).2 hinner
      have hl' : EnvRead Ω ⟨π_b.pos, Q⟩ (.cyclicResLoan visible ℓ β₀ β f ts c) := .base hlook hloan
      have heq := hwf.loanUnique hl hl' rfl rfl
      have hp : π_l.IsPrefix π_b := by
        rw [← heq]
        refine ⟨rfl, ?_⟩
        obtain ⟨S, hs⟩ := hprefix
        exact ⟨PathElem.loan :: S, by simpa [List.append_assoc] using hs⟩
      exact hdisj.1 hp

private theorem retarget_valid {Γ : BC.LftCtx} {α : Option Lifetime}
    (hv : BC.LftLiveOpt Γ α) :
    (if BC.LftDead Γ α then none else α) = α := by
  classical
  split
  · exact (dead_valid_none ‹BC.LftDead Γ α› hv).symm
  · rfl

private theorem cleanup_write_outer {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hv : ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes Γ)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hid : old.AllValidLifetimes Γ → new = old) :
    Ω'.outFrames = Ω.outFrames := by
  by_cases hcurrent : π.pos < Ω.curFrame.bindings.length
  case pos => exact write_outFrames_current hcurrent hw
  case neg =>
    have he := hid (outer_read_allValid hv hr hcurrent)
    subst new
    exact congrArg Env.outFrames (write_same hr hw)

private theorem current_of_invalid {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hv : ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes Γ)
    (hr : EnvRead Ω π v) (hn : ¬ v.AllValidLifetimes Γ) :
    π.pos < Ω.curFrame.bindings.length := by
  by_contra h
  exact hn (outer_read_allValid hv hr h)

private theorem two_current_writes_outer {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {v₀ v₁ : Value}
    (h₀ : π₀.pos < Ω.curFrame.bindings.length)
    (h₁ : π₁.pos < Ω.curFrame.bindings.length)
    (hw₀ : EnvWrite Ω π₀ v₀ Ω₁) (hw₁ : EnvWrite Ω₁ π₁ v₁ Ω₂) :
    Ω₂.outFrames = Ω.outFrames := by
  have h₁' : π₁.pos < Ω₁.curFrame.bindings.length := by
    rw [hw₀.curFrame_bindings_length]
    exact h₁
  exact (write_outFrames_current h₁' hw₁).trans (write_outFrames_current h₀ hw₀)

/-- Runtime cleanup can be framed physically while caller lifetimes remain
valid and caller binding roots retain their closed cycles. This does not
assert physical framing for metadata ending, subtype, or view refinement. -/
theorem directReorgEnd_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hwf' : Env.WellFormed D Δ Γ Ω' true)
    (hpairs : Ω.CyclicPairsSameFrame)
    (hvalid : ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes Γ)
    (hclosed : ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles)
    (h : DirectReorgEnd D Δ Γ Ω Ω') :
    Ω'.outFrames = Ω.outFrames ∧ Ω'.CyclicPairsSameFrame := by
  cases h with
  | @deadMutBorrow π α τp τc inner hr hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
      cases inner with
      | none =>
          have he := dead_valid_none hlocal.2.1 hv.1
          subst α
          rfl
      | some v =>
          have he := dead_valid_none hlocal.2.1 hv.1
          subst α
          rfl
  | @deadShrBorrow π α τ inner hr hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
      cases inner with
      | none =>
          have he := dead_valid_none hlocal.1 hv.1
          subst α
          rfl
      | some v =>
          have he := dead_valid_none hlocal.1 hv.1
          subst α
          rfl
  | shrBorrowKeep hr hd hl hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.2.2.1]
  | shrBorrowKill hr hd hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      exact (hd.not_live hv.1).elim
  | shrLoan hr hd hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.1]
  | mutBorrowKeep hr hd hl hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.2.1]
  | mutBorrowKill hb hl hdisj hd hstatus hwb hs hos hseq hwl =>
      have hbc := current_of_invalid hvalid hb (fun hv => hd.not_live hv.1)
      have hlc := current_of_invalid hvalid hl (fun hv => hd.not_live hv.1)
      exact ⟨two_current_writes_outer hbc hlc hwb hwl,
        hpairs.envWrite₂ hwf hwf' hwb hwl (.inl ⟨hbc, hlc⟩)⟩
  | mutBorrowCyclic hb hl hd hstatus hw hwb =>
      refine ⟨cleanup_write_outer hvalid hb hwb ?_, hpairs.envWrite hwf hwf' hwb⟩
      intro hv
      exact (hd.not_live hv.1).elim
  | cyclicMutBorrow hb hl hdisj hwb hs hos hseq hwl =>
      have hlc := disjoint_cycle_current hwf hclosed hb hl hdisj
      have hbc := (hpairs.1 hl hb).mp hlc
      exact ⟨two_current_writes_outer hbc hlc hwb hwl,
        hpairs.envWrite₂ hwf hwf' hwb hwl (.inl ⟨hbc, hlc⟩)⟩
  | cyclicMutBorrowKeep hr hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
      rw [dead_valid_none hlocal.2.1 hv.1]
  | cyclicMutLoan hr hd hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.1]
  | virtualMutLoan hr hd hstatus hs hos hseq hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      exact (hd.not_live hv.1).elim
  | fakeMutLoan hr hd hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.1]
  | resBorrowKeep hr hd hl hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.2.2.2.1]
  | resBorrowActivate hl hb hd hdisj hseq hnb hnl hnll hwl hwb =>
      have hlc := current_of_invalid hvalid hl (fun hv => hd.not_live hv.1)
      have hbc := current_of_invalid hvalid hb (fun hv => hd.not_live hv.1)
      exact ⟨two_current_writes_outer hlc hbc hwl hwb,
        hpairs.envWrite₂ hwf hwf' hwl hwb (.inl ⟨hlc, hbc⟩)⟩
  | resBorrowCyclic hl hb hd hnb hcut hnl hnll hw =>
      refine ⟨cleanup_write_outer hvalid hl hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      exact (hd.not_live hv.1).elim
  | cyclicResBorrow hl hb hdisj hseq hwl hwb =>
      have hbc := disjoint_reserved_current hwf hclosed hl hb hdisj
      have hlc := (hpairs.2 hl hb).mpr hbc
      exact ⟨two_current_writes_outer hlc hbc hwl hwb,
        hpairs.envWrite₂ hwf hwf' hwl hwb (.inl ⟨hlc, hbc⟩)⟩
  | cyclicResBorrowMutReturn hl hb hd hcut hseqp hs hos hseqf hβ hvf hw =>
      refine ⟨cleanup_write_outer hvalid hl hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      exact (hd.not_live hv.1).elim
  | cyclicResBorrowKeep hr hd hl hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.2.1]
  | activatedResBorrow hr hα hβ hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [hα, hβ, retarget_valid hv.1, retarget_valid hv.2.1]
  | resLoanKeep hr hd hl hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.2.1]
  | activatedResLoan hr hα hβ hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [hα, hβ, retarget_valid hv.1, retarget_valid hv.2.1]

theorem checked_cleanup_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hpairs : Ω.CyclicPairsSameFrame)
    (hvalid : ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes Γ)
    (hclosed : ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles)
    (h : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hwf' : Env.WellFormed D Δ Γ Ω' true) :
    Ω'.outFrames = Ω.outFrames ∧ Ω'.CyclicPairsSameFrame := by
  revert hwf'
  induction h with
  | refl =>
      intro hwf'
      exact ⟨rfl, hpairs⟩
  | @tail Ω₁ Ω₂ hprefix hlast ih =>
      intro hwf'
      obtain ⟨he, hp⟩ := ih hlast.1
      have hv : ∀ b ∈ Ω₁.outFrames.bindings, b.2.AllValidLifetimes Γ := by
        rw [he]
        exact hvalid
      have hc : ∀ b ∈ Ω₁.outFrames.bindings, b.2.ClosedCycles := by
        rw [he]
        exact hclosed
      obtain ⟨he', hp'⟩ := directReorgEnd_outer hlast.1 hwf' hp hv hc hlast.2
      exact ⟨he'.trans he, hp'⟩

theorem ending_outer_allValid {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (h : Env.OuterFramesFrozen Γ Ω) :
    ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes (Γ.killSet Alpha) := by
  intro b hb
  exact Value.AllValidLifetimes.monoLive (Γ := Γ.frozenOnly)
    (Γ' := Γ.killSet Alpha) (fun _ ha => hgroup.frozen_live ha) (h b hb)

private theorem batch_values_eq (Γ : BC.LftCtx) (vs : List Value)
    (h : ∀ i (hi : i < vs.length), (vs[i]).endHardShrBorrows Γ = vs[i]) :
    Values.endHardShrBorrows Γ vs = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      have hv := h 0 (by simp)
      have ht := ih (fun i hi => by
        have hr := h (i + 1) (by simpa using hi)
        simpa only [List.getElem_cons_succ] using hr)
      exact congrArg₂ List.cons hv ht

theorem batch_value_eq {Γ : BC.LftCtx} (v : Value)
    (h : v.AllValidLifetimes Γ) : v.endHardShrBorrows Γ = v := by
  induction hs : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit l => rfl
      | var name v =>
          have he := ih _ (by simp_all; omega) v h rfl
          exact congrArg (Value.var name) he
      | tuple vs =>
          apply congrArg Value.tuple
          apply batch_values_eq
          intro i hi
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact ih _ (by simp_all; omega) vs[i] (Values.AllValidLifetimes.get h i hi) rfl
      | mutLoan => rfl
      | mutBorrow ℓ α₀ α τ v =>
          have he := ih _ (by simp_all; omega) v h.2.2.2 rfl
          exact congrArg (Value.mutBorrow ℓ α₀ α τ) he
      | deadMutBorrow α τp τc inner =>
          cases inner with
          | none => rfl
          | some v =>
              have he := ih _ (by simp_all; omega) v h.2.2.2 rfl
              exact congrArg (fun w => Value.deadMutBorrow α τp τc (some w)) he
      | cyclicMutLoan => rfl
      | resBorrow | cyclicResBorrow => rfl
      | activatedResBorrow α p β f v =>
          have he := ih _ (by simp_all; omega) v h.2.2.1 rfl
          exact congrArg (Value.activatedResBorrow α p β f) he
      | resLoan vis ℓ α₀ α p v β₀ β f ts =>
          have he := ih _ (by simp_all; omega) v h.2.2.2.2.1 rfl
          exact congrArg (fun c => Value.resLoan vis ℓ α₀ α p c β₀ β f ts) he
      | activatedResLoan α p c β f v =>
          have he := ih _ (by simp_all; omega) v h.2.2.1 rfl
          exact congrArg (Value.activatedResLoan α p c β f) he
      | cyclicResLoan vis ℓ β₀ β f ts v =>
          have he := ih _ (by simp_all; omega) v h.2.2.1 rfl
          exact congrArg (Value.cyclicResLoan vis ℓ β₀ β f ts) he
      | cyclicMutBorrow ℓ β τp τc v =>
          have he := ih _ (by simp_all; omega) v h.2.2.2 rfl
          exact congrArg (Value.cyclicMutBorrow ℓ β τp τc) he
      | virtualMutLoan α₀ α v τf τs =>
          have he := ih _ (by simp_all; omega) v h.2.2.1 rfl
          exact congrArg (fun w => Value.virtualMutLoan α₀ α w τf τs) he
      | fakeMutLoan α v =>
          have he := ih _ (by simp_all; omega) v h.2 rfl
          exact congrArg (Value.fakeMutLoan α) he
      | shrLoan vis ℓ α v =>
          have he := ih _ (by simp_all; omega) v h.2 rfl
          exact congrArg (Value.shrLoan vis ℓ α) he
      | shrBorrow ℓ P α₀ τ₀ α τ =>
          simp [Value.endHardShrBorrows, h.1]
      | deadShrBorrow α τ inner =>
          cases inner with
          | none => rfl
          | some v =>
              have he := ih _ (by simp_all; omega) v h.2.2 rfl
              exact congrArg (fun w => Value.deadShrBorrow α τ (some w)) he
      | box v =>
          have he := ih _ (by simp_all; omega) v h rfl
          exact congrArg Value.box he
      | adt T n cons αs τs vs =>
          have hfields : Values.AllValidLifetimes Γ vs := by
            cases αs with
            | none => exact h
            | some => exact h.2.2
          apply congrArg (Value.adt T n cons αs τs)
          apply batch_values_eq
          intro i hi
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          exact ih _ (by simp_all; omega) vs[i] (Values.AllValidLifetimes.get hfields i hi) rfl
      | bot inner τ =>
          cases inner with
          | none => rfl
          | some v =>
              have he := ih _ (by simp_all; omega) v h rfl
              exact congrArg (fun w => Value.bot (some w) τ) he

theorem batch_env_eq {Γ : BC.LftCtx} (Ω : Env)
    (h : ∀ b ∈ Ω.bindings, b.2.AllValidLifetimes Γ) :
    Ω.endHardShrBorrows Γ = Ω := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame =>
              exact congrArg (fun Ω : Env => Env.mk (.frame :: Ω.elems))
                (ih (by simpa using h))
          | binding b v =>
              have hv := batch_value_eq v (h (b, v) (by simp))
              have ht := ih (fun p hp => h p (by simp [hp]))
              simp only [Env.endHardShrBorrows, List.map_cons, hv]
              exact congrArg (fun Ω : Env => Env.mk (.binding b v :: Ω.elems)) ht

theorem batch_outFrames (Γ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Γ).outFrames = Ω.outFrames.endHardShrBorrows Γ := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem batch_outer_eq {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ b ∈ Ω.outFrames.bindings, b.2.AllValidLifetimes Γ) :
    (Ω.endHardShrBorrows Γ).outFrames = Ω.outFrames := by
  rw [batch_outFrames]
  exact batch_env_eq Ω.outFrames h

end BorrowCheck.LLBCA.Call
