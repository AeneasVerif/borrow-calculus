module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.CleanupRunFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteSame

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem outer_read_erasedValid {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hv : ∀ b ∈ Ω.outFrames.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ)
    (hr : EnvRead Ω π v) (hout : ¬ π.pos < Ω.curFrame.bindings.length) :
    v.eraseHiddenLoanLifetimes.AllValidLifetimes Γ := by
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
      exact Value.AllValidLifetimes.read (hv (b, root) hm) hinner.eraseHidden

/-- Proof-only relation: same frame layout and binders, binding values equal
    up to the lifetimes of hidden shared loans (`eraseHiddenLoanLifetimes`).
    Runtime cleanup preserves caller frames only in this sense:
    `ReorgEnd-SharedLoan` may reset a dead lifetime of a hidden shared loan. -/
def HiddenEq (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧ List.Forall₂ (fun p q : Binder × Value =>
    p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes = q.2.eraseHiddenLoanLifetimes)
    Ω.bindings Ω'.bindings

theorem HiddenEq.of_eq {Ω Ω' : Env} (h : Ω' = Ω) : HiddenEq Ω Ω' := by
  subst h
  refine ⟨rfl, ?_⟩
  generalize Ω'.bindings = bs
  induction bs with
  | nil => exact .nil
  | cons p ps ih => exact .cons ⟨rfl, rfl⟩ ih

theorem HiddenEq.trans {Ω Ω₁ Ω₂ : Env}
    (h₁ : HiddenEq Ω Ω₁) (h₂ : HiddenEq Ω₁ Ω₂) :
    HiddenEq Ω Ω₂ := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  have key : ∀ {xs ys zs : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes = q.2.eraseHiddenLoanLifetimes) xs ys →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes = q.2.eraseHiddenLoanLifetimes) ys zs →
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes = q.2.eraseHiddenLoanLifetimes) xs zs := by
    intro xs ys zs h h'
    induction h generalizing zs with
    | nil =>
        cases h' with
        | nil => exact .nil
    | cons hp ht ih =>
        cases h' with
        | cons hq htail => exact .cons ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩ (ih htail)
  exact key h₁.2 h₂.2

theorem HiddenEq.outFrames {Ω Ω' : Env} (h : HiddenEq Ω Ω') :
    HiddenEq Ω.outFrames Ω'.outFrames :=
  related_outFrames h.1 h.2

/-- Transport a per-binding property that only depends on the erased value. -/
theorem HiddenEq.forall {P : Value → Prop}
    (hP : ∀ v w, v.eraseHiddenLoanLifetimes = w.eraseHiddenLoanLifetimes → P v → P w)
    {Ω Ω' : Env} (h : HiddenEq Ω Ω') (hx : ∀ b ∈ Ω.bindings, P b.2) :
    ∀ b ∈ Ω'.bindings, P b.2 := by
  have key : ∀ {xs ys : List (Binder × Value)},
      List.Forall₂ (fun p q : Binder × Value =>
        p.1 = q.1 ∧ p.2.eraseHiddenLoanLifetimes = q.2.eraseHiddenLoanLifetimes) xs ys →
      (∀ b ∈ xs, P b.2) → ∀ b ∈ ys, P b.2 := by
    intro xs ys hr
    induction hr with
    | nil => simp
    | @cons x y xs ys hxy hrest ih =>
        intro hx z hz
        rcases List.mem_cons.mp hz with he | ht
        · subst z
          exact hP _ _ hxy.2 (hx x (by simp))
        · exact ih (fun w hw => hx w (List.mem_cons_of_mem x hw)) z ht
  exact key h.2 hx

theorem Value.closedCycles_eraseHidden {v : Value} (h : v.ClosedCycles) :
    v.eraseHiddenLoanLifetimes.ClosedCycles := by
  refine ⟨?_, ?_⟩
  · intro Q vis ℓ A α τ_f τs hr
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hr
    have hrv := Value.eq_cyclicMutLoan_of_eraseHidden hreq.symm
    subst hrv
    obtain ⟨Q_b, β, τ_p, τ_c, v_c, hb, hpre⟩ := h.1 hr'
    exact ⟨Q_b, β, τ_p, τ_c, _, hb.eraseHidden, hpre⟩
  · intro Q ℓ A β₀ β τ_f τ_p τs hr
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hr
    have hrv := Value.eq_cyclicResBorrow_of_eraseHidden hreq.symm
    subst hrv
    obtain ⟨Q_l, vis, β_l, τ_l, τ_l_s, v_c, hl, hpre⟩ := h.2 hr'
    exact ⟨Q_l, vis, β_l, τ_l, τ_l_s, _, hl.eraseHidden, hpre⟩

theorem Value.closedCycles_of_eraseHidden {v : Value}
    (h : v.eraseHiddenLoanLifetimes.ClosedCycles) : v.ClosedCycles := by
  refine ⟨?_, ?_⟩
  · intro Q vis ℓ A α τ_f τs hr
    obtain ⟨Q_b, β, τ_p, τ_c, v_c, hb, hpre⟩ := h.1 hr.eraseHidden
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hb
    obtain ⟨w, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseHidden hreq.symm
    exact ⟨Q_b, β, τ_p, τ_c, w, hr', hpre⟩
  · intro Q ℓ A β₀ β τ_f τ_p τs hr
    obtain ⟨Q_l, vis, β_l, τ_l, τ_l_s, v_c, hl, hpre⟩ := h.2 hr.eraseHidden
    obtain ⟨r, hr', hreq⟩ := Read.of_eraseHidden hl
    obtain ⟨w, rfl⟩ := Value.eq_cyclicResLoan_of_eraseHidden hreq.symm
    exact ⟨Q_l, vis, β_l, τ_l, τ_l_s, w, hr', hpre⟩

theorem HiddenEq.closedCycles {Ω Ω' : Env} (h : HiddenEq Ω Ω')
    (hc : ∀ b ∈ Ω.bindings, b.2.ClosedCycles) : ∀ b ∈ Ω'.bindings, b.2.ClosedCycles :=
  h.forall (fun _ _ hvw hv => Value.closedCycles_of_eraseHidden
    (hvw ▸ Value.closedCycles_eraseHidden hv)) hc

theorem HiddenEq.erasedValid {Γ : BC.LftCtx} {Ω Ω' : Env} (h : HiddenEq Ω Ω')
    (hv : ∀ b ∈ Ω.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ) :
    ∀ b ∈ Ω'.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ :=
  h.forall (P := fun v => v.eraseHiddenLoanLifetimes.AllValidLifetimes Γ)
    (fun _ _ hvw hv => hvw ▸ hv) hv

/-- Writing, in place of a value, one that is equal up to hidden-loan
    lifetimes keeps the environment equal up to hidden-loan lifetimes. -/
theorem write_hiddenEq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (he : new.eraseHiddenLoanLifetimes = old.eraseHiddenLoanLifetimes) :
    HiddenEq Ω Ω' := by
  cases hw with
  | @base root target hl hwr hΩ =>
      subst Ω'
      cases hr with
      | @base root' hl' hrd =>
          have hroot := Option.some.inj (hl'.symm.trans hl)
          subst root'
          have hte : target.eraseHiddenLoanLifetimes = root.eraseHiddenLoanLifetimes := by
            have hw' := hwr.eraseHidden
            rw [he] at hw'
            exact Write.same_of_read hrd.eraseHidden hw'
          obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
          change w₀ = root at heq
          subst w₀
          refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
          rw [Env.bindings_update _ _ _ hg]
          apply List.forall₂_iff_get.mpr
          refine ⟨by simp, ?_⟩
          intro i hi hi'
          simp only [List.get_eq_getElem]
          by_cases hpos : i = π.pos
          · subst i
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hg).2]
            exact ⟨rfl, hte.symm⟩
          · simp [Ne.symm hpos]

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
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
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
      have hb' : EnvRead Ω ⟨π_l.pos, Q⟩ (.cyclicMutBorrow ℓ Α_c γ ρ_p ρ_c w) :=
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
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b p ts_b))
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
      have hl' : EnvRead Ω ⟨π_b.pos, Q⟩ (.cyclicResLoan visible ℓ Α_c β₀ β f ts c) := .base hlook hloan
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
    (hv : ∀ b ∈ Ω.outFrames.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hid : old.eraseHiddenLoanLifetimes.AllValidLifetimes Γ →
      new.eraseHiddenLoanLifetimes = old.eraseHiddenLoanLifetimes) :
    HiddenEq Ω.outFrames Ω'.outFrames := by
  by_cases hcurrent : π.pos < Ω.curFrame.bindings.length
  case pos => exact HiddenEq.of_eq (write_outFrames_current hcurrent hw)
  case neg =>
    exact (write_hiddenEq hr hw (hid (outer_read_erasedValid hv hr hcurrent))).outFrames

private theorem current_of_invalid {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hv : ∀ b ∈ Ω.outFrames.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ)
    (hr : EnvRead Ω π v) (hn : ¬ v.eraseHiddenLoanLifetimes.AllValidLifetimes Γ) :
    π.pos < Ω.curFrame.bindings.length := by
  by_contra h
  exact hn (outer_read_erasedValid hv hr h)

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

/-- Runtime cleanup frames the callers up to hidden-loan lifetimes
(`HiddenEq`) while the erased caller lifetimes remain valid and caller binding
roots retain their closed cycles. This does not assert framing for metadata
ending, subtype, or view refinement. -/
theorem directReorgEnd_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hwf' : Env.WellFormed D Δ Γ Ω' true)
    (hpairs : Ω.CyclicPairsSameFrame)
    (hvalid : ∀ b ∈ Ω.outFrames.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ)
    (hclosed : ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles)
    (h : DirectReorgEnd D Δ Γ Ω Ω') :
    HiddenEq Ω.outFrames Ω'.outFrames ∧ Ω'.CyclicPairsSameFrame := by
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
  | @shrLoan π vis ℓ α v hr hd hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      cases vis with
      | true => rw [dead_valid_none hd hv.1]
      | false => rfl
  | mutBorrowKeep hr hd hl hw =>
      refine ⟨cleanup_write_outer hvalid hr hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      rw [dead_valid_none hd hv.2.1]
  | mutBorrowKill hb hl hdisj hd hstatus hwb hs hos hseq hwl =>
      have hbc := current_of_invalid hvalid hb (fun hv => hd.not_live hv.1)
      have hlc := current_of_invalid hvalid hl (fun hv => hd.not_live hv.1)
      exact ⟨HiddenEq.of_eq (two_current_writes_outer hbc hlc hwb hwl),
        hpairs.envWrite₂ hwf hwf' hwb hwl (.inl ⟨hbc, hlc⟩)⟩
  | mutBorrowCyclic hb hl hd hstatus hw hwb =>
      refine ⟨cleanup_write_outer hvalid hb hwb ?_, hpairs.envWrite hwf hwf' hwb⟩
      intro hv
      exact (hd.not_live hv.1).elim
  | cyclicMutBorrow hb hl hdisj hwb hs hos hseq hwl =>
      have hlc := disjoint_cycle_current hwf hclosed hb hl hdisj
      have hbc := (hpairs.1 hl hb).mp hlc
      exact ⟨HiddenEq.of_eq (two_current_writes_outer hbc hlc hwb hwl),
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
  | resBorrowActivate hl hb hd hdisj _ _ hseq hnb hnbb hβ hvis hnl hnFuture hnll hwl hwb =>
      have hlc := current_of_invalid hvalid hl (fun hv => hd.not_live hv.1)
      have hbc := current_of_invalid hvalid hb (fun hv => hd.not_live hv.1)
      exact ⟨HiddenEq.of_eq (two_current_writes_outer hlc hbc hwl hwb),
        hpairs.envWrite₂ hwf hwf' hwl hwb (.inl ⟨hlc, hbc⟩)⟩
  | resBorrowCyclic hl hb hd hnb hnbb hcut hβ hvis hnl hnFuture hnll hw =>
      refine ⟨cleanup_write_outer hvalid hl hw ?_, hpairs.envWrite hwf hwf' hw⟩
      intro hv
      exact (hd.not_live hv.1).elim
  | cyclicResBorrow hl hb hdisj _ _ hseq hwl hwb =>
      have hbc := disjoint_reserved_current hwf hclosed hl hb hdisj
      have hlc := (hpairs.2 hl hb).mpr hbc
      exact ⟨HiddenEq.of_eq (two_current_writes_outer hlc hbc hwl hwb),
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
    (hvalid : ∀ b ∈ Ω.outFrames.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ)
    (hclosed : ∀ b ∈ Ω.outFrames.bindings, b.2.ClosedCycles)
    (h : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hwf' : Env.WellFormed D Δ Γ Ω' true) :
    HiddenEq Ω.outFrames Ω'.outFrames ∧ Ω'.CyclicPairsSameFrame := by
  revert hwf'
  induction h with
  | refl =>
      intro hwf'
      exact ⟨HiddenEq.of_eq rfl, hpairs⟩
  | @tail Ω₁ Ω₂ hprefix hlast ih =>
      intro hwf'
      obtain ⟨he, hp⟩ := ih hlast.1
      obtain ⟨he', hp'⟩ := directReorgEnd_outer hlast.1 hwf' hp
        (he.erasedValid hvalid) (he.closedCycles hclosed) hlast.2.2
      exact ⟨he.trans he', hp'⟩

/-- Erased caller lifetimes stay valid in the lifetime-ending context: the
    outer frames are frozen up to hidden-loan lifetimes and frozen lifetimes
    are never ended. -/
theorem ending_outer_erasedValid {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (h : Env.OuterFramesFrozen Γ Ω) :
    ∀ b ∈ Ω.outFrames.bindings,
      b.2.eraseHiddenLoanLifetimes.AllValidLifetimes (Γ.killSet Alpha) := by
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

/-- Hard shared-borrow ending keeps every value whose erased view has valid
    lifetimes: it only inspects shared borrows, which erasure leaves intact. -/
theorem batch_value_eq {Γ : BC.LftCtx} (v : Value)
    (h : v.eraseHiddenLoanLifetimes.AllValidLifetimes Γ) : v.endHardShrBorrows Γ = v := by
  induction hs : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | lit q l => rfl
      | ifThenElse s b v τ =>
          have he := ih _ (by simp_all; omega) v h.1 rfl
          exact congrArg (fun w => Value.ifThenElse s b w τ) he
      | var name v =>
          have he := ih _ (by simp_all; omega) v h rfl
          exact congrArg (Value.var name) he
      | tuple vs =>
          have hfields : Values.AllValidLifetimes Γ (vs.map Value.eraseHiddenLoanLifetimes) := by
            have h' : Values.AllValidLifetimes Γ (Values.eraseHiddenLoanLifetimes vs) := h
            simpa only [Values.eraseHiddenLoanLifetimes_eq_map] using h'
          apply congrArg Value.tuple
          apply batch_values_eq
          intro i hi
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          have hget := Values.AllValidLifetimes.get hfields i (by simpa using hi)
          simp only [List.getElem_map] at hget
          exact ih _ (by simp_all; omega) vs[i] hget rfl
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
      | resLoan res ℓ α₀ α p v vis β₀ β f ts =>
          have he := ih _ (by simp_all; omega) v h.2.2.2.2.1 rfl
          exact congrArg (fun c => Value.resLoan res ℓ α₀ α p c vis β₀ β f ts) he
      | activatedResLoan α p c β f v =>
          have he := ih _ (by simp_all; omega) v h.2.2.1 rfl
          exact congrArg (Value.activatedResLoan α p c β f) he
      | cyclicResLoan vis ℓ Α_c β₀ β f ts v =>
          have he := ih _ (by simp_all; omega) v h.2.2.2.1 rfl
          exact congrArg (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts) he
      | cyclicMutBorrow ℓ Α_c β τp τc v =>
          have he := ih _ (by simp_all; omega) v h.2.2.2.2 rfl
          exact congrArg (Value.cyclicMutBorrow ℓ Α_c β τp τc) he
      | virtualMutLoan α₀ α v τf τs =>
          have he := ih _ (by simp_all; omega) v h.2.2.1 rfl
          exact congrArg (fun w => Value.virtualMutLoan α₀ α w τf τs) he
      | fakeMutLoan α v =>
          have he := ih _ (by simp_all; omega) v h.2 rfl
          exact congrArg (Value.fakeMutLoan α) he
      | shrLoan vis ℓ α v =>
          have he := ih _ (by simp_all; omega) v h.2 rfl
          exact congrArg (Value.shrLoan vis ℓ α) he
      | shrBorrow ℓ α₀ τ₀ α τ =>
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
          have hfields₀ : Values.AllValidLifetimes Γ (Values.eraseHiddenLoanLifetimes vs) := by
            cases αs with
            | none => exact h
            | some => exact h.2.2
          have hfields : Values.AllValidLifetimes Γ (vs.map Value.eraseHiddenLoanLifetimes) := by
            simpa only [Values.eraseHiddenLoanLifetimes_eq_map] using hfields₀
          apply congrArg (Value.adt T n cons αs τs)
          apply batch_values_eq
          intro i hi
          have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          have hget := Values.AllValidLifetimes.get hfields i (by simpa using hi)
          simp only [List.getElem_map] at hget
          exact ih _ (by simp_all; omega) vs[i] hget rfl
      | bot inner τ =>
          cases inner with
          | none => rfl
          | some v =>
              have he := ih _ (by simp_all; omega) v h rfl
              exact congrArg (fun w => Value.bot (some w) τ) he

theorem batch_env_eq {Γ : BC.LftCtx} (Ω : Env)
    (h : ∀ b ∈ Ω.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ) :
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
    (h : ∀ b ∈ Ω.outFrames.bindings, b.2.eraseHiddenLoanLifetimes.AllValidLifetimes Γ) :
    (Ω.endHardShrBorrows Γ).outFrames = Ω.outFrames := by
  rw [batch_outFrames]
  exact batch_env_eq Ω.outFrames h

end BorrowCheck.LLBCA.Call
