module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Pending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

open Classical

def Env.AllNoHard
    (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.NoHardPendingIn Γ

theorem Env.AllNoHard.read
    {Γ : BC.LftCtx} {Ω : Env}
    (h : Ω.AllNoHard Γ)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.NoHardPendingIn Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := h (b_mem, _) h_mem
      exact hroot.read hinner

theorem EnvWrite.allValid
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hread : EnvRead Ω π old)
    (hnew : new.AllValidLifetimes Γ)
    (hwrite : EnvWrite Ω π new Ω') :
    Env.AllValidLifetimes Γ Ω' := by
  cases hread with
  | base hlook hinner =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj
            (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hv⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hv
          have hrootValid :=
            hall b (List.mem_of_getElem? hget)
          have houtValid :=
            Value.AllValidLifetimes.write hrootValid hwrite hnew
          exact update_forall hget hall houtValid

theorem EnvWrite.allNoHard
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hall : Ω.AllNoHard Γ)
    (hread : EnvRead Ω π old)
    (hnew : new.NoHardPendingIn Γ)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.AllNoHard Γ := by
  cases hread with
  | base hlook hinner =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj
            (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hv⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hv
          have hrootHard :=
            hall b (List.mem_of_getElem? hget)
          have houtHard := hrootHard.write hnew hwrite
          exact update_forall hget hall houtHard

private theorem BC.LftDead.of_not_valid
    {Γ : BC.LftCtx} {α : Option Lifetime} (hα : ¬ BC.LftLiveOpt Γ α) :
    BC.LftDead Γ α := by
  cases α with
  | none => exact (hα trivial).elim
  | some α => exact .mem hα

/-- `BC.LftCtx.endLft` on the optional free lifetimes stored in LLBCα values:
    a dead lifetime becomes `∅`. -/
noncomputable def endLftOpt (Γ : BC.LftCtx) (α : Option Lifetime) : Option Lifetime :=
  if BC.LftDead Γ α then none else α

private theorem LftCtx.endLft_valid {Γ Γ' : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftLiveOpt Γ' α) : BC.LftLiveOpt Γ' (endLftOpt Γ α) := by
  unfold endLftOpt
  split
  · trivial
  · exact h

private theorem endLifetime_pending_zero (Γ : BC.LftCtx) (α : Option Lifetime) :
    (if ¬ BC.LftLiveOpt Γ (endLftOpt Γ α) then 1 else 0) = 0 := by
  cases α with
  | none => simp [endLftOpt, BC.LftLiveOpt]
  | some α =>
      by_cases hl : BC.LftLive Γ α
      · have hd : ¬ BC.LftDead Γ (some α) := fun hd => hd.not_live hl
        rw [show endLftOpt Γ (some α) = some α from if_neg hd]
        simp [BC.LftLiveOpt, hl]
      · have hd := BC.LftDead.of_not_valid (α := some α) hl
        rw [show endLftOpt Γ (some α) = none from if_pos hd]
        simp [BC.LftLiveOpt]

private theorem observer_pair_pending_pos {Γ : BC.LftCtx} {α β : Option Lifetime}
    (h : ¬ (BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β)) :
    0 < (if ¬ BC.LftLiveOpt Γ α then 1 else 0) +
      (if ¬ BC.LftLiveOpt Γ β then 1 else 0) := by
  by_cases ha : BC.LftLiveOpt Γ α
  · have hb : ¬ BC.LftLiveOpt Γ β := fun hb => h ⟨ha, hb⟩
    rw [if_neg (not_not_intro ha), if_pos hb]
    omega
  · simp only [if_pos ha]
    omega

/-- The only soft observer no longer counted separately by the hard budget. -/
def Value.PendingFutureValid (Γ : BC.LftCtx) : Value → Prop
  | .resLoan _ _ _ _ _ _ _ _ β _ _ => BC.LftLiveOpt Γ β
  | _ => True

def Env.PendingFuturesValid (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ {π v}, EnvRead Ω π v → v.PendingFutureValid Γ

theorem Value.NoHardPendingIn.pendingFutureValid {Γ : LftCtx} {v : Value}
    (hn : v.NoHardPendingIn Γ) (hw : v.WellFormed D Δ Γ Α true) :
    v.PendingFutureValid Γ := by
  cases v with
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨β', hβ, hb⟩ := hw.2.1.live_right β₀ rfl hn.2.1
      cases β with
      | none => cases hβ
      | some β =>
          cases hβ
          exact hb
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | cyclicResLoan | box | adt | bot | ifThenElse | fnPtr => trivial

theorem Value.NoHardPendingIn.pendingFuturesValid {Γ : LftCtx} {v : Value}
    (hn : v.NoHardPendingIn Γ) (hw : v.WellFormed D Δ Γ Α true)
    {Q : PathElems} {w : Value} (hr : Read v Q w) (hD : D.WellFormed := by assumption) :
    w.PendingFutureValid Γ :=
  (hn.read hr).pendingFutureValid (hw.read_at hr)

theorem Env.AllNoHard.pendingFuturesValid {Γ : LftCtx} {Ω : Env} (hn : Ω.AllNoHard Γ)
    (hw : Ω.WellFormed D Δ Γ true) : Ω.PendingFuturesValid Γ := by
  intro π v hr
  exact (hn.read hr).pendingFutureValid (Env.wellFormed_read_at hw.bindingsWf hr hw.declsWf)

private theorem Write.pendingFutureValid_root {v v' new : Value} {Q : PathElems}
    (h : Write v Q new v') (hq : Q ≠ []) (hv : v.PendingFutureValid Γ) :
    v'.PendingFutureValid Γ := by
  cases h with
  | base hq' hv' => exact (hq hq').elim
  | resLoan hs hp ht hi => subst hs; subst ht; exact hv
  | var hs hp ht hi | derefBox hs hp ht hi | derefMutBorrow hs hp ht hi
  | cyclicMutBorrow hs hp ht hi
  | virtualMutLoan hs hp ht hi | fakeMutLoan hs hp ht hi | shrLoan hs hp ht hi
  | activatedResBorrow hs hp ht hi | activatedResLoan hs hp ht hi | cyclicResLoan hs hp ht hi
  | bot hs hp ht hi | fieldTuple hs hg hp ht hi | fieldAdt hs hg hp ht hi
  | ifThenElse hs hp ht hi =>
      subst ht
      trivial

private theorem EnvWrite.pendingFuturesValid {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hh : Ω.PendingFuturesValid Γ)
    (hc : ∀ e, old.childAt e = new.childAt e)
    (hn : new.PendingFutureValid Γ) : Ω'.PendingFuturesValid Γ := by
  intro ρ v hv
  rcases hw.read_cases hv with ⟨hd, hs⟩ | ⟨Q, hρ, hs⟩ | ⟨Q, hρ, hq, w, hs, hw⟩
  · exact hh hs
  · cases Q with
    | nil =>
        cases hs.det (.base rfl rfl)
        exact hn
    | cons e Q =>
        obtain ⟨child, hchild, hi⟩ := Read.cons_iff.mp hs
        rw [← hc e] at hchild
        exact hh (hr.append (Read.cons_iff.mpr ⟨child, hchild, hi⟩))
  · exact hw.pendingFutureValid_root hq (hh hs)

inductive DirectSimpleEnd (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop where
  | resLoanKeep : ∀ {π res vis ℓ α₀ α p c β₀ β f ts},
      EnvRead Ω π (.resLoan res ℓ α₀ α p c vis β₀ β f ts) →
      (¬ BC.LftLiveOpt Γ α) → BC.LftLive Γ α₀ →
      EnvWrite Ω π (.resLoan res ℓ α₀ none p c vis β₀ β f ts) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | resBorrowKeep : ∀ {π res_b ℓ α₀ α p ts β₀ β f₀ f},
      EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) →
      (¬ BC.LftLiveOpt Γ β) → BC.LftLive Γ β₀ →
      EnvWrite Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | cyclicResBorrowKeep : ∀ {π ℓ Α_c β₀ β f₀ f p ts},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      (¬ BC.LftLiveOpt Γ β) → BC.LftLive Γ β₀ →
      EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | activatedResLoan : ∀ {π α p c β f v},
      EnvRead Ω π (.activatedResLoan α p c β f v) →
      (¬ (BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β)) →
      EnvWrite Ω π (.activatedResLoan (endLftOpt Γ α) p c
        (endLftOpt Γ β) f v) Ω' → DirectSimpleEnd Γ Ω Ω'
  | activatedResBorrow : ∀ {π α p β f v},
      EnvRead Ω π (.activatedResBorrow α p β f v) →
      (¬ (BC.LftLiveOpt Γ α ∧ BC.LftLiveOpt Γ β)) →
      EnvWrite Ω π (.activatedResBorrow (endLftOpt Γ α) p
        (endLftOpt Γ β) f v) Ω' → DirectSimpleEnd Γ Ω Ω'
  | deadMutBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) →
      (¬ BC.LftLiveOpt Γ α) →
      EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | deadShrBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ₀ τ : BC.Value},
      EnvRead Ω π (.deadShrBorrow α τ₀ τ) →
      (¬ BC.LftLiveOpt Γ α) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | shrBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {τ : BC.Value},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      (¬ BC.LftLiveOpt Γ α) →
      BC.LftDead Γ α →
      BC.LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | shrLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      (¬ BC.LftLiveOpt Γ α) →
      BC.LftDead Γ α →
      EnvWrite Ω π (.shrLoan vis ℓ none v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | mutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      (¬ BC.LftLiveOpt Γ α) →
      BC.LftDead Γ α →
      BC.LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  /-- A cyclic mutable borrow is a dead borrow, so — exactly like
      `deadMutBorrow` — its retained lifetime may simply be dropped to `∅`. -/
  | cyclicMutBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) →
      (¬ BC.LftLiveOpt Γ β) →
      EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | fakeMutLoan : ∀ {π : Path} {α : Option Lifetime}
      {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      (¬ BC.LftLiveOpt Γ α) →
      BC.LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableLoan: a cyclic mutable loan stores no value, so its
      current lifetime may be dropped to `∅` as soon as it is dead, exactly like
      `shrLoan` / `fakeMutLoan`. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (¬ BC.LftLiveOpt Γ α) →
      BC.LftDead Γ α →
      EnvWrite Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f τs) Ω' →
      DirectSimpleEnd Γ Ω Ω'

def SimpleReorgEnd (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Relation.ReflTransGen (DirectSimpleEnd Γ) Ω Ω'

theorem DirectSimpleEnd.pendingFuturesValid (h : DirectSimpleEnd Γ Ω Ω')
    (hh : Ω.PendingFuturesValid Γ) : Ω'.PendingFuturesValid Γ := by
  intro ρ v hread
  cases h with
  | resLoanKeep hr hd hl hw =>
      have hv := hh hr
      exact hw.pendingFuturesValid hr hh
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (by simpa only [Value.PendingFutureValid] using hv) hread
  | resBorrowKeep hr hd hl hw | cyclicResBorrowKeep hr hd hl hw
  | shrLoan hr hd hn hw | fakeMutLoan hr hd hn hw | cyclicMutLoan hr hd hn hw
  | shrBorrowKeep hr hd hn hl hw | mutBorrowKeep hr hd hn hl hw
  | cyclicMutBorrowKeep hr hd hw
  | activatedResLoan hr hd hw | activatedResBorrow hr hd hw =>
      exact hw.pendingFuturesValid hr hh
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial hread
  | deadMutBorrow hr hd hw =>
      rename_i π α p c inner
      exact hw.pendingFuturesValid hr hh
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial hread
  | deadShrBorrow hr hd hw =>
      rename_i π α τ inner
      exact hw.pendingFuturesValid hr hh
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial hread
theorem DirectSimpleEnd.toDirect {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Ω Ω' : Env} (h : DirectSimpleEnd Γ Ω Ω') :
    DirectReorgEnd D Δ Γ Ω Ω' := by
  cases h with
  | resLoanKeep hr hd hl hw => exact .resLoanKeep hr (BC.LftDead.of_not_valid hd) hl hw
  | resBorrowKeep hr hd hl hw => exact .resBorrowKeep hr (BC.LftDead.of_not_valid hd) hl hw
  | cyclicResBorrowKeep hr hd hl hw => exact .cyclicResBorrowKeep hr (BC.LftDead.of_not_valid hd) hl hw
  | activatedResLoan hr hd hw => exact .activatedResLoan hr rfl rfl hw
  | activatedResBorrow hr hd hw => exact .activatedResBorrow hr rfl rfl hw
  | deadMutBorrow hread hmem hwrite =>
      exact .deadMutBorrow hread hwrite
  | deadShrBorrow hread hmem hwrite =>
      exact .deadShrBorrow hread hwrite
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      exact .shrBorrowKeep hread hdead hlive hwrite
  | shrLoan hread hmem hdead hwrite =>
      exact .shrLoan hread hdead hwrite
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      exact .mutBorrowKeep hread hdead hlive hwrite
  | cyclicMutBorrowKeep hread hmem hwrite =>
      exact .cyclicMutBorrowKeep hread hwrite
  | fakeMutLoan hread hmem hdead hwrite =>
      exact .fakeMutLoan hread hdead hwrite
  | cyclicMutLoan hread hmem hdead hwrite =>
      exact .cyclicMutLoan hread hdead hwrite

theorem DirectSimpleEnd.allValid
    {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω')
    (hall : Env.AllValidLifetimes Γ' Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  cases h with
  | resLoanKeep hr hd hl hw | cyclicResBorrowKeep hr hd hl hw =>
      have hs := hall.read hr
      apply hw.allValid hall hr
      exact ⟨hs.1, trivial, hs.2.2⟩
  | resBorrowKeep hr hd hl hw =>
      have hs := hall.read hr
      apply hw.allValid hall hr
      exact ⟨hs.1, hs.2.1, hs.2.2.1, trivial, hs.2.2.2.2⟩
  | activatedResLoan hr hd hw | activatedResBorrow hr hd hw =>
      have hs := hall.read hr
      apply hw.allValid hall hr
      exact ⟨LftCtx.endLft_valid hs.1, LftCtx.endLft_valid hs.2.1, hs.2.2⟩
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c
      have hold := hall.read hread
      have hnew :
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2.1, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ₀ τ
      have hold := hall.read hread
      have hnew :
          (Value.deadShrBorrow none τ₀ τ).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2.1, hold.2.2⟩
      exact hwrite.allValid hall hread hnew
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ τ₀ α τ
      have hold := hall.read hread
      have hnew :
          (Value.shrBorrow ℓ α₀ τ₀ none τ).AllValidLifetimes Γ' :=
        ⟨hold.1, hold.2.1, trivial, hold.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | shrLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α v
      have hold := hall.read hread
      have hnew :
          (Value.shrLoan vis ℓ none v).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2⟩
      exact hwrite.allValid hall hread hnew
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v
      have hold := hall.read hread
      have hnew :
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2.1, hold.2.2.1, hold.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p_0 τ_p v
      have hold := hall.read hread
      have hnew :
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v).AllValidLifetimes Γ' :=
        ⟨hold.1, trivial, hold.2.2.1, hold.2.2.2⟩
      exact hwrite.allValid hall hread hnew
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α v
      have hold := hall.read hread
      have hnew :
          (Value.fakeMutLoan none v).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2⟩
      exact hwrite.allValid hall hread hnew
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ Α_c α τ_f τs
      have hold := hall.read hread
      have hnew :
          (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).AllValidLifetimes Γ' :=
        ⟨trivial, hold.2⟩
      exact hwrite.allValid hall hread hnew
private theorem hiddenLists_leaf_sub {Ω : Env} {v : Value} (hc : ∀ e, v.childAt e = none)
    (hnadt : ∀ (T : String) (n : Nat) (cons : Bool) (αs? : Option (List (Option Lifetime)))
      (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
      v ≠ .adt T n cons αs? τs υs ηs τ_h_0?) :
    v.hiddenLists ⊆ Ω.hiddenLists := by
  rw [Value.hiddenLists_eq_empty_of_leaf hc hnadt]
  exact Finset.empty_subset _

private theorem freeLifetimes_endLftOpt (Γ : BC.LftCtx) (α : Option Lifetime) :
    BC.LftVar.freeLifetimes (endLftOpt Γ α) ⊆ BC.LftVar.freeLifetimes α := by
  unfold endLftOpt
  split
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  · exact subset_refl _

/-- **The framing rule across a simple end step**, which drops a dead current lifetime to
    `∅` in any frame: the BC view loses that lifetime, the initial lifetimes and the lists are
    unchanged. -/
theorem DirectSimpleEnd.outerFramesView {Γ' : LftCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω') (hframe : Env.OuterFramesViewFrozen Γ' Ω) :
    Env.OuterFramesViewFrozen Γ' Ω' := by
  cases h with
  | @resLoanKeep π res vis ℓ α₀ α p c β₀ β f ts hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_resLoan]; exact (Value.hiddenLists_resLoan ▸
          hr.hiddenLists_subset)) ?_ (fun hi => ?_)
      · cases res with
        | true => simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes,
            BC.LftVar.toFree?]
        | false =>
            cases vis with
            | true => simp [Value.toBC]
            | false => simp [Value.toBC]
      · obtain ⟨hα₀, hβ₀, hc⟩ := hi.resLoan_inv
        exact .resLoan rfl hα₀ hβ₀ hc
  | @resBorrowKeep π res ℓ α₀ α p ts β₀ β f₀ f hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) ?_ (fun hi => ?_)
      · cases res with
        | true =>
            simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes,
              BC.LftVar.toFree?]
            exact Finset.insert_subset_insert _
              (Finset.union_subset_union (subset_refl _) Finset.subset_union_right)
        | false => simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes,
            BC.LftVar.toFree?]
      · obtain ⟨hα₀, hβ₀⟩ := hi.resBorrow_inv
        exact .resBorrow rfl hα₀ hβ₀
  | cyclicResBorrowKeep hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) ?_ (fun _ => .cyclicResBorrow rfl)
      simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | @activatedResLoan π α p c β f v hr _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_activatedResLoan]; exact (Value.hiddenLists_activatedResLoan ▸
          hr.hiddenLists_subset)) ?_ (fun _ => .activatedResLoan rfl)
      simp only [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union (freeLifetimes_endLftOpt Γ α) (subset_refl _))
        (subset_refl _)) (freeLifetimes_endLftOpt Γ β)) (subset_refl _)
  | @activatedResBorrow π α p β f v hr _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_activatedResBorrow];
            exact (Value.hiddenLists_activatedResBorrow ▸ hr.hiddenLists_subset)) ?_
        (fun _ => .activatedResBorrow rfl)
      simp only [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (freeLifetimes_endLftOpt Γ α) (subset_refl _)) (freeLifetimes_endLftOpt Γ β))
        (subset_refl _)
  | deadMutBorrow hr _ hw =>
      refine hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) ?_ (fun _ => .deadMutBorrow rfl)
      simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | deadShrBorrow hr _ hw =>
      refine hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) ?_ (fun _ => .deadShrBorrow rfl)
      simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | shrBorrowKeep hr _ _ _ hw =>
      refine hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) ?_ (fun _ => .shrBorrow rfl (Or.inl rfl))
      simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | @shrLoan π vis ℓ α v hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_shrLoan]; exact (Value.hiddenLists_shrLoan ▸
          hr.hiddenLists_subset)) ?_ (fun hi => .shrLoan rfl hi.shrLoan_inv)
      cases vis with
      | true => simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
      | false => simp [Value.toBC]
  | mutBorrowKeep hr _ _ _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_mutBorrow]; exact (Value.hiddenLists_mutBorrow ▸
          hr.hiddenLists_subset)) ?_ (fun hi => ?_)
      · simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
      · obtain ⟨hα, hc⟩ := hi.mutBorrow_inv
        refine .mutBorrow rfl ?_ hc
        rcases hα with hf | ⟨-, hx⟩
        · exact Or.inl hf
        · exact Or.inr ⟨rfl, hx⟩
  | cyclicMutBorrowKeep hr _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_cyclicMutBorrow]; exact (Value.hiddenLists_cyclicMutBorrow ▸
          hr.hiddenLists_subset)) ?_ (fun _ => .cyclicMutBorrow rfl)
      simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | fakeMutLoan hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_fakeMutLoan]; exact (Value.hiddenLists_fakeMutLoan ▸
          hr.hiddenLists_subset)) ?_ (fun hi => .fakeMutLoan rfl hi.fakeMutLoan_inv)
      simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) ?_ (fun _ => .cyclicMutLoan rfl)
      cases vis with
      | true => simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
      | false => simp [Value.toBC]

/-- `DirectSimpleEnd.outerFramesView` for the third conjunct of the framing rule. -/
theorem DirectSimpleEnd.outerFramesKept {Γ' : LftCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω') (hframe : Env.OuterFramesInitsKept Γ' Ω) :
    Env.OuterFramesInitsKept Γ' Ω' := by
  cases h with
  | resLoanKeep hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_resLoan]; exact (Value.hiddenLists_resLoan ▸
          hr.hiddenLists_subset)) (fun hi => ?_)
      obtain ⟨hα₀, hβ₀, hc⟩ := hi.resLoan_inv
      exact .resLoan rfl hα₀ hβ₀ hc
  | resBorrowKeep hr _ _ hw =>
      refine hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) (fun hi => ?_)
      obtain ⟨hα₀, hβ₀⟩ := hi.resBorrow_inv
      exact .resBorrow rfl hα₀ hβ₀
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) (fun _ => .cyclicResBorrow rfl)
  | activatedResLoan hr _ hw =>
      exact hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_activatedResLoan]; exact (Value.hiddenLists_activatedResLoan ▸
          hr.hiddenLists_subset)) (fun hi => .activatedResLoan rfl hi.activatedResLoan_inv)
  | activatedResBorrow hr _ hw =>
      exact hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_activatedResBorrow];
            exact (Value.hiddenLists_activatedResBorrow ▸ hr.hiddenLists_subset))
        (fun hi => .activatedResBorrow rfl hi.activatedResBorrow_inv)
  | deadMutBorrow hr _ hw =>
      exact hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) (fun _ => .deadMutBorrow rfl)
  | deadShrBorrow hr _ hw =>
      exact hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) (fun _ => .deadShrBorrow rfl)
  | shrBorrowKeep hr _ _ _ hw =>
      exact hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) (fun _ => .shrBorrow rfl)
  | shrLoan hr _ _ hw =>
      exact hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_shrLoan]; exact (Value.hiddenLists_shrLoan ▸
          hr.hiddenLists_subset)) (fun hi => .shrLoan rfl hi.shrLoan_inv)
  | mutBorrowKeep hr _ _ _ hw =>
      refine hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_mutBorrow]; exact (Value.hiddenLists_mutBorrow ▸
          hr.hiddenLists_subset)) (fun hi => ?_)
      obtain ⟨hα, hc⟩ := hi.mutBorrow_inv
      exact .mutBorrow rfl hα hc
  | cyclicMutBorrowKeep hr _ hw =>
      exact hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_cyclicMutBorrow]; exact (Value.hiddenLists_cyclicMutBorrow ▸
          hr.hiddenLists_subset)) (fun _ => .cyclicMutBorrow rfl)
  | fakeMutLoan hr _ _ hw =>
      exact hframe.envWrite_node hr hw
        (by rw [Value.hiddenLists_fakeMutLoan]; exact (Value.hiddenLists_fakeMutLoan ▸
          hr.hiddenLists_subset)) (fun hi => .fakeMutLoan rfl hi.fakeMutLoan_inv)
  | cyclicMutLoan hr _ _ hw =>
      exact hframe.envWrite_node hr hw
        (hiddenLists_leaf_sub (fun e => by
          cases e with | var | loan | cycle | deref | field | bot | ifThenElse => rfl)
          (fun _ _ _ _ _ _ _ _ he => Value.noConfusion he)) (fun _ => .cyclicMutLoan rfl)

/-- `Env.OuterCycleTargetsUnkept` across a simple end step: every step rewrites a node in
    place, with the same children. -/
theorem DirectSimpleEnd.outerCycleTargets {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω') (hframe : Env.OuterCycleTargetsUnkept Ω) :
    Env.OuterCycleTargetsUnkept Ω' := by
  cases h with
  | resLoanKeep hr _ _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | resLoan hv hP hk' => cases hv; exact .resLoan rfl hP hk'
      | _ => simp only [reduceCtorEq] at *
  | resBorrowKeep hr _ _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hframe.envWrite_node hr hw (fun hf => absurd hf.not_target (by simp))
  | activatedResLoan hr _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | activatedResLoan hv hP hk' => cases hv; exact .activatedResLoan rfl hP hk'
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hr _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | activatedResBorrow hv hP hk' => cases hv; exact .activatedResBorrow rfl hP hk'
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hr _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | deadShrBorrow hr _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | shrBorrowKeep hr _ _ _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hr _ _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | shrLoan hv hP hk' => cases hv; exact .shrLoan rfl hP hk'
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowKeep hr _ _ _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | derefMutBorrow hv hP hk' => cases hv; exact .derefMutBorrow rfl hP hk'
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrowKeep hr _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hr _ _ hw =>
      refine hframe.envWrite_node hr hw (fun hf => hf.of_sameShape (by simp) ?_)
      intro e P w hk
      cases hk with
      | fakeMutLoan hv hP hk' => cases hv; exact .fakeMutLoan rfl hP hk'
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hr _ _ hw =>
      exact hframe.envWrite_node hr hw (fun hf => absurd hf.not_target (by simp))

/-- A simple end step drops a lifetime to `∅` and never introduces a new loan or
    borrow, so it cannot create a hard obligation. This is what lets
    `Env.ReorgInvariant.end_virtualMutLoan` follow its hard step by a local
    cleanup run without losing the strict `Env.hardCountIn` decrease. -/
private theorem DirectSimpleEnd.hardCount_le
    {Γ : BC.LftCtx} {Γ' : BC.LftCtx}
    {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω') :
    Ω'.hardCountIn Γ' ≤ Ω.hardCountIn Γ' := by
  cases h with
  | resLoanKeep hr hd hl hw | resBorrowKeep hr hd hl hw | cyclicResBorrowKeep hr hd hl hw =>
      have hb := Env.hardCount_write_balance (Γ := Γ') hr hw
      simp [Value.hardCountIn, Value.endingLifetimes] at hb
      omega
  | activatedResLoan hr hd hw | activatedResBorrow hr hd hw =>
      have hb := Env.hardCount_write_balance (Γ := Γ') hr hw
      simp [Value.hardCountIn, Value.endingLifetimes] at hb
      omega
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p τ_c inner
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance; omega
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ inner
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance; omega
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance
      omega
  | shrLoan hread hmem hdead hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance
      omega
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance
      omega
  | cyclicMutBorrowKeep hread hmem hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance
      omega
  | fakeMutLoan hread hmem hdead hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance
      omega
  | cyclicMutLoan hread hmem hdead hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp [BC.LftLiveOpt] at hbalance
      omega

theorem SimpleReorgEnd.hardCount_le
    {Γ : BC.LftCtx} {Γ' : BC.LftCtx}
    {Ω Ω' : Env}
    (h : SimpleReorgEnd Γ Ω Ω') :
    Ω'.hardCountIn Γ' ≤ Ω.hardCountIn Γ' := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail hprefix hlast ih =>
      exact Nat.le_trans hlast.hardCount_le ih

theorem SimpleReorgEnd.allValid
    {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env}
    (h : SimpleReorgEnd Γ Ω Ω')
    (hall : Env.AllValidLifetimes Γ' Ω) :
    Env.AllValidLifetimes Γ' Ω' := by
  induction h with
  | refl => exact hall
  | tail hprefix hlast ih =>
      exact hlast.allValid ih
theorem SimpleReorgEnd.toReorgEnd {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Ω Ω' : Env} (h : SimpleReorgEnd Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hsteps hstep ih =>
      exact ih.trans (.single hstep.toDirect)

/-- An ADT read after overwriting a non-ADT value by a non-ADT value with the same children
    is an ADT read before, with the same hidden list. -/
private theorem EnvWrite.adtRead_back_sameChildren {Ω Ω' : Env} {π q : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hna : ∀ T n c a t u η p, new ≠ .adt T n c a t u η p)
    (hch : ∀ e, new.childAt e = old.childAt e)
    {T : String} {n : Nat} {c : Bool} {a : Option (List (Option Lifetime))}
    {t : List BC.Value} {u : List Value} {ηs : List Lifetime} {p : Option BC.Value}
    (hq : EnvRead Ω' q (.adt T n c a t u ηs p)) :
    ∃ T₀ n₀ c₀ a₀ t₀ u₀ p₀, EnvRead Ω q (.adt T₀ n₀ c₀ a₀ t₀ u₀ ηs p₀) := by
  rcases hw.adtRead_cases hq with ⟨-, u₀, hq₀⟩ | ⟨S, rfl, hS⟩
  · exact ⟨_, _, _, _, _, _, _, hq₀⟩
  · cases S with
    | nil => exact absurd (hS.det (.base rfl rfl)).symm (hna _ _ _ _ _ _ _ _)
    | cons e S =>
        obtain ⟨child, hchild, hrest⟩ := Read.cons_iff.mp hS
        rw [hch e] at hchild
        obtain ⟨pos, P⟩ := π
        exact ⟨_, _, _, _, _, _, _, hr.append (Read.cons_iff.mpr ⟨child, hchild, hrest⟩)⟩

/-- A simple ending step keeps the hidden lists: its ADT reads are ADT reads before it. -/
private theorem DirectSimpleEnd.adtRead_back {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω') {q : Path} {T : String} {n : Nat} {c : Bool}
    {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
    {ηs : List Lifetime} {p : Option BC.Value}
    (hq : EnvRead Ω' q (.adt T n c a t u ηs p)) :
    ∃ T₀ n₀ c₀ a₀ t₀ u₀ p₀, EnvRead Ω q (.adt T₀ n₀ c₀ a₀ t₀ u₀ ηs p₀) := by
  cases h with
  | resLoanKeep hr _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | resBorrowKeep hr _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | cyclicResBorrowKeep hr _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | activatedResLoan hr _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | activatedResBorrow hr _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | deadMutBorrow hr _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | deadShrBorrow hr _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | shrBorrowKeep hr _ _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | shrLoan hr _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | mutBorrowKeep hr _ _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | cyclicMutBorrowKeep hr _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | fakeMutLoan hr _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq
  | cyclicMutLoan hr _ _ hw =>
      exact EnvWrite.adtRead_back_sameChildren hr hw (fun _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hq

private theorem Env.simpleEndStep
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hhard : Ω.AllNoHard (Γ.killSet Alpha))
    (hfuture : Ω.PendingFuturesValid (Γ.killSet Alpha))
    (hlists : ∀ {π : Path} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {ηs : List Lifetime} {p : Option BC.Value},
      EnvRead Ω π (.adt T n c a t u ηs p) → ∀ η ∈ ηs, BC.LftLive (Γ.killSet Alpha) η)
    (hpos : 0 < Ω.pendingCount (Γ.killSet Alpha)) :
    ∃ Ω',
      DirectSimpleEnd (Γ.killSet Alpha) Ω Ω' ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Ω'.AllNoHard (Γ.killSet Alpha) ∧
      Ω'.pendingCount (Γ.killSet Alpha) < Ω.pendingCount (Γ.killSet Alpha) := by
  obtain ⟨π, r, hread, hpending, hfree⟩ :=
    Env.pendingCount_pos_ready_read hpos
  have hvalid := hall.read hread
  have hnoHard := hhard.read hread
  cases hpending with
  | resLoan hr hd =>
      rename_i res ℓ α₀ α p c vis β₀ β f ts
      subst hr
      have hobs : ¬ BC.LftLiveOpt (Γ.killSet Alpha) α :=
        fun ha => hd ⟨hnoHard.1, ha, hnoHard.2.1, hfuture hread⟩
      obtain ⟨Ω', hw⟩ := hread.write_exists
        (new := .resLoan res ℓ α₀ none p c vis β₀ β f ts)
      refine ⟨Ω', .resLoanKeep hread hobs hnoHard.1 hw,
        hw.allValid hall hread ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨hvalid.1, trivial, hvalid.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
          not_not_intro trivial
        simp only [Value.pendingCount]
        rw [if_pos hobs, if_neg h0]
        omega
  | resBorrow hr hd =>
      rename_i res_b ℓ α₀ α p ts β₀ β f₀ f
      subst hr
      have hobs : ¬ BC.LftLiveOpt (Γ.killSet Alpha) β :=
        fun hb => hd ⟨hnoHard.1, hnoHard.2.1, hnoHard.2.2, hb⟩
      obtain ⟨Ω', hw⟩ := hread.write_exists
        (new := .resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f)
      refine ⟨Ω', .resBorrowKeep hread hobs hnoHard.2.2 hw,
        hw.allValid hall hread ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, trivial, hvalid.2.2.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
          not_not_intro trivial
        simp only [Value.pendingCount]
        rw [if_pos hobs, if_neg h0]
        omega
  | cyclicResLoan hr hd =>
      subst hr
      exact (hd ⟨hnoHard.1, hnoHard.2.1⟩).elim
  | cyclicResBorrow hr hd =>
      rename_i ℓ Α_c β₀ β f₀ f p ts
      subst hr
      have hobs : ¬ BC.LftLiveOpt (Γ.killSet Alpha) β := fun hb => hd ⟨hnoHard, hb⟩
      obtain ⟨Ω', hw⟩ := hread.write_exists (new := .cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts)
      refine ⟨Ω', .cyclicResBorrowKeep hread hobs hnoHard hw,
        hw.allValid hall hread ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨hvalid.1, trivial, hvalid.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
          not_not_intro trivial
        simp only [Value.pendingCount]
        rw [if_pos hobs, if_neg h0]
        omega
  | activatedResLoan hr hd =>
      rename_i α p c β f v
      subst hr
      obtain ⟨Ω', hw⟩ := hread.write_exists
        (new := .activatedResLoan (endLftOpt (Γ.killSet Alpha) α) p c
          (endLftOpt (Γ.killSet Alpha) β) f v)
      refine ⟨Ω', .activatedResLoan hread hd hw,
        hw.allValid hall hread ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨LftCtx.endLft_valid hvalid.1, LftCtx.endLft_valid hvalid.2.1, hvalid.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have hp := observer_pair_pending_pos hd
        simp only [Value.pendingCount, endLifetime_pending_zero]
        omega
  | activatedResBorrow hr hd =>
      rename_i α p β f v
      subst hr
      obtain ⟨Ω', hw⟩ := hread.write_exists
        (new := .activatedResBorrow (endLftOpt (Γ.killSet Alpha) α) p
          (endLftOpt (Γ.killSet Alpha) β) f v)
      refine ⟨Ω', .activatedResBorrow hread hd hw,
        hw.allValid hall hread ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨LftCtx.endLft_valid hvalid.1, LftCtx.endLft_valid hvalid.2.1, hvalid.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have hp := observer_pair_pending_pos hd
        simp only [Value.pendingCount, endLifetime_pending_zero]
        omega
  | mutLoanFixed hr hα =>
      subst hr
      exact (hα hnoHard.1).elim
  | mutLoanCurrent hr hα =>
      subst hr
      exact (hα hnoHard.2).elim
  | mutBorrowFixed hr hα =>
      subst hr
      exact (hα hnoHard.1).elim
  | mutBorrowCurrent hr hα =>
      rename_i ℓ α₀ α τ_p_0 τ_p v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .mutBorrow ℓ α₀ none τ_p_0 τ_p v)
      have hnewValid :
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v).AllValidLifetimes Γ :=
        ⟨hvalid.1, trivial, hvalid.2.2.1, hvalid.2.2.2⟩
      have hnewHard :
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v).NoHardPendingIn (Γ.killSet Alpha) :=
        hnoHard
      exact ⟨Ω',
        .mutBorrowKeep hread hα
          (BC.LftDead.of_not_valid hα)
          hnoHard.1 hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Γ.killSet Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftLiveOpt] at hα
          | some α =>
              change ¬ BC.LftLive (Γ.killSet Alpha) α at hα
              have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
                not_not_intro trivial
              have h1 : ¬ BC.LftLiveOpt (Γ.killSet Alpha) (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | deadMutBorrow hr hα =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c)
      have hnewValid :
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2⟩
      have hnewHard :
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c).NoHardPendingIn (Γ.killSet Alpha) :=
        by
          exact hnoHard
      exact ⟨Ω', .deadMutBorrow hread hα hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Γ.killSet Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftLiveOpt] at hα
          | some α =>
              change ¬ BC.LftLive (Γ.killSet Alpha) α at hα
              have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
                not_not_intro trivial
              have h1 : ¬ BC.LftLiveOpt (Γ.killSet Alpha) (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | cyclicMutLoan hr hα =>
      subst hr
      exact (hα hnoHard).elim
  | cyclicMutBorrow hr hα =>
      /- ReorgEnd-CyclicMutableBorrow-Keep: a cyclic mutable borrow is a dead
         borrow, so its retained lifetime may simply be dropped to `∅`, exactly
         as `ReorgEnd-DeadMutableBorrow` does. -/
      rename_i ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c)
      have hnewValid :
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2⟩
      have hnewHard :
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c).NoHardPendingIn (Γ.killSet Alpha) :=
        hnoHard
      exact ⟨Ω', .cyclicMutBorrowKeep hread hα hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Γ.killSet Alpha) hread hwrite (by
          cases β with
          | none => simp [BC.LftLiveOpt] at hα
          | some β =>
              change ¬ BC.LftLive (Γ.killSet Alpha) β at hα
              have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
                not_not_intro trivial
              have h1 : ¬ BC.LftLiveOpt (Γ.killSet Alpha) (some β : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | virtualMutLoanFixed hr hα =>
      subst hr
      exact (hα hnoHard.1).elim
  | virtualMutLoanCurrent hr hα =>
      subst hr
      exact (hα hnoHard.2.1).elim
  | fakeMutLoan hr hα =>
      rename_i α v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .fakeMutLoan none v)
      have hnewValid :
          (Value.fakeMutLoan none v).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2⟩
      have hnewHard :
          (Value.fakeMutLoan none v).NoHardPendingIn (Γ.killSet Alpha) :=
        hnoHard
      exact ⟨Ω', .fakeMutLoan hread hα
          (BC.LftDead.of_not_valid hα) hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Γ.killSet Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftLiveOpt] at hα
          | some α =>
              change ¬ BC.LftLive (Γ.killSet Alpha) α at hα
              have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
                not_not_intro trivial
              have h1 : ¬ BC.LftLiveOpt (Γ.killSet Alpha) (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | shrLoan hr hα =>
      rename_i vis ℓ α v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .shrLoan vis ℓ none v)
      have hnewValid :
          (Value.shrLoan vis ℓ none v).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2⟩
      have hnewHard :
          (Value.shrLoan vis ℓ none v).NoHardPendingIn (Γ.killSet Alpha) :=
        hnoHard
      exact ⟨Ω', .shrLoan hread hα
          (BC.LftDead.of_not_valid hα) hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Γ.killSet Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftLiveOpt] at hα
          | some α =>
              change ¬ BC.LftLive (Γ.killSet Alpha) α at hα
              have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
                not_not_intro trivial
              have h1 : ¬ BC.LftLiveOpt (Γ.killSet Alpha) (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | shrBorrowFixed hr hα =>
      subst hr
      exact (hα hnoHard).elim
  | shrBorrowCurrent hr hα =>
      rename_i ℓ α₀ τ₀ α τ
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .shrBorrow ℓ α₀ τ₀ none τ)
      have hnewValid :
          (Value.shrBorrow ℓ α₀ τ₀ none τ).AllValidLifetimes Γ :=
        ⟨hvalid.1, hvalid.2.1, trivial, hvalid.2.2.2⟩
      have hnewHard :
          (Value.shrBorrow ℓ α₀ τ₀ none τ).NoHardPendingIn (Γ.killSet Alpha) :=
        hnoHard
      exact ⟨Ω',
        .shrBorrowKeep hread hα
          (BC.LftDead.of_not_valid hα)
          hnoHard hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Γ.killSet Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftLiveOpt] at hα
          | some α =>
              change ¬ BC.LftLive (Γ.killSet Alpha) α at hα
              have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
                not_not_intro trivial
              have h1 : ¬ BC.LftLiveOpt (Γ.killSet Alpha) (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | deadShrBorrow hr hα =>
      rename_i α τ₀ τ
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .deadShrBorrow none τ₀ τ)
      have hnewValid :
          (Value.deadShrBorrow none τ₀ τ).AllValidLifetimes Γ :=
        ⟨trivial, hvalid.2.1, hvalid.2.2⟩
      have hnewHard :
          (Value.deadShrBorrow none τ₀ τ).NoHardPendingIn (Γ.killSet Alpha) := by
        exact hnoHard
      exact ⟨Ω', .deadShrBorrow hread hα hwrite,
        hwrite.allValid hall hread hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Γ.killSet Alpha) hread hwrite (by
          cases α with
          | none => simp [BC.LftLiveOpt] at hα
          | some α =>
              change ¬ BC.LftLive (Γ.killSet Alpha) α at hα
              have h0 : ¬¬ BC.LftLiveOpt (Γ.killSet Alpha) (none : Option Lifetime) :=
                not_not_intro trivial
              have h1 : ¬ BC.LftLiveOpt (Γ.killSet Alpha) (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | adtHidden hr hdead =>
      subst hr
      obtain ⟨η, hη, hd⟩ := hdead
      exact absurd (hlists hread η hη) hd

theorem Env.simpleEndRun
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hhard : Ω.AllNoHard (Γ.killSet Alpha))
    (hfuture : Ω.PendingFuturesValid (Γ.killSet Alpha))
    (hlists : ∀ {π : Path} {T : String} {n : Nat} {c : Bool}
      {a : Option (List (Option Lifetime))} {t : List BC.Value} {u : List Value}
      {ηs : List Lifetime} {p : Option BC.Value},
      EnvRead Ω π (.adt T n c a t u ηs p) → ∀ η ∈ ηs, BC.LftLive (Γ.killSet Alpha) η) :
    ∃ Ω',
      SimpleReorgEnd (Γ.killSet Alpha) Ω Ω' ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Ω'.AllNoHard (Γ.killSet Alpha) ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) := by
  induction hmeasure : Ω.pendingCount (Γ.killSet Alpha) using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hz : Ω.pendingCount (Γ.killSet Alpha) = 0
    · exact ⟨Ω, Relation.ReflTransGen.refl, hall, hhard,
        Env.pendingCount_eq_zero.mp hz⟩
    · have hpos : 0 < Ω.pendingCount (Γ.killSet Alpha) :=
        Nat.pos_of_ne_zero hz
      obtain ⟨Ω₁, hstep, hall₁, hhard₁, hlt⟩ :=
        Env.simpleEndStep hall hhard hfuture hlists hpos
      obtain ⟨Ω', hsteps, hall', hhard', hnone⟩ :=
        ih (Ω₁.pendingCount (Γ.killSet Alpha)) (by omega)
          hall₁ hhard₁ (hstep.pendingFuturesValid hfuture) (fun hq η hη => by
            obtain ⟨_, _, _, _, _, _, _, hq₀⟩ := hstep.adtRead_back hq
            exact hlists hq₀ η hη) rfl
      exact ⟨Ω',
        Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single hstep) hsteps,
        hall', hhard', hnone⟩

end BorrowCheck.LLBCA

end
