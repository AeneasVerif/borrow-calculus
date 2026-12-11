module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Pending
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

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

/-- A write keeps the validity of the bindings in a fixed context. -/
theorem EnvWrite.allValid_in {Γv : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {new : Value} (hval : ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes Γv)
    (hnew : new.AllValidLifetimes Γv) (hw : EnvWrite Ω π new Ω') :
    ∀ p ∈ Ω'.bindings, p.2.AllValidLifetimes Γv := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      obtain ⟨⟨b, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      intro p hp
      rw [Env.bindings_update _ _ _ hget] at hp
      rcases List.mem_or_eq_of_mem_set hp with hp | rfl
      · exact hval p hp
      · exact (hval _ (List.mem_of_getElem? hget)).write hwv hnew

theorem EnvWrite.allValid
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hread : EnvRead Ω π old)
    (hh : new.hidden = old.hidden)
    (hnew : new.AllValidLifetimes (Γ.extend Ω.hidden []))
    (hwrite : EnvWrite Ω π new Ω') :
    Env.AllValidLifetimes Γ Ω' := by
  have he := hwrite.hidden_eq hread hh
  unfold Env.AllValidLifetimes at hall ⊢
  simp only [Value.AllValidLifetimes.hctx_iff] at hall ⊢
  rw [he]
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
    {Γ : BC.LftCtx} {α : Option Lifetime} (hα : ¬ BC.LftValid Γ α) :
    BC.LftDead Γ α := by
  cases α with
  | none => exact (hα (Or.inl rfl)).elim
  | some α => exact .dead rfl (fun h => hα (BC.LftValid_some.mpr h))

/-- `BC.LftCtx.endLft` on the optional free lifetimes stored in LLBCα values:
    a dead lifetime becomes `∅`. -/
noncomputable def endLftOpt (Γ : BC.LftCtx) (α : Option Lifetime) : Option Lifetime :=
  if BC.LftDead Γ α then none else α

private theorem LftCtx.endLft_valid {Γ Γ' : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftValid Γ' α) : BC.LftValid Γ' (endLftOpt Γ α) := by
  unfold endLftOpt
  split
  · exact Or.inl rfl
  · exact h

private theorem endLifetime_pending_zero (Γ : BC.LftCtx) (α : Option Lifetime) :
    (if ¬ BC.LftValid Γ (endLftOpt Γ α) then 1 else 0) = 0 := by
  cases α with
  | none => simp [endLftOpt, BC.LftValid]
  | some α =>
      by_cases hl : BC.LftLive Γ α
      · have hd : ¬ BC.LftDead Γ (some α) := fun hd => hd.not_live hl
        rw [show endLftOpt Γ (some α) = some α from if_neg hd]
        rw [if_neg (not_not_intro (BC.LftValid_some.mpr hl))]
      · have hd := BC.LftDead.of_not_valid (α := some α) (fun h => hl (BC.LftValid_some.mp h))
        rw [show endLftOpt Γ (some α) = none from if_pos hd]
        simp [BC.LftValid]

private theorem observer_pair_pending_pos {Γ : BC.LftCtx} {α β : Option Lifetime}
    (h : ¬ (BC.LftValid Γ α ∧ BC.LftValid Γ β)) :
    0 < (if ¬ BC.LftValid Γ α then 1 else 0) +
      (if ¬ BC.LftValid Γ β then 1 else 0) := by
  by_cases ha : BC.LftValid Γ α
  · have hb : ¬ BC.LftValid Γ β := fun hb => h ⟨ha, hb⟩
    rw [if_neg (not_not_intro ha), if_pos hb]
    omega
  · simp only [if_pos ha]
    omega

/-- The only soft observer no longer counted separately by the hard budget. -/
def Value.PendingFutureValid (Γ : BC.LftCtx) : Value → Prop
  | .resLoan _ _ _ _ _ _ _ _ β _ _ => BC.LftValid Γ β
  | _ => True

def Env.PendingFuturesValid (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ {π v}, EnvRead Ω π v → v.PendingFutureValid Γ

theorem Value.NoHardPendingIn.pendingFutureValid {v : Value}
    (hn : v.NoHardPendingIn Γ) (hw : v.WellFormed D Δ Γ Α true) :
    v.PendingFutureValid Γ := by
  cases v with
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨β', hβ, hb⟩ := hw.2.1.live_right β₀ rfl hn.2.1
      cases β with
      | none => cases hβ
      | some β =>
          cases hβ
          exact BC.LftValid_some.mpr hb
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | cyclicResLoan | box | adt | variants | bot | ifThenElse | fnPtr => trivial

theorem Value.NoHardPendingIn.pendingFuturesValid {v : Value}
    (hn : v.NoHardPendingIn Γ) (hw : v.WellFormed D Δ Γ Α true)
    {Q : PathElems} {w : Value} (hr : Read v Q w) (hD : D.WellFormed := by assumption) :
    w.PendingFutureValid Γ :=
  (hn.read hr).pendingFutureValid (hw.read_at hr)

theorem Env.AllNoHard.pendingFuturesValid {Ω : Env} (hn : Ω.AllNoHard Γ)
    (hw : Ω.WellFormed D Δ Γ true) : Ω.PendingFuturesValid (Env.hctx Γ Ω) := by
  intro π v hr
  exact ((hn.read hr).monoLive fun a h => (Env.hctx_live_mem_iff Γ _ a).2 (Or.inl h)
    ).pendingFutureValid (Env.wellFormed_read_at hw.bindingsWf hr hw.declsWf)

private theorem Write.pendingFutureValid_root {v v' new : Value} {Q : PathElems}
    (h : Write v Q new v') (hq : Q ≠ []) (hv : v.PendingFutureValid Γ) :
    v'.PendingFutureValid Γ := by
  cases h with
  | base hq' hv' => exact (hq hq').elim
  | resLoan hs hp ht hi => subst hs; subst ht; exact hv
  | var hs hp ht hi | derefBox hs hp ht hi | derefMutBorrow hs hp ht hi | pinnedMutBorrow hs hp ht hi
  | cyclicMutBorrow hs hp ht hi
  | virtualMutLoan hs hp ht hi | fakeMutLoan hs hp ht hi | shrLoan hs hp ht hi
  | activatedResBorrow hs hp ht hi | activatedResLoan hs hp ht hi | cyclicResLoan hs hp ht hi
  | bot hs hp ht hi | deadMutBorrow hs hp ht hi | deadShrBorrow hs hp ht hi
  | fieldTuple hs hg hp ht hi | fieldAdt hs hg hp ht hi | fieldVariants hs hg hp ht hi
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
      (¬ BC.LftValid Γ α) → BC.LftLive Γ α₀ →
      EnvWrite Ω π (.resLoan res ℓ α₀ none p c vis β₀ β f ts) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | resBorrowKeep : ∀ {π res_b ℓ α₀ α p ts β₀ β f₀ f},
      EnvRead Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) →
      (¬ BC.LftValid Γ β) → BC.LftLive Γ β₀ →
      EnvWrite Ω π (.resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | cyclicResBorrowKeep : ∀ {π ℓ Α_c β₀ β f₀ f p ts},
      EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      (¬ BC.LftValid Γ β) → BC.LftLive Γ β₀ →
      EnvWrite Ω π (.cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | activatedResLoan : ∀ {π α p c β f v},
      EnvRead Ω π (.activatedResLoan α p c β f v) →
      (¬ (BC.LftValid Γ α ∧ BC.LftValid Γ β)) →
      EnvWrite Ω π (.activatedResLoan (endLftOpt Γ α) p c
        (endLftOpt Γ β) f v) Ω' → DirectSimpleEnd Γ Ω Ω'
  | activatedResBorrow : ∀ {π α p β f v},
      EnvRead Ω π (.activatedResBorrow α p β f v) →
      (¬ (BC.LftValid Γ α ∧ BC.LftValid Γ β)) →
      EnvWrite Ω π (.activatedResBorrow (endLftOpt Γ α) p
        (endLftOpt Γ β) f v) Ω' → DirectSimpleEnd Γ Ω Ω'
  | deadMutBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value},
      EnvRead Ω π (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?) →
      (¬ BC.LftValid Γ α) →
      EnvWrite Ω π (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v?) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  /-- ReorgEnd-PinnedMutableBorrow-Reset: the twin of `deadMutBorrow` on the dead current view
      of a pinned mutable borrow. -/
  | pinnedMutBorrowReset : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Ty} {v : Value},
      EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v) →
      (¬ BC.LftValid Γ β) →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | deadShrBorrow : ∀ {π : Path} {α : Option Lifetime}
      {τ₀ τ : BC.Ty} {v? : Option Value},
      EnvRead Ω π (.deadShrBorrow α τ₀ τ v?) →
      (¬ BC.LftValid Γ α) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ v?) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | shrBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) →
      (¬ BC.LftValid Γ α) →
      BC.LftDead Γ α →
      BC.LftLive Γ α₀ →
      EnvWrite Ω π (.shrBorrow ℓ α₀ τ₀ none τ) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | shrLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime} {v : Value},
      EnvRead Ω π (.shrLoan vis ℓ α v) →
      (¬ BC.LftValid Γ α) →
      BC.LftDead Γ α →
      EnvWrite Ω π (.shrLoan vis ℓ none v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | mutBorrowKeep : ∀ {π : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {v : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      (¬ BC.LftValid Γ α) →
      BC.LftDead Γ α →
      BC.LftLive Γ α₀ →
      EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  /-- A cyclic mutable borrow is a dead borrow, so — exactly like
      `deadMutBorrow` — its retained lifetime may simply be dropped to `∅`. -/
  | cyclicMutBorrowKeep : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) →
      (¬ BC.LftValid Γ β) →
      EnvWrite Ω π (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  | fakeMutLoan : ∀ {π : Path} {α : Option Lifetime}
      {v : Value},
      EnvRead Ω π (.fakeMutLoan α v) →
      (¬ BC.LftValid Γ α) →
      BC.LftDead Γ α →
      EnvWrite Ω π (.fakeMutLoan none v) Ω' →
      DirectSimpleEnd Γ Ω Ω'
  /-- ReorgEnd-CyclicMutableLoan: a cyclic mutable loan stores no value, so its
      current lifetime may be dropped to `∅` as soon as it is dead, exactly like
      `shrLoan` / `fakeMutLoan`. -/
  | cyclicMutLoan : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (¬ BC.LftValid Γ α) →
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
      rename_i π α p₀ p c₀ c inner
      cases inner with
      | none =>
          exact hw.pendingFuturesValid hr hh
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            trivial hread
      | some w =>
          exact hw.pendingFuturesValid hr hh
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            trivial hread
  | pinnedMutBorrowReset hr hd hw =>
      exact hw.pendingFuturesValid hr hh
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) trivial hread
  | deadShrBorrow hr hd hw =>
      rename_i π α τ₀ τ inner
      cases inner with
      | none =>
          exact hw.pendingFuturesValid hr hh
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            trivial hread
      | some w =>
          exact hw.pendingFuturesValid hr hh
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            trivial hread
theorem DirectSimpleEnd.toDirect {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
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
  | pinnedMutBorrowReset hread hmem hwrite =>
      exact .pinnedMutBorrowReset hread (BC.LftDead.of_not_valid hmem) hwrite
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
      apply hw.allValid hall hr (by simp only [Value.hidden])
      exact ⟨hs.1, (Or.inl rfl), hs.2.2⟩
  | resBorrowKeep hr hd hl hw =>
      have hs := hall.read hr
      apply hw.allValid hall hr (by simp only [Value.hidden])
      exact ⟨hs.1, hs.2.1, hs.2.2.1, (Or.inl rfl), hs.2.2.2.2⟩
  | activatedResLoan hr hd hw | activatedResBorrow hr hd hw =>
      have hs := hall.read hr
      apply hw.allValid hall hr (by simp only [Value.hidden])
      exact ⟨LftCtx.endLft_valid hs.1, LftCtx.endLft_valid hs.2.1, hs.2.2⟩
  | deadMutBorrow hread hmem hwrite =>
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c v?
      have hold := hall.read hread
      cases v? with
      | none =>
          have hnew :
              (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes
                (Γ'.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hold.2.1, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2⟩
          exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
      | some w =>
          have hnew :
              (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c (some w)).AllValidLifetimes
                (Γ'.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hold.2.1, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2.1, hold.2.2.2.2.2⟩
          exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | pinnedMutBorrowReset hread hmem hwrite =>
      rename_i π ℓ α₀ β τ_p_0 τ_p τ_c v
      have hold := hall.read hread
      have hnew :
          (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v).AllValidLifetimes
            (Γ'.extend Ω.hidden []) :=
        ⟨hold.1, (Or.inl rfl), hold.2.2⟩
      exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ₀ τ v?
      have hold := hall.read hread
      cases v? with
      | none =>
          have hnew : (Value.deadShrBorrow none τ₀ τ none).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hold.2.1, hold.2.2⟩
          exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
      | some w =>
          have hnew : (Value.deadShrBorrow none τ₀ τ (some w)).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hold.2.1, hold.2.2.1, hold.2.2.2⟩
          exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ τ₀ α τ
      have hold := hall.read hread
      have hnew :
          (Value.shrBorrow ℓ α₀ τ₀ none τ).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
        ⟨hold.1, hold.2.1, (Or.inl rfl), hold.2.2.2⟩
      exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | shrLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ α v
      have hold := hall.read hread
      have hnew :
          (Value.shrLoan vis ℓ none v).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hold.2⟩
      exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | cyclicMutBorrowKeep hread hmem hwrite =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v
      have hold := hall.read hread
      have hnew :
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hold.2.1, hold.2.2.1, hold.2.2.2⟩
      exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      rename_i π ℓ α₀ α τ_p_0 τ_p v
      have hold := hall.read hread
      have hnew :
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
        ⟨hold.1, (Or.inl rfl), hold.2.2.1, hold.2.2.2⟩
      exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | fakeMutLoan hread hmem hdead hwrite =>
      rename_i π α v
      have hold := hall.read hread
      have hnew :
          (Value.fakeMutLoan none v).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hold.2⟩
      exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
  | cyclicMutLoan hread hmem hdead hwrite =>
      rename_i π vis ℓ Α_c α τ_f τs
      have hold := hall.read hread
      have hnew :
          (Value.cyclicMutLoan vis ℓ Α_c none τ_f τs).AllValidLifetimes (Γ'.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hold.2⟩
      exact hwrite.allValid hall hread (by simp only [Value.hidden]) hnew
/-- A simple end step rewrites lifetimes only: it keeps the hidden list. -/
theorem DirectSimpleEnd.hidden_eq {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectSimpleEnd Γ Ω Ω') :
    Ω'.hidden = Ω.hidden := by
  cases h with
  | resLoanKeep hr _ _ hw | resBorrowKeep hr _ _ hw | cyclicResBorrowKeep hr _ _ hw
  | activatedResLoan hr _ hw | activatedResBorrow hr _ hw
  | pinnedMutBorrowReset hr _ hw
  | shrBorrowKeep hr _ _ _ hw | shrLoan hr _ _ hw
  | mutBorrowKeep hr _ _ _ hw | cyclicMutBorrowKeep hr _ hw | fakeMutLoan hr _ _ hw
  | cyclicMutLoan hr _ _ hw =>
      exact hw.hidden_eq hr (by simp only [Value.hidden])
  | deadMutBorrow hr _ hw | deadShrBorrow hr _ hw =>
      cases ‹Option Value› with
      | none => exact hw.hidden_eq hr (by simp only [Value.hidden])
      | some w => exact hw.hidden_eq hr (by simp only [Value.hidden])

private theorem endLftOpt_eq_some {Γ : BC.LftCtx} {α : Option Lifetime} {x : Lifetime}
    (h : endLftOpt Γ α = some x) : α = some x := by
  unfold endLftOpt at h
  split at h
  · cases h
  · exact h

/-- **The *outer frames are frozen* invariant survives a simple end step.**

    Every `DirectSimpleEnd` rule replaces one or two dead optional lifetimes by `∅` and
    rebuilds the value out of its own components, so the lifetimes of its BC view and its
    initial lifetimes BC sees can only shrink (`doc/Proofs/llbca.typ`, § Environments). -/
theorem DirectSimpleEnd.outerFramesFrozen
    {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env}
    (h : DirectSimpleEnd Γ Ω Ω')
    (hfrozen : Env.OuterFramesFrozen Γ' Ω) :
    Env.OuterFramesFrozen Γ' Ω' := by
  have hsub : ∀ {π : Path} {old new : Value}, EnvRead Ω π old → EnvWrite Ω π new Ω' →
      new.toBC.lifetimes ∪ new.initLfts ⊆ old.toBC.lifetimes ∪ old.initLfts →
      Env.OuterFramesFrozen Γ' Ω' :=
    fun hr hw hs => hfrozen.envWrite hr hw (fun hold => hs.trans hold)
  cases h with
  | resLoanKeep hr hd hl hw =>
      rename_i π res vis ℓ α₀ α p c β₀ β f ts
      refine hsub hr hw ?_
      intro x hx
      cases res with
      | false =>
          cases vis with
          | false => simpa [Value.toBC, Value.initLfts] using hx
          | true => simpa [Value.toBC, Value.initLfts] using hx
      | true =>
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto
  | resBorrowKeep hr hd hl hw =>
      rename_i π res_b ℓ α₀ α p ts β₀ β f₀ f
      refine hsub hr hw ?_
      intro x hx
      cases res_b with
      | false =>
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto
      | true =>
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto
  | cyclicResBorrowKeep hr hd hl hw =>
      refine hsub hr hw ?_
      intro x hx
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto
  | activatedResLoan hr hd hw =>
      rename_i π α p c β f v
      refine hsub hr hw ?_
      intro x hx
      have hα := @endLftOpt_eq_some Γ α x
      have hβ := @endLftOpt_eq_some Γ β x
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto
  | activatedResBorrow hr hd hw =>
      rename_i π α p β f v
      refine hsub hr hw ?_
      intro x hx
      have hα := @endLftOpt_eq_some Γ α x
      have hβ := @endLftOpt_eq_some Γ β x
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto
  | deadMutBorrow hread hmem hwrite | deadShrBorrow hread hmem hwrite
  | pinnedMutBorrowReset hread hmem hwrite
  | shrBorrowKeep hread hmem _ _ hwrite | mutBorrowKeep hread hmem _ _ hwrite
  | cyclicMutBorrowKeep hread hmem hwrite | fakeMutLoan hread hmem _ hwrite =>
      refine hsub hread hwrite ?_
      intro x hx
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto
  | @shrLoan π vis ℓ α v hread hmem _ hwrite =>
      refine hsub hread hwrite ?_
      intro x hx
      cases vis with
      | false => simpa [Value.toBC, Value.initLfts] using hx
      | true =>
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hread hmem _ hwrite =>
      refine hsub hread hwrite ?_
      intro x hx
      cases vis with
      | false => simpa [Value.toBC, Value.initLfts] using hx
      | true =>
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto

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
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c inner
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      cases inner with
      | none => simp at hbalance; omega
      | some w => simp at hbalance; omega
  | pinnedMutBorrowReset hread hmem hwrite =>
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      simp at hbalance; omega
  | deadShrBorrow hread hmem hwrite =>
      rename_i π α τ₀ τ inner
      have hbalance :=
        Env.hardCount_write_balance (Γ := Γ') hread hwrite
      cases inner with
      | none => simp at hbalance; omega
      | some w => simp at hbalance; omega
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
      simp [BC.LftValid] at hbalance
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
    {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : SimpleReorgEnd Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail hsteps hstep ih =>
      exact ih.trans (.single hstep.toDirect)

theorem SimpleReorgEnd.hidden_eq {Γ : BC.LftCtx} {Ω Ω' : Env} (h : SimpleReorgEnd Γ Ω Ω') :
    Ω'.hidden = Ω.hidden := by
  induction h with
  | refl => rfl
  | tail _ hlast ih => exact hlast.hidden_eq.trans ih

private theorem Env.simpleEndStep
    {Γ Ξ : BC.LftCtx}
    {Ω : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hhard : Ω.AllNoHard Ξ)
    (hfuture : Ω.PendingFuturesValid Ξ)
    (hpos : 0 < Ω.pendingCount Ξ) :
    ∃ Ω',
      DirectSimpleEnd Ξ Ω Ω' ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Ω'.AllNoHard Ξ ∧
      Ω'.pendingCount Ξ < Ω.pendingCount Ξ := by
  obtain ⟨π, r, hread, hpending, hfree⟩ :=
    Env.pendingCount_pos_ready_read hpos
  have hvalid := hall.read hread
  have hnoHard := hhard.read hread
  cases hpending with
  | resLoan hr hd =>
      rename_i res ℓ α₀ α p c vis β₀ β f ts
      subst hr
      have hobs : ¬ BC.LftValid Ξ α :=
        fun ha => hd ⟨hnoHard.1, ha, hnoHard.2.1, hfuture hread⟩
      obtain ⟨Ω', hw⟩ := hread.write_exists
        (new := .resLoan res ℓ α₀ none p c vis β₀ β f ts)
      refine ⟨Ω', .resLoanKeep hread hobs hnoHard.1 hw,
        hw.allValid hall hread (by simp only [Value.hidden]) ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨hvalid.1, (Or.inl rfl), hvalid.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
          not_not_intro (Or.inl rfl)
        simp only [Value.pendingCount]
        rw [if_pos hobs, if_neg h0]
        omega
  | resBorrow hr hd =>
      rename_i res_b ℓ α₀ α p ts β₀ β f₀ f
      subst hr
      have hobs : ¬ BC.LftValid Ξ β :=
        fun hb => hd ⟨hnoHard.1, hnoHard.2.1, hnoHard.2.2, hb⟩
      obtain ⟨Ω', hw⟩ := hread.write_exists
        (new := .resBorrow res_b ℓ α₀ α p ts β₀ none f₀ f)
      refine ⟨Ω', .resBorrowKeep hread hobs hnoHard.2.2 hw,
        hw.allValid hall hread (by simp only [Value.hidden]) ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨hvalid.1, hvalid.2.1, hvalid.2.2.1, (Or.inl rfl), hvalid.2.2.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
          not_not_intro (Or.inl rfl)
        simp only [Value.pendingCount]
        rw [if_pos hobs, if_neg h0]
        omega
  | cyclicResLoan hr hd =>
      subst hr
      exact (hd ⟨hnoHard.1, hnoHard.2.1⟩).elim
  | cyclicResBorrow hr hd =>
      rename_i ℓ Α_c β₀ β f₀ f p ts
      subst hr
      have hobs : ¬ BC.LftValid Ξ β := fun hb => hd ⟨hnoHard, hb⟩
      obtain ⟨Ω', hw⟩ := hread.write_exists (new := .cyclicResBorrow ℓ Α_c β₀ none f₀ f p ts)
      refine ⟨Ω', .cyclicResBorrowKeep hread hobs hnoHard hw,
        hw.allValid hall hread (by simp only [Value.hidden]) ?_, hw.allNoHard hhard hread ?_, ?_⟩
      · exact ⟨hvalid.1, (Or.inl rfl), hvalid.2.2⟩
      · simpa only [Value.NoHardPendingIn] using hnoHard
      · apply Env.pendingCount_write_lt hread hw
        have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
          not_not_intro (Or.inl rfl)
        simp only [Value.pendingCount]
        rw [if_pos hobs, if_neg h0]
        omega
  | activatedResLoan hr hd =>
      rename_i α p c β f v
      subst hr
      obtain ⟨Ω', hw⟩ := hread.write_exists
        (new := .activatedResLoan (endLftOpt Ξ α) p c
          (endLftOpt Ξ β) f v)
      refine ⟨Ω', .activatedResLoan hread hd hw,
        hw.allValid hall hread (by simp only [Value.hidden]) ?_, hw.allNoHard hhard hread ?_, ?_⟩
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
        (new := .activatedResBorrow (endLftOpt Ξ α) p
          (endLftOpt Ξ β) f v)
      refine ⟨Ω', .activatedResBorrow hread hd hw,
        hw.allValid hall hread (by simp only [Value.hidden]) ?_, hw.allNoHard hhard hread ?_, ?_⟩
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
  | pinnedMutBorrowFixed hr hα =>
      subst hr
      exact (hα hnoHard.1).elim
  | pinnedMutBorrowCurrent hr hβ =>
      /- ReorgEnd-PinnedMutableBorrow-Reset: the dead current view is reset to `∅`. -/
      rename_i ℓ α₀ β τ_p_0 τ_p τ_c v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v)
      have hnewValid :
          (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v).AllValidLifetimes
            (Γ.extend Ω.hidden []) :=
        ⟨hvalid.1, (Or.inl rfl), hvalid.2.2⟩
      have hnewHard :
          (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c v).NoHardPendingIn Ξ :=
        hnoHard
      exact ⟨Ω', .pinnedMutBorrowReset hread hβ hwrite,
        hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Ξ) hread hwrite (by
          cases β with
          | none => simp [BC.LftValid] at hβ
          | some β =>
              have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                not_not_intro (Or.inl rfl)
              have h1 : ¬ BC.LftValid Ξ (some β : Option Lifetime) := hβ
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | mutBorrowCurrent hr hα =>
      rename_i ℓ α₀ α τ_p_0 τ_p v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists
          (new := .mutBorrow ℓ α₀ none τ_p_0 τ_p v)
      have hnewValid :
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨hvalid.1, (Or.inl rfl), hvalid.2.2.1, hvalid.2.2.2⟩
      have hnewHard :
          (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v).NoHardPendingIn Ξ :=
        hnoHard
      exact ⟨Ω',
        .mutBorrowKeep hread hα
          (BC.LftDead.of_not_valid hα)
          hnoHard.1 hwrite,
        hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Ξ) hread hwrite (by
          cases α with
          | none => simp [BC.LftValid] at hα
          | some α =>
              have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                not_not_intro (Or.inl rfl)
              have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | deadMutBorrow hr hα =>
      rename_i α τ_p_0 τ_p τ_c_0 τ_c v?
      subst hr
      cases v? with
      | none =>
          obtain ⟨Ω', hwrite⟩ :=
            hread.write_exists
              (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none)
          have hnewValid :
              (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).AllValidLifetimes (Γ.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2⟩
          have hnewHard :
              (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).NoHardPendingIn Ξ := hnoHard
          exact ⟨Ω', .deadMutBorrow hread hα hwrite,
            hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
            hwrite.allNoHard hhard hread hnewHard,
            Env.pendingCount_write_lt
              (Γ := Ξ) hread hwrite (by
              cases α with
              | none => simp [BC.LftValid] at hα
              | some α =>
                  have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                    not_not_intro (Or.inl rfl)
                  have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
                  simp only [Value.pendingCount]
                  rw [if_neg h0, if_pos h1]
                  omega)⟩
      | some w =>
          obtain ⟨Ω', hwrite⟩ :=
            hread.write_exists
              (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c (some w))
          have hnewValid :
              (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c (some w)).AllValidLifetimes (Γ.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1,
              hvalid.2.2.2.2.2⟩
          have hnewHard :
              (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c (some w)).NoHardPendingIn Ξ := hnoHard
          exact ⟨Ω', .deadMutBorrow hread hα hwrite,
            hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
            hwrite.allNoHard hhard hread hnewHard,
            Env.pendingCount_write_lt
              (Γ := Ξ) hread hwrite (by
              cases α with
              | none => simp [BC.LftValid] at hα
              | some α =>
                  have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                    not_not_intro (Or.inl rfl)
                  have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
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
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2⟩
      have hnewHard :
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c).NoHardPendingIn Ξ :=
        hnoHard
      exact ⟨Ω', .cyclicMutBorrowKeep hread hα hwrite,
        hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Ξ) hread hwrite (by
          cases β with
          | none => simp [BC.LftValid] at hα
          | some β =>
              have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                not_not_intro (Or.inl rfl)
              have h1 : ¬ BC.LftValid Ξ (some β : Option Lifetime) := hα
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
          (Value.fakeMutLoan none v).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hvalid.2⟩
      have hnewHard :
          (Value.fakeMutLoan none v).NoHardPendingIn Ξ :=
        hnoHard
      exact ⟨Ω', .fakeMutLoan hread hα
          (BC.LftDead.of_not_valid hα) hwrite,
        hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Ξ) hread hwrite (by
          cases α with
          | none => simp [BC.LftValid] at hα
          | some α =>
              have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                not_not_intro (Or.inl rfl)
              have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | shrLoan hr hα =>
      rename_i vis ℓ α v
      subst hr
      obtain ⟨Ω', hwrite⟩ :=
        hread.write_exists (new := .shrLoan vis ℓ none v)
      have hnewValid :
          (Value.shrLoan vis ℓ none v).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨(Or.inl rfl), hvalid.2⟩
      have hnewHard :
          (Value.shrLoan vis ℓ none v).NoHardPendingIn Ξ :=
        hnoHard
      exact ⟨Ω', .shrLoan hread hα
          (BC.LftDead.of_not_valid hα) hwrite,
        hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Ξ) hread hwrite (by
          cases α with
          | none => simp [BC.LftValid] at hα
          | some α =>
              have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                not_not_intro (Or.inl rfl)
              have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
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
          (Value.shrBorrow ℓ α₀ τ₀ none τ).AllValidLifetimes (Γ.extend Ω.hidden []) :=
        ⟨hvalid.1, hvalid.2.1, (Or.inl rfl), hvalid.2.2.2⟩
      have hnewHard :
          (Value.shrBorrow ℓ α₀ τ₀ none τ).NoHardPendingIn Ξ :=
        hnoHard
      exact ⟨Ω',
        .shrBorrowKeep hread hα
          (BC.LftDead.of_not_valid hα)
          hnoHard hwrite,
        hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
        hwrite.allNoHard hhard hread hnewHard,
        Env.pendingCount_write_lt
          (Γ := Ξ) hread hwrite (by
          cases α with
          | none => simp [BC.LftValid] at hα
          | some α =>
              have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                not_not_intro (Or.inl rfl)
              have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
              simp only [Value.pendingCount]
              rw [if_neg h0, if_pos h1]
              omega)⟩
  | deadShrBorrow hr hα =>
      rename_i α τ₀ τ v?
      subst hr
      cases v? with
      | none =>
          obtain ⟨Ω', hwrite⟩ :=
            hread.write_exists
              (new := .deadShrBorrow none τ₀ τ none)
          have hnewValid :
              (Value.deadShrBorrow none τ₀ τ none).AllValidLifetimes (Γ.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hvalid.2.1, hvalid.2.2⟩
          have hnewHard :
              (Value.deadShrBorrow none τ₀ τ none).NoHardPendingIn Ξ := hnoHard
          exact ⟨Ω', .deadShrBorrow hread hα hwrite,
            hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
            hwrite.allNoHard hhard hread hnewHard,
            Env.pendingCount_write_lt
              (Γ := Ξ) hread hwrite (by
              cases α with
              | none => simp [BC.LftValid] at hα
              | some α =>
                  have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                    not_not_intro (Or.inl rfl)
                  have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
                  simp only [Value.pendingCount]
                  rw [if_neg h0, if_pos h1]
                  omega)⟩
      | some w =>
          obtain ⟨Ω', hwrite⟩ :=
            hread.write_exists
              (new := .deadShrBorrow none τ₀ τ (some w))
          have hnewValid :
              (Value.deadShrBorrow none τ₀ τ (some w)).AllValidLifetimes (Γ.extend Ω.hidden []) :=
            ⟨(Or.inl rfl), hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2⟩
          have hnewHard :
              (Value.deadShrBorrow none τ₀ τ (some w)).NoHardPendingIn Ξ := hnoHard
          exact ⟨Ω', .deadShrBorrow hread hα hwrite,
            hwrite.allValid hall hread (by simp only [Value.hidden]) hnewValid,
            hwrite.allNoHard hhard hread hnewHard,
            Env.pendingCount_write_lt
              (Γ := Ξ) hread hwrite (by
              cases α with
              | none => simp [BC.LftValid] at hα
              | some α =>
                  have h0 : ¬¬ BC.LftValid Ξ (none : Option Lifetime) :=
                    not_not_intro (Or.inl rfl)
                  have h1 : ¬ BC.LftValid Ξ (some α : Option Lifetime) := hα
                  simp only [Value.pendingCount]
                  rw [if_neg h0, if_pos h1]
                  omega)⟩

theorem Env.simpleEndRun
    {Γ Ξ : BC.LftCtx}
    {Ω : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hhard : Ω.AllNoHard Ξ)
    (hfuture : Ω.PendingFuturesValid Ξ) :
    ∃ Ω',
      SimpleReorgEnd Ξ Ω Ω' ∧
      Env.AllValidLifetimes Γ Ω' ∧
      Ω'.AllNoHard Ξ ∧
      Ω'.pendingCount Ξ = 0 := by
  induction hmeasure : Ω.pendingCount Ξ using
      Nat.strong_induction_on generalizing Ω with
  | h n ih =>
    by_cases hz : Ω.pendingCount Ξ = 0
    · exact ⟨Ω, Relation.ReflTransGen.refl, hall, hhard, hz⟩
    · have hpos : 0 < Ω.pendingCount Ξ :=
        Nat.pos_of_ne_zero hz
      obtain ⟨Ω₁, hstep, hall₁, hhard₁, hlt⟩ :=
        Env.simpleEndStep hall hhard hfuture hpos
      obtain ⟨Ω', hsteps, hall', hhard', hnone⟩ :=
        ih (Ω₁.pendingCount Ξ) (by omega)
          hall₁ hhard₁ (hstep.pendingFuturesValid hfuture) rfl
      exact ⟨Ω',
        Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single hstep) hsteps,
        hall', hhard', hnone⟩

end BorrowCheck.LLBCA

end
