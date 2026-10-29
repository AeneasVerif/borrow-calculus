module

public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed
public import BorrowCheck.BC.Proofs.ExtLoanLower
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AlphaAtWalk
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformVirtualToFake
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Restore
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.LocalCleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CyclicPair
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvMove

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

private theorem BC.Value.EndLifetimes.shrBorrow_none_left
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ target : BC.Value}
    (hdead : BC.LftDead Ξ α)
    (h : BC.Value.EndLifetimes D Ξ
      (.shrBorrow α τ) target) :
    BC.Value.EndLifetimes D Ξ
      (.shrBorrow none τ) target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | var hsource htarget => cases hsource
  | shrBorrowDead hsource htarget hdead' hinner =>
      injection hsource with hα hτ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτ htarget
      exact .shrBorrowDead (α := none) rfl rfl .empty hinner
  | shrBorrowLive hsource htarget hnot hinner =>
      injection hsource with hα
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα
      exact (hnot.not_dead hdead).elim
  | lit hsource htarget => cases hsource
  | fnPtr hsource => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

private theorem BC.Value.EndLifetimes.mutLoan_none_left
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ target : BC.Value}
    (hdead : BC.LftDead Ξ α)
    (h : BC.Value.EndLifetimes D Ξ
      (.mutLoan α τ) target) :
    BC.Value.EndLifetimes D Ξ
      (.mutLoan none τ) target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | var hsource htarget => cases hsource
  | mutLoanDead hsource htarget hdead' hinner =>
      injection hsource with hα hτ
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτ htarget
      exact .mutLoanDead (α := none) rfl rfl .empty hinner
  | mutLoanLive hsource htarget hnot hinner =>
      injection hsource with hα
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα
      exact (hnot.not_dead hdead).elim
  | lit hsource htarget => cases hsource
  | fnPtr hsource => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | mutBorrowDead hsource htarget hmem' hp hc => cases hsource
  | mutBorrowLive hsource htarget hnot hp hc => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

theorem BC.Value.EndLifetimes.mutBorrow_none_left
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ_p τ_c target : BC.Value}
    (hdead : BC.LftDead Ξ α)
    (h : BC.Value.EndLifetimes D Ξ
      (.mutBorrow α τ_p τ_c) target) :
    BC.Value.EndLifetimes D Ξ
      (.mutBorrow none τ_p τ_c) target := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | var hsource htarget => cases hsource
  | mutBorrowDead hsource htarget hdead' hp hc =>
      injection hsource with hα hτp hτc
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα hτp hτc htarget
      exact .mutBorrowDead (α := none) rfl rfl .empty hp hc
  | mutBorrowLive hsource htarget hnot hp hc =>
      injection hsource with hα
      rw [BC.LftVar.monadLift_inj] at hα
      subst hα
      exact (hnot.not_dead hdead).elim
  | lit hsource htarget => cases hsource
  | fnPtr hsource => cases hsource
  | tuple hsource htarget hlen hcomponents => cases hsource
  | shrBorrowDead hsource htarget hmem' hinner => cases hsource
  | shrBorrowLive hsource htarget hnot hinner => cases hsource
  | mutLoanDead hsource htarget hmem' hinner => cases hsource
  | mutLoanLive hsource htarget hnot hinner => cases hsource
  | shrLoanDead hsource htarget hmem' hinner => cases hsource
  | shrLoanLive hsource htarget hnot hinner => cases hsource
  | box hsource htarget hinner => cases hsource
  | bot hsource htarget => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *

/-- A pinned shared-core view extended by a plain subtyping step of its target. -/
private theorem pinned_trans_plain {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx}
    {X : Finset Lifetime} {a b c : BC.Value}
    (h : BC.ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ ∅ .sharedStrict a b)
    (h' : BC.Subtype D Δ Γ₀ ∅ b c) :
    BC.ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ ∅ .sharedStrict a c := by
  -- TODO(exadt-w3): right composition of an extended shared view in the binding context
  -- `⟨Γ₀, X, ∅⟩` with a plain subtyping step `b ≤ c` (no lifetime bound): ExtSubtype-Trans
  -- seals both premises, so the binding of `X` in the first one must be kept by an
  -- induction on `h` (the plain step only compares the components already pinned).
  sorry

/-! ### Local inversion of `Forgettable` at the loan shapes -/

private theorem Forgettable.mutLoan_inv {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    chainForget D Δ Γ μ Α U inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα
      subst hτf
      subst hτs
      exact hbc
  | var hv | lit hv | deadMutBorrow hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
  | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv
  | mutBorrow hv | adt hv | ifThenElse hv | ghost hv => cases hv

/-! ### The leaf of the cyclic-loan creation `ML → CML` (positional write-back) -/

/-- The cyclic-loan creation `ML(vis, ℓ, α₀, α_l, τ_f, τs) → CML(vis, ℓ, ∅, α'_l, τ_f, τs)`, with
    `α'_l ∈ {α_l, ∅}`, steps the image down by ExtSubtype-MutableLoan with a reflexive content
    (equal images when the loan is hidden), in every context binding nothing. -/
private theorem cmlCreate_step {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hα' : α'_l = some α_l ∨ α'_l = none) {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    (hnf : Γ.NoForbidden (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC) :
    BC.ExtSubtype D Δ.toBC Γ Α .regular (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC ∧
    Γ.NoForbidden (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC := by
  cases vis with
  | false =>
    simp only [Value.toBC] at hnf ⊢
    exact ⟨.refl rfl rfl hnf, hnf⟩
  | true =>
    simp only [Value.toBC] at hnf ⊢
    have hαl : Γ.NotForbidden (some α_l) := fun a ha =>
      BC.ExtLftCtx.noForbidden_iff.mp hnf a (by
        cases ha
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    have hα'n : Γ.NotForbidden α'_l := by
      rcases hα' with rfl | rfl
      · exact hαl
      · exact fun a ha => by cases ha
    have hL : Γ.NoForbidden (latestFuture τ_f τs) :=
      BC.ExtLftCtx.noForbidden_iff.mpr fun γ hγ => BC.ExtLftCtx.noForbidden_iff.mp hnf γ (by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hγ)
    have hle : BC.LftLe Γ.ctx α'_l (some α_l) := by
      rcases hα' with rfl | rfl
      · exact BC.LftLe.refl rfl
      · exact BC.LftLe.deadLe .empty
    refine ⟨.mutLoan rfl rfl hle ⟨hα'n, hαl⟩ (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hL)),
      ?_⟩
    rw [BC.ExtLftCtx.noForbidden_iff] at hL ⊢
    intro γ hγ
    simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
    rcases hγ with hγ | hγ
    · exact hα'n.not_mem hγ
    · exact hL γ hγ

/-- **Lowering loan lifetimes along a chain** (`BC.ExtSubtype.loanLower_both` at every step):
    the steps of a chain from a well-formed closed type give steps, with the same bound sets,
    from any lowering of it, ending in a lowering of the last type. -/
private theorem chain_loanLower {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime),
      (∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
        (τs i.castSucc) (τs i.succ)) →
      (τs 0).WellFormedL D Δ.toBC → (τs 0).Closed →
      ∀ a, BC.Value.LoanLower a (τs 0) →
      ∃ τs' : Fin (n + 1) → BC.Value, τs' 0 = a ∧
        BC.Value.LoanLower (τs' (Fin.last n)) (τs (Fin.last n)) ∧
        ∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
          (τs' i.castSucc) (τs' i.succ)
  | 0, τs, _, _, _, _, a, hlow => ⟨fun _ => a, rfl, hlow, fun i => i.elim0⟩
  | n + 1, τs, Xs, hsteps, hw, hc, a, hlow => by
    have hs0 : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs 0)) Α m
        (τs 0) (τs (Fin.succ 0)) := hsteps 0
    obtain ⟨b, hb, hsb⟩ := (BC.ExtSubtype.loanLower_both hD).1 hs0 a hlow hw hc
    obtain ⟨τt, ht0, htl, htsteps⟩ := chain_loanLower hD n (fun i => τs i.succ)
      (fun i => Xs i.succ) (fun i => hsteps i.succ) ((hs0.wellFormedL_iff hD hc).mp hw)
      ((hs0.closed_iff hD).mp hc) b hb
    refine ⟨Fin.cons a τt, rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact htl
    · intro i
      induction i using Fin.cases with
      | zero =>
        have e : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [e, Fin.cons_zero, Fin.cons_succ, ht0]
        exact hsb
      | succ i =>
        have e : i.succ.castSucc = i.castSucc.succ := rfl
        rw [e, Fin.cons_succ, Fin.cons_succ]
        exact htsteps i

/-- A `chain_forget` of `mutl(α, τ)` gives one of `mutl(∅, τ)` (the dead loan lifetime of the
    cyclic-loan creation replaced by `∅`): the loan lifetime is lowered along the whole chain
    (`chain_loanLower`), and the forgettability of the last type goes down with it. -/
private theorem chainForget.mutLoan_none {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime} {inside : Bool} {α : Lifetime}
    {τ : BC.Value} (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (h : chainForget D Δ Γ μ Α U inside (.mutLoan (some α) τ)) :
    chainForget D Δ Γ μ Α U inside (.mutLoan none τ) := by
  obtain ⟨Y₁, X, τ', hY, hcons, ⟨n, τs, Xs, h0, hlast, hcount, hsteps⟩, hf⟩ := h
  have hw0 : (τs 0).WellFormedL D Δ.toBC := by
    rw [h0, BC.Value.WellFormedL]
    exact hw
  have hc0 : (τs 0).Closed := by
    rw [h0]
    exact ⟨by simp [BC.LftVar.ClosedIn], hc⟩
  have hlow : BC.Value.LoanLower (.mutLoan none τ) (τs 0) :=
    .mutLoan (β' := none) (β := some α) rfl h0 (Or.inl rfl) (.refl rfl)
  obtain ⟨τs', h0', hlast', hsteps'⟩ := chain_loanLower hD n τs Xs hsteps hw0 hc0 _ hlow
  rw [hlast] at hlast'
  exact ⟨Y₁, X, τs' (Fin.last n), hY, hcons, ⟨n, τs', Xs, h0', rfl, hcount, hsteps'⟩,
    (BC.ExtSubtype.loanLower_both hD).2 hf _ hlast'⟩

/-- The latest future view of a weakly well-formed mutable loan is well formed. -/
private theorem mutLoan_latest_wf {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WeakWellFormed D Δ) :
    BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]
    exact h.1
  · exact (h.2 _ hm).1

/-- `cmlCreate_forget` without an avoidance hypothesis (the leaf transport of
    `HasType.write_back_of_step_nf`). -/
private theorem cmlCreate_forget_nf {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hlw : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs))
    (hα' : α'_l = some α_l ∨ α'_l = none) {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    (h : ForgettableU D Δ Γ μ Α Y U inside (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    ForgettableU D Δ Γ μ Α Y U inside (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) := by
  have hcf := Forgettable.mutLoan_inv h
  rcases hα' with rfl | rfl
  · exact .cyclicMutLoan rfl hcf
  · exact .cyclicMutLoan rfl (hcf.mutLoan_none hD hlw.toL (hlw.closed _))

/-- LLBCα forgettability of the created cyclic loan from that of the loan, in a context binding
    nothing in which the loan's image avoids the forbidden lifetimes: the leaf `chain_forget` of
    Forgettable-MutableLoan gets the step `mutl(α'_l, τ) ≤ mutl(α_l, τ)` prepended. -/
private theorem cmlCreate_forget {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hlw : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs))
    (hα' : α'_l = some α_l ∨ α'_l = none) {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    (hnf : Γ.NoForbidden (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC)
    (h : ForgettableU D Δ Γ μ Α Y U inside (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    ForgettableU D Δ Γ μ Α Y U inside (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) := by
  have hcf := Forgettable.mutLoan_inv h
  rcases hα' with rfl | rfl
  · exact .cyclicMutLoan rfl hcf
  · cases vis with
    | true =>
      have hs := (cmlCreate_step (D := D) (Δ := Δ) (vis := true) (ℓ := ℓ) (α₀ := α₀)
        (α_l := α_l) (α'_l := none) (τ_f := τ_f) (τs := τs) (Or.inr rfl) (Α := Α) hnf).1
      simp only [Value.toBC] at hs
      exact .cyclicMutLoan rfl (hcf.cons hs)
    | false => exact .cyclicMutLoan rfl (hcf.mutLoan_none hD hlw.toL (hlw.closed _))

private theorem Forgettable.virtualMutLoan_inv {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {β₀ β : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.virtualMutLoan β₀ β v τ_f τs)) :
    chainForget D Δ Γ μ Α Y inside
        (.mutLoan (some β) (latestFuture τ_f τs)) ∧
      Forgettable D Δ Γ μ Α Y inside v := by
  cases h with
  | virtualMutLoan htarget hbc hinner =>
      injection htarget with _ hβ hv hf hs
      subst hβ
      subst hv
      subst hf
      subst hs
      exact ⟨hbc, hinner⟩
  | var hv | lit hv | deadMutBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
  | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv
  | mutBorrow hv | adt hv | ifThenElse hv | ghost hv => cases hv

private theorem BC.ExtForgettable.mutLoan_inv {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {β : Option Lifetime} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside (.mutLoan β τ)) :
    BC.ExtForgettable D Δ Γ.seal μ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ.ctx β) := by
  cases h with
  | mutLoan htarget _ hinner hallow =>
      injection htarget with hβ hτ
      rw [BC.LftVar.monadLift_inj] at hβ
      subst hβ hτ
      exact ⟨hinner, hallow⟩
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

def ShrBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : Path) : Prop :=
  ∃ env τ₀ τ,
    ReorgEnd D Δ (Γ.killSet Alpha) Ω env ∧
    EnvRead env π (.deadShrBorrow none τ₀ τ) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
    BC.Env.EndLifetimes D (Γ.killSet Alpha) env.toBC Ω'_r

private theorem Env.ReorgInvariant.end_shrBorrow_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω π
      (.shrBorrow ℓ α₀ τ₀ α τ))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀)) :
    ShrBorrowEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨Ω', hwrite⟩ :=
    hread.write_exists (new := .deadShrBorrow none τ₀ τ)
  have hvalid := hinv.allValid.read hread
  have hnewValid :
      (Value.deadShrBorrow none τ₀ τ).AllValidLifetimes Γ :=
    ⟨trivial, hvalid.2.1, hvalid.2.2.2⟩
  have hbalance :=
    Env.hardCount_write_balance
      (Γ := Γ.killSet Alpha) hread hwrite
  have holdPos :
      0 < (Value.shrBorrow ℓ α₀ τ₀ α τ).hardCountIn (Γ.killSet Alpha) := by
    simp only [Value.hardCountIn_shrBorrow, hα₀.not_live, not_false_eq_true, ↓reduceIte]
    omega
  have hnewZero :
      (Value.deadShrBorrow none τ₀ τ).hardCountIn (Γ.killSet Alpha) = 0 := by
    rfl
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hαPending : BC.LftDead (Γ.killSet Alpha) α :=
    .leDead hα₀ (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf).2.1
  have htarget :
      BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r :=
    BC.Env.EndLifetimes.write_left_llbca
      hend hread hwrite (by
        intro target hold
        have hold' :
            BC.Value.EndLifetimes D (Γ.killSet Alpha)
              (.shrBorrow α τ) target := by
          simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.LftVar.ofOpt_none] using hold
        simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.LftVar.ofOpt_none] using
          BC.Value.EndLifetimes.shrBorrow_none_left hαPending hold')
  exact ⟨Ω', τ₀, τ, ReorgEnd.single
      (.shrBorrowKill hread hα₀ hwrite),
    hwrite.read_written,
    hwrite.allValid hinv.allValid hread hnewValid, by
      rw [hnewZero] at hbalance
      omega,
    htarget⟩

private theorem Env.ReorgInvariant.end_shrBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hα₀ : α₀ ∈ Alpha) :
    ShrBorrowEndResult D Δ Γ Alpha Ω Ω'_r π :=
  hinv.end_shrBorrow_dead hread (BC.LftCtx.dead_killSet hα₀)

def VmlEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : Path) : Prop :=
  ∃ env value lifetime,
    ReorgEnd D Δ (Γ.killSet Alpha) Ω env ∧
    EnvRead env π (Value.fakeMutLoan lifetime value) ∧
    Env.AllValidLifetimes Γ env ∧
    (Value.fakeMutLoan lifetime value).noLifetimeFor (Γ.killSet Alpha) ∧
    env.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
    BC.Env.EndLifetimes D (Γ.killSet Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Γ.killSet Alpha)

/-- The same constructed virtual-loan endpoint, retaining intermediate WF. -/
def CheckedVmlEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π : Path) : Prop :=
  ∃ env value lifetime,
    ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω env ∧
    EnvRead env π (Value.fakeMutLoan lifetime value) ∧
    Env.AllValidLifetimes Γ env ∧
    (Value.fakeMutLoan lifetime value).noLifetimeFor (Γ.killSet Alpha) ∧
    env.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
    BC.Env.EndLifetimes D (Γ.killSet Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Γ.killSet Alpha)

theorem Env.ReorgInvariant.end_virtualMutLoan_dead_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hhard : v.NoHardPendingIn (Γ.killSet Alpha))
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    CheckedVmlEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨v_r, hsequence, hto_r, hwf_r,
      hvalid_r, hclean_r, hlinks_r, hretEq_r⟩ :=
    hinv.restore_virtualMutLoan_at_dead_noHard hread hα₀ hhard
  /- `ReorgEnd-VirtualMutableLoan` asks for the enclosing visible shared loans
     of the loan's position as an `OuterSharedLoans` walk; `Env.alphaAt` — the
     index the restore lemma reports — is exactly what such a walk accumulates.
     A path crossing a type-variable wrapper would make the loan `Frozen`, which
     its target-dead initial lifetime forbids. -/
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Γ.killSet Alpha) Ω ∅ π_src v_src P_src (Ω.alphaAt (Γ.killSet Alpha) π) π := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hread hinv.wellFormed.declsWf with hwalk | hfroz
    · exact hwalk
    · simp only [Value.FrozenValue, Value.Frozen] at hfroz
      exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfroz.1)).elim
  have hD := hinv.wellFormed.declsWf
  /- Forgettability of the restored value at an index `Α'` unrelated to the
     write position's own index, which is exactly what `ForgetSide` reconciles:
     a retargeting into `Α'` feeds the transport, a `Frozen` source is impossible
     here because the initial anchor is target-dead, and the remaining disjunct
     keeps every lifetime of the enclosing set (up to dead ones) in `Α'`. -/
  have hvrDist : v_r.HiddenDistinct := by
    show v_r.hiddenAdtM.Nodup
    rw [hsequence.hiddenAdtM_eq]
    exact (hinv.hiddenInv.hiddenDistinct.read hread).read (.virtualMutLoan rfl rfl (.base rfl rfl))
  have hforget_r : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α'
        (Value.virtualMutLoan α₀ α v τ_f τs) →
      LftMultiset.ShiftLe Y Y' v.hiddenOf v_r.hiddenOf →
      v.hiddenOf ≤ Y →
      BC.ExtForgettable D Δ.toBC (.ext (Γ.killSet Alpha)) μ Α' inside
        (latestFuture τ_f τs) →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside v_r := by
    intro μ Α' Y Y' inside hside hsh hcov hbc
    have hY : v_r.hiddenOf ≤ Y' := hsh.cover hcov
    rcases hside with hins | hfrozen | hretarget
    · exact transportForgettableBackward_budget_w hD hwf_r hins hY hvrDist hto_r
        hbc
    · simp only [Value.FrozenValue, Value.Frozen] at hfrozen
      exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim
    · exact transportForgettableBackward_budget hD (hwf_r.change_alpha_core (.of_kept hretarget))
        hY hvrDist hto_r hbc
  have hfresh_r : ∀ x ∈ v_r.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ v.hiddenAdt := by
    intro x hx _
    rw [← Value.mem_hiddenAdtM, ← hsequence.hiddenAdtM_eq, Value.mem_hiddenAdtM]
    exact hx
  have hret_r : v_r.retained.toFinset ⊆ v.hiddenOf.toFinset := by
    rw [hretEq_r]
    exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le (Multiset.le_add_left _ _))
  have hrestoredBack : Value.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden
      (Ω.alphaAt (Γ.killSet Alpha) π) v_r (Ω.alphaAt (Γ.killSet Alpha) π) v := by
    -- TODO(exadt-w3): the BC side of the restoration, in `toBC(Γ)`: the restored value `v_r`
    -- (the backward transport of the BC sequence `toBC(v) ≤ τ_f ≤ τ⃗`) reads back to `v` with
    -- the stored views of its pairs extended only by views free of `Γ.hidden`, the images of
    -- their contents gaining only non-hidden lifetimes, and covered anchor indices
    -- (`Value.HeadReadsBackFree`). Needs (1) `transportSubtypeBackwardCoreH` (through
    -- `RestoredSequenceAt`) to conclude it when its target types are valid in `toBC(Γ)` (the
    -- views it appends and the lifetimes it shortens to come from the targets); (2) the
    -- stored views `τ_f :: τ⃗` valid in `toBC(Γ)` (BC types, but no invariant records it:
    -- clause 2 of `Env.TransportHiddenFree` only makes them disjoint from `hidden(v)`);
    -- (3) at a Subtype-SharedLoan visible → hidden flip (the anchor loses `α`), a cover of `α`
    -- live in `toBC(Γ)`: the result's WF (hidden shared-loan clause) gives `γ ∈ Α` with
    -- `β ≤ γ` and `γ` live, but not `γ ∉ Γ.hidden` (anchor members are lifetimes of enclosing
    -- visible shared loans; only `hidden_wf`'s named-binding clause, not in
    -- `Env.ReorgHiddenInv`, keeps them visible).
    exact sorry
  have hwrapBack : ∀ α' : Option Lifetime, Value.HeadReadsBackFree (Γ.killSet Alpha) Γ.hidden
      (Ω.alphaAt (Γ.killSet Alpha) π) (.fakeMutLoan α' v_r) (Ω.alphaAt (Γ.killSet Alpha) π)
      (.virtualMutLoan α₀ α v τ_f τs) := by
    intro α'
    refine Value.HeadReadsBackFree.wrapNew (e := .loan) rfl rfl ?_
      (Value.HeadReadsBackFree.wrapOld (e := .loan) rfl hrestoredBack)
    intro e₁ c₁ h
    cases e₁ with
    | loan => rfl
    | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at h
  have hwrapBC : ∀ α' : Option Lifetime, (α' = none ∨ α' = some α) →
      ∀ x ∈ (Value.fakeMutLoan α' v_r).toBC.lifetimes,
        x ∈ (Value.virtualMutLoan α₀ α v τ_f τs).toBC.lifetimes ∨ x ∉ Γ.hidden := by
    intro α' hα' x hx
    left
    rcases hα' with rfl | rfl
    case inl =>
      simp only [Value.toBC, hto_r, BC.Value.lifetimes] at hx ⊢
      simp_all
    case inr => simpa [Value.toBC, hto_r, BC.Value.lifetimes] using hx
  /- The transport reports the hard-obligation *bound*; the virtual mutable
     loan's own retained value is hard-free by `hhard`, so the transported value
     is too. -/
  have hhard_r : v_r.NoHardPendingIn (Γ.killSet Alpha) := by
    have hle := Value.hardCountIn_le_of_forall hclean_r
    have hzero : v.hardCountIn (Γ.killSet Alpha) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hhard
    exact Value.hardCountIn_eq_zero_iff_noHard.mp (by omega)
  have hendable_r :
      (Value.virtualMutLoan α₀ α v τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      (Value.fakeMutLoan none v_r).Endable
        D Δ (Γ.killSet Alpha) := by
    intro hold
    have hv : v_r.Endable D Δ (Γ.killSet Alpha) :=
      Value.Endable.of_toBC hto_r
        (fun γ hmem => by
          change γ ∈ (Γ.killSet Alpha).frozen at hmem
          exact (Finset.mem_filter.mp hmem).1) (fun hγ => (Γ.killSet Alpha).hiddenLive hγ) hwf_r hinv.group (by
        simpa only [Value.Endable] using hold)
    simpa only [Value.Endable] using hv
  obtain ⟨v_c, hclean, hvalid_c, hhard_c, hnone_c⟩ :=
    Value.simpleEndRun hvalid_r hhard_r (hhard_r.pendingFuturesValid hwf_r)
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  by_cases hα : BC.LftDead (Γ.killSet Alpha) (some α)
  · let α' : Option Lifetime := none
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Ω Ω₁ :=
      .virtualMutLoan hread hα₀
        (Or.inr ⟨hα, rfl⟩)
        hsrc houter hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Γ.killSet Alpha)
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes Γ :=
        ⟨trivial, hvalid_r⟩
      exact hwrite.allValid hinv.allValid hread hnew
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.hardCount_write_balance
        (Γ := Γ.killSet Alpha) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).hardCountIn (Γ.killSet Alpha) := by
      simp only [Value.hardCountIn_virtualMutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hnewZero :
        (Value.fakeMutLoan α' v_r).hardCountIn (Γ.killSet Alpha) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hhard_r
    have hcleanLe :=
      hcleanEnv.hardCount_le (Γ' := Γ.killSet Alpha)
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r]
          have hold' :
              BC.Value.EndLifetimes D (Γ.killSet Alpha)
                (.mutLoan (some α) (latestFuture τ_f τs))
                target := by
            simpa only [Value.toBC] using hold
          simpa [α', hα, Value.toBC] using
            BC.Value.EndLifetimes.mutLoan_none_left hα hold')
    have htarget₂ :=
      hcleanEnv.endTarget htarget₁
    have hsourceWf :=
      Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general (β := none)
        hinv.wellFormed.declsWf
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.deadLe .empty)
    have hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
        ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α'
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        LftMultiset.ShiftLe Y Y' (Value.virtualMutLoan α₀ α v τ_f τs).hiddenOf
          (Value.fakeMutLoan α' v_r).hiddenOf →
        (Value.virtualMutLoan α₀ α v τ_f τs).hiddenOf ≤ Y →
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside
          (Value.fakeMutLoan α' v_r) := by
      intro μ Α' Y Y' inside hside hsh hcov hf
      obtain ⟨_hbc, -⟩ := Forgettable.virtualMutLoan_inv hf
      /- TODO(exadt-w3): invert `chain_forget` of the loan image `mutLoan α latest(τ_f, τ⃗)`
         (`_hbc`) at a mutable-loan head: the BC forgettability of the future type
         `latest(τ_f, τ⃗)` itself (not of the chain's target, whose bound lifetimes may be
         needed) and the guard of ExtForgettable-MutableLoan. -/
      obtain ⟨hbcInner, _⟩ :
          BC.ExtForgettable D Δ.toBC (BC.ExtLftCtx.ext (Γ.killSet Alpha)).seal μ Α' inside
              (latestFuture τ_f τs) ∧
            (inside = true ∨ BC.LftDead (BC.ExtLftCtx.ext (Γ.killSet Alpha)).ctx (some α)) :=
        sorry
      rw [BC.ExtLftCtx.seal_ext] at hbcInner
      exact .fakeMutLoan rfl (Or.inr .empty) (hforget_r hside (hsh.unwrap (by simp only [Value.hiddenAdt])
        (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.retained]))
        (LftMultiset.cover_of_le
          (le_of_eq (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained])) hcov)
        hbcInner)
    /- The BC step back is read off the two `toBC` images directly: both are
       mutable loans of the same future type, and the new one's lifetime is
       below the old one's. -/
    have hback :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r]
      exact .mutLoan (β := some α) rfl rfl (BC.LftLe.deadLe .empty) (.refl rfl)
    have horigin :
        BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r]
      exact BCOriginStep.mutLoan_le (β := some α) (BC.LftLe.deadLe .empty)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hhid hnosb hread hwrite hstep
        (fun _ => hlocalTransform) hnewForget hback horigin hendable_r
        (fun h => absurd h.1 hα₀.not_live)
        (fun h _ => absurd h.1 hα₀.not_live) (by
          intro hfrozen
          simp only [Value.FrozenValue, Value.Frozen] at hfrozen
          exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim) hvalid₁
        (hinv.outerFrozen.envWrite hread hwrite
          (fun hold => (hinv.frozenOrHidden_not_dead hhid hα₀ hold.1).elim))
        htarget₁
        (hinv.wellFormed.envRead_no_var_of_not_frozen hread
          (fun hf => hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
        (by simpa only [Call.varPayloads] using Call.sequence_varPayloads hsequence)
        (Value.HiddenGrows.wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
          (by simp only [Value.retained]) (by simp only [Value.retained])
          (subtypedValSequence.hiddenGrows hsequence))
        (fun x hx hΩ => by
          simpa only [Value.hiddenAdt] using
            hfresh_r x (by simpa only [Value.hiddenAdt] using hx) hΩ)
        (by simpa only [Value.hiddenAdtM] using hsequence.hiddenAdtM_eq.le)
        (by simpa only [Value.retained, Value.hiddenOf, Value.hiddenAdt] using hret_r)
        (hwrapBack α') (hwrapBC α' (Or.inl rfl))
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv.preserve hinv₁ hhid hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep).trans
        (hcleanEnv.checked hinv₁ hhid hnosb₁),
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨trivial, hnone_c⟩, by
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩
  · let α' : Option Lifetime := some α
    have hαlive : BC.LftLive (Γ.killSet Alpha) α :=
      BC.LftLiveNonempty.of_not_dead (α := some α) hα
    obtain ⟨Ω₁, hwrite⟩ :=
      hread.write_exists (new := .fakeMutLoan α' v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Ω Ω₁ :=
      .virtualMutLoan hread hα₀
        (Or.inl ⟨hαlive, rfl⟩)
        hsrc houter hsequence hwrite
    have hroot₁ : EnvRead Ω₁ π (.fakeMutLoan α' v_r) :=
      hwrite.read_written
    have hwrapped :
        SimpleValueEnd (Γ.killSet Alpha)
          (.fakeMutLoan α' v_r) (.fakeMutLoan α' v_c) :=
      hclean.fakeMutLoan
    obtain ⟨Ω₂, hcleanEnv, hroot₂, hbalanceClean⟩ :=
      hwrapped.lift hroot₁
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hnew :
          (Value.fakeMutLoan α' v_r).AllValidLifetimes Γ :=
        ⟨(hinv.allValid.read hread).2.1, hvalid_r⟩
      exact hwrite.allValid hinv.allValid hread hnew
    have hvalid₂ := hcleanEnv.allValid hvalid₁
    have hbalanceFirst :=
      Env.hardCount_write_balance
        (Γ := Γ.killSet Alpha) hread hwrite
    have holdPos :
        0 < (Value.virtualMutLoan α₀ α v τ_f τs).hardCountIn (Γ.killSet Alpha) := by
      simp only [Value.hardCountIn_virtualMutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hα'valid : BC.LftLiveOpt (Γ.killSet Alpha) α' := hαlive
    have hnewZero :
        (Value.fakeMutLoan α' v_r).hardCountIn (Γ.killSet Alpha) = 0 :=
      Value.hardCountIn_eq_zero_iff_noHard.mpr hhard_r
    have hcleanLe :=
      hcleanEnv.hardCount_le (Γ' := Γ.killSet Alpha)
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r]
          simpa [α', hα, Value.toBC] using hold)
    have htarget₂ :=
      hcleanEnv.endTarget htarget₁
    have hsourceWf :=
      Env.wellFormed_read_at hinv.wellFormed.bindingsWf hread hinv.wellFormed.declsWf
    have hlocalTransform :=
      Value.EndTransform.virtualMutLoan_fakeMutLoan_general (β := some α)
        hinv.wellFormed.declsWf
        hsourceWf hwf_r hsequence hto_r hlinks_r
        (BC.LftLe.refl rfl)
    have hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
        ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α'
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        LftMultiset.ShiftLe Y Y' (Value.virtualMutLoan α₀ α v τ_f τs).hiddenOf
          (Value.fakeMutLoan α' v_r).hiddenOf →
        (Value.virtualMutLoan α₀ α v τ_f τs).hiddenOf ≤ Y →
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
          (Value.virtualMutLoan α₀ α v τ_f τs) →
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside
          (Value.fakeMutLoan α' v_r) := by
      intro μ Α' Y Y' inside hside hsh hcov hf
      obtain ⟨_hbc, -⟩ := Forgettable.virtualMutLoan_inv hf
      /- TODO(exadt-w3): invert `chain_forget` of the loan image `mutLoan α latest(τ_f, τ⃗)`
         (`_hbc`) at a mutable-loan head: the BC forgettability of the future type
         `latest(τ_f, τ⃗)` itself (not of the chain's target, whose bound lifetimes may be
         needed) and the guard of ExtForgettable-MutableLoan. -/
      obtain ⟨hbcInner, hallow⟩ :
          BC.ExtForgettable D Δ.toBC (BC.ExtLftCtx.ext (Γ.killSet Alpha)).seal μ Α' inside
              (latestFuture τ_f τs) ∧
            (inside = true ∨ BC.LftDead (BC.ExtLftCtx.ext (Γ.killSet Alpha)).ctx (some α)) :=
        sorry
      exact .fakeMutLoan rfl hallow (hforget_r hside (hsh.unwrap (by simp only [Value.hiddenAdt])
        (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.retained]))
        (LftMultiset.cover_of_le
          (le_of_eq (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained])) hcov)
        hbcInner)
    have hback :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r]
      exact .mutLoan rfl rfl (BC.LftLe.refl rfl) (.refl rfl)
    have horigin :
        BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.fakeMutLoan α' v_r).toBC
          (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
      simp only [Value.toBC]
      rw [hto_r]
      exact BCOriginStep.mutLoan_le (BC.LftLe.refl rfl)
    obtain ⟨hinv₁, hnosb₁⟩ :=
      hinv.preserve_end_write hhid hnosb hread hwrite hstep
        (fun _ => hlocalTransform) hnewForget hback horigin (fun hold => by
          simpa only [Value.Endable] using
            hendable_r hold) (fun h => absurd h.1 hα₀.not_live)
        (fun h _ => absurd h.1 hα₀.not_live) (by
          intro hfrozen
          simp only [Value.FrozenValue, Value.Frozen] at hfrozen
          exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim) hvalid₁
        (hinv.outerFrozen.envWrite hread hwrite
          (fun hold => (hinv.frozenOrHidden_not_dead hhid hα₀ hold.1).elim))
        htarget₁
        (hinv.wellFormed.envRead_no_var_of_not_frozen hread
          (fun hf => hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
        (by simpa only [Call.varPayloads] using Call.sequence_varPayloads hsequence)
        (Value.HiddenGrows.wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
          (by simp only [Value.retained]) (by simp only [Value.retained])
          (subtypedValSequence.hiddenGrows hsequence))
        (fun x hx hΩ => by
          simpa only [Value.hiddenAdt] using
            hfresh_r x (by simpa only [Value.hiddenAdt] using hx) hΩ)
        (by simpa only [Value.hiddenAdtM] using hsequence.hiddenAdtM_eq.le)
        (by simpa only [Value.retained, Value.hiddenOf, Value.hiddenAdt] using hret_r)
        (hwrapBack α') (hwrapBC α' (Or.inr rfl))
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hcleanEnv.preserve hinv₁ hhid hnosb₁
    exact ⟨Ω₂, v_c, α',
      (ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep).trans
        (hcleanEnv.checked hinv₁ hhid hnosb₁),
      hroot₂, hvalid₂, by
        simp only [Value.noLifetimeFor]
        exact ⟨hα'valid, hnone_c⟩, by
        omega,
      htarget₂, hinv₂, hnosb₂
    ⟩

theorem Env.ReorgInvariant.end_virtualMutLoan_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π
      (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hhard : v.NoHardPendingIn (Γ.killSet Alpha))
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    VmlEndResult D Δ Γ Alpha Ω Ω'_r π := by
  obtain ⟨Ω', v', α', hs, hr, hv, hn, hm, ht, hi, hno⟩ :=
    hinv.end_virtualMutLoan_dead_checked hhid hread hα₀ hhard hnosb
  exact ⟨Ω', v', α', hs.toReorgEnd, hr, hv, hn, hm, ht, hi, hno⟩

/-- Seed-specialized entry point; scheduling can use the target-death form
    for an initial anchor killed transitively rather than named in Alpha. -/
theorem Env.ReorgInvariant.end_virtualMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π : Path} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs))
    (hα₀ : α₀ ∈ Alpha)
    (hhard : v.NoHardPendingIn (Γ.killSet Alpha))
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    VmlEndResult D Δ Γ Alpha Ω Ω'_r π :=
  hinv.end_virtualMutLoan_dead hhid hread (BC.LftCtx.dead_killSet hα₀) hhard hnosb

def MutBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env)
    (π_b π_l : Path) : Prop :=
  ∃ env value lifetime τ_p_0 τ_p τ_c_0 τ_c ηs,
    ReorgEnd D Δ (Γ.killSet Alpha) Ω env ∧
    EnvRead env π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) ∧
    /- `ReorgEnd-MutableBorrow-Kill` gives the restored value back wrapped in a
       fake mutable loan only when the ended loan was visible; a hidden loan is
       absent from the BC view, so the bare value is written instead. -/
    (EnvRead env π_l (.fakeMutLoan lifetime value) ∨
      (lifetime = none ∧ EnvRead env π_l value)) ∧
    Env.AllValidLifetimes Γ env ∧
    /- The value written back is **not** claimed to be free of pending
       lifetimes: `Env.ReorgInvariant.end_mutBorrow` carries no `NoHardPending`
       premise, so `Value.simpleEndRun` does not apply to it.
       The global simple-end run of `reorganization_endLifetimes_sim` clears
       whatever is left. -/
    env.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
    BC.Env.EndLifetimes D (Γ.killSet Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Γ.killSet Alpha)


/-- The result of `ReorgEnd-MutableBorrow-Cyclic`: no value is given back, so
    there is no `π_l` to speak of and no restored value. What the schedule
    needs is exactly the common core — a `ReorgEnd` sequence, a strictly smaller
    hard-obligation count, the BC end point, and the invariant. -/
def MutBorrowCyclicResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env)
    (π_b : Path) : Prop :=
  ∃ env ℓ τ_p_0 τ_p τ_c_0 τ_c v_c,
    ReorgEnd D Δ (Γ.killSet Alpha) Ω env ∧
    EnvRead env π_b (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
    BC.Env.EndLifetimes D (Γ.killSet Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Γ.killSet Alpha)

/-- The constructed give-back endpoint with its actual checked trace. -/
def CheckedMutBorrowEndResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π_b π_l : Path) : Prop :=
  ∃ env value lifetime τ_p_0 τ_p τ_c_0 τ_c ηs,
    ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω env ∧
    EnvRead env π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) ∧
    (EnvRead env π_l (.fakeMutLoan lifetime value) ∨
      (lifetime = none ∧ EnvRead env π_l value)) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
    BC.Env.EndLifetimes D (Γ.killSet Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Γ.killSet Alpha)

/-- The constructed cyclic endpoint with its actual checked trace. -/
def CheckedMutBorrowCyclicResult
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (Ω'_r : BC.Env) (π_b : Path) : Prop :=
  ∃ env ℓ τ_p_0 τ_p τ_c_0 τ_c v_c,
    ReorgEnd.Checked D Δ (Γ.killSet Alpha) Ω env ∧
    EnvRead env π_b (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
    Env.AllValidLifetimes Γ env ∧
    env.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) ∧
    BC.Env.EndLifetimes D (Γ.killSet Alpha) env.toBC Ω'_r ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r env ∧
    env.NoHardShrBorrow (Γ.killSet Alpha)

/-- The cross-value obligations of `Env.WellFormed`, plus `NoHardShrBorrow`, for
    the one environment write that *creates* a cyclic pair
    (`ReorgEnd-MutableBorrow-Cyclic`).

    The whole transport family that discharges them — the path relation
    `Env.CycledPath` and its origin/target transports — lives in
    `Sim/Reorg/EndLifetimes/Cyclic/CyclicPair.lean`; this is the packaging
    `Env.ReorgInvariant.end_mutBorrow` consumes. -/
private theorem Env.cyclicPairCreated_wellFormed {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ : Env} {π_b : Path} {P_l : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v v'_c : Value}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω true)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hbindings : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hloan : EnvRead Ω (π_b ++ (PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hfixed : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hcore : (v.sharedCore D) = τ_c_0)
    (hfuture : HasType D Δ (Γ.killSet Alpha) ∅ v'_c τ_f)
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hdataInner : EndWriteData D Δ Γ Alpha
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) true)
    (hdataOuter : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p τ_c_0 τ_c v'_c) true) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω₁ true ∧
      Ω₁.NoHardShrBorrow (Γ.killSet Alpha) :=
  Env.cyclicPairCreated hwf hnosb hbindings hborrow hloan
    hfixed hcore hfuture hwriteInner hwrite hdataInner hdataOuter rfl

private theorem Env.ReorgInvariant.end_mutBorrow_dead_checked_from_restored {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b π_l : Path} {ℓ : LoanId} {α₀ α_l : Lifetime} {vis : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hdichotomy : Path.Disjoint π_l π_b ∨ Path.IsPrefix (π_b ++ [PathElem.deref]) π_l)
    (hcyclicFuture : ¬ Path.Disjoint π_l π_b → HasType D Δ (Γ.killSet Alpha) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hrestored : RestoredSequenceAt D Δ (Γ.killSet Alpha) Γ Ω (Ω.alphaAt (Γ.killSet Alpha) π_l) v τ_f τs) :
    (Path.Disjoint π_l π_b → CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∧
    (¬ Path.Disjoint π_l π_b → CheckedMutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b) := by
  obtain ⟨v_r, hsequence, hto_r, hwf_r,
      hvalid_r, hclean_r, hlinks_r, hretEq_r⟩ :=
    hrestored
  have hret_r : v_r.retained.toFinset ⊆ v.hiddenOf.toFinset := by
    rw [hretEq_r]
    exact Multiset.toFinset_subset.mpr (Multiset.subset_of_le (Multiset.le_add_left _ _))
  /- `ReorgEnd-MutableBorrow-Kill` asks for the enclosing visible shared loans
     of the loan's position as an `OuterSharedLoans` walk; `Env.alphaAt` — the
     index the restore lemma reports — is exactly what such a walk accumulates.
     A path crossing a type-variable wrapper would make the loan `Frozen`, which
     its target-dead initial lifetime forbids. -/
  obtain ⟨π_src, v_src, P_src, hsrc, houter⟩ :
      ∃ (π_src : Path) (v_src : Value) (P_src : Projs),
        EnvRead Ω π_src v_src ∧
        OuterSharedLoans (Γ.killSet Alpha) Ω ∅ π_src v_src P_src (Ω.alphaAt (Γ.killSet Alpha) π_l) π_l := by
    rcases Env.outerSharedLoans_alphaAt (Γ := Γ.killSet Alpha)
        hinv.wellFormed.bindingsWf hinv.wellFormed.cmbHasCml hloan hinv.wellFormed.declsWf with hwalk | hfroz
    · exact hwalk
    · simp only [Value.FrozenValue, Value.Frozen] at hfroz
      exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfroz.1)).elim
  have hendable_r :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable
        D Δ (Γ.killSet Alpha) →
      v_r.Endable D Δ (Γ.killSet Alpha) := by
    intro hold
    simp only [Value.Endable] at hold
    exact Value.Endable.of_toBC hto_r
      (fun γ hmem => by
        change γ ∈ (Γ.killSet Alpha).frozen at hmem
        exact (Finset.mem_filter.mp hmem).1) (fun hγ => (Γ.killSet Alpha).hiddenLive hγ) hwf_r hinv.group hold hinv.wellFormed.declsWf
  /- The hard-obligation bound the backward transport reports: the value given
     back to the loan carries no more hard obligations than the value the borrow
     retained. This is what makes `Env.hardCountIn` decrease. -/
  have hclean_v := Value.hardCountIn_le_of_forall hclean_r
  let τ_c := v.toBC
  let τ_c_0 := (v.sharedCore D)
  obtain ⟨Ω_r, hto, hend⟩ :=
    hinv.bcEnd
  rw [← hto] at hend
  have hαPending : BC.LftDead (Γ.killSet Alpha) α :=
    .leDead hα₀ (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).1
  have hvWeak : v.WeakWellFormed D Δ :=
    (Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf).2.2.2.1.weak
      hinv.wellFormed.declsWf
  by_cases hdisj : Path.Disjoint π_l π_b
  case neg =>
    /- **`ReorgEnd-MutableBorrow-Cyclic`.**  The mutable loan does not sit
       beside its borrow but strictly *inside* it, so the borrowed value cannot
       be given back: the pair becomes cyclic instead. The whole rule is a
       **single** environment write at `π_b`; the loan is turned into a cyclic
       mutable loan at the *value* level, before the environment ever sees a
       cyclic mutable borrow. -/
    refine ⟨fun hp => (hdisj hp).elim, fun _ => ?_⟩
    have hinside : Path.IsPrefix (π_b ++ [PathElem.deref]) π_l :=
      hdichotomy.resolve_left hdisj
    have hprefix : Path.IsPrefix π_b π_l :=
      ⟨hinside.1, List.IsPrefix.trans ⟨[PathElem.deref], rfl⟩ hinside.2⟩
    have hne : π_l ≠ π_b := by
      intro heq
      subst π_l
      have hvalue := EnvRead.det hborrow hloan
      simp at hvalue
    obtain ⟨P_l, hπ_l, hreadInner⟩ :=
      hborrow.mutBorrow_prefix_inner hloan hprefix hne
    have hD := hinv.wellFormed.declsWf
    have hloanWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf
    have hborrowWf := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hborrow hinv.wellFormed.declsWf
    have hborrowValid := hinv.allValid.read hborrow
    have hvWf : v.WellFormed D Δ (Γ.killSet Alpha) ∅ true :=
      hborrowWf.2.2.2.1.change_alpha_core
        fun _ hβ => Or.inl (BC.LftSet.dead_of_mem_filterLe hα₀ hβ)
    /- The live/dead split on the loan's current lifetime, identical to the
       `-Kill` branch. -/
    obtain ⟨α'_l, hsplit, hα'valid, hα'le⟩ :
        ∃ α'_l : Option Lifetime,
          ((BC.LftLive (Γ.killSet Alpha) α_l ∧ α'_l = some α_l) ∨
            (BC.LftDead (Γ.killSet Alpha) (some α_l) ∧ α'_l = none)) ∧
          BC.LftLiveOpt (Γ.killSet Alpha) α'_l ∧
          BC.LftLe (Γ.killSet Alpha) α'_l (some α_l) := by
      by_cases hα_l : BC.LftDead (Γ.killSet Alpha) (some α_l)
      · exact ⟨none, Or.inr ⟨hα_l, rfl⟩,
          trivial, BC.LftLe.deadLe .empty⟩
      · have hlive : BC.LftLive (Γ.killSet Alpha) α_l :=
          BC.LftLiveNonempty.of_not_dead (α := some α_l) hα_l
        exact ⟨some α_l, Or.inl ⟨hlive, rfl⟩,
          hlive, BC.LftLe.refl rfl⟩
    have hα'opt : α'_l = some α_l ∨ α'_l = none := by
      rcases hsplit with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    /- Step 1: rewrite the loan into a cyclic mutable loan *inside* `v`. -/
    obtain ⟨v'_c, hwriteInner⟩ :=
      read_write_exists hreadInner (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs)
    /- The replacement is *not* well formed at `∅` — its future sequence lives
       at the index the descent into `v` reaches — so the transport form of
       `Value.endWrite_preserves`, which states the obligation at exactly that
       index, is the one that applies. -/
    have hcmlWf : ∀ {Α : BC.LftSet},
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed
          D Δ (Γ.killSet Alpha) Α true →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).WellFormed
          D Δ (Γ.killSet Alpha) Α true := by
      intro Α hold
      refine ⟨?_, fun _ h => absurd h (Finset.notMem_empty _), hold.2.2.1,
        hold.2.2.2.1, hold.2.2.2.2⟩
      intro hhidden
      exact BC.LftDead.leDead (hold.2.1 hhidden) hα'le
    have hcmlForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs) →
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside
          (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) := by
      intro μ Α' Y inside hold
      exact .cyclicMutLoan rfl
        ((Forgettable.mutLoan_inv hold).of_subtype (.mutLoan rfl rfl hα'le (.refl rfl)))
    have hcmlEnd :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).Endable D Δ (Γ.killSet Alpha) →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).Endable D Δ (Γ.killSet Alpha) := by
      intro h
      simpa only [Value.Endable] using h
    have hcmlFrozen :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).FrozenValue (Γ.killSet Alpha) →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).FrozenValue (Γ.killSet Alpha) := by
      intro hfrozen
      simp only [Value.FrozenValue, Value.Frozen] at hfrozen
      exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim
    have hcmlSub :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl hα'le (.refl rfl)
      | false =>
          simp only [Value.toBC]
          exact .refl rfl
    have hcmlOrigin :
        BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact BCOriginStep.mutLoan_le hα'le
      | false =>
          simp only [Value.toBC]
          exact BCOriginStep.refl rfl
    have hcmlHidden : Value.HiddenGrows (Value.mutLoan vis ℓ α₀ α_l τ_f τs)
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) :=
      .of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
    have hcmlLfts : (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC.lifetimes ⊆
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.lifetimes := by
      intro x hx
      cases vis with
      | false => simpa only [Value.toBC] using hx
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · refine Or.inl ?_
            rcases hα'opt with h | h
            · rw [h] at hx
              simpa using hx
            · rw [h] at hx
              simp at hx
          · exact Or.inr hx
    have hvHidden : v.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
      Value.hiddenSub_child (hinv.read_hiddenOf_live hhid hborrow) (e := .deref) rfl
    have hloanValid := hinv.allValid.read hloan
    have hα'Live : BC.LftLiveOpt Γ α'_l := by
      rcases hsplit with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hloanValid.2.1
      · trivial
    have hpres :=
      Value.endWrite_preserves_transport (hidden := true) (Alpha := Alpha)
        hD hvWf (by simp) hreadInner hwriteInner
        (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hcmlWf) hcmlForget hcmlEnd hcmlFrozen hcmlSub hcmlOrigin
        hborrowValid.2.2.2.2 ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
        hcmlHidden (Value.fresh_of_hiddenAdt_eq_empty (by simp only [Value.hiddenAdt]))
        (Value.newBC_of_subset hcmlLfts) hvHidden
    have hv'Wf : v'_c.WellFormed D Δ (Γ.killSet Alpha) ∅ true :=
      hpres.wellFormed
    have hv'Valid : v'_c.AllValidLifetimes Γ :=
      Value.AllValidLifetimes.write hborrowValid.2.2.2.2 hwriteInner
        ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
    /- Step 2: the single environment write that creates the pair. -/
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c)
    have hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω₁ :=
      .mutBorrowCyclic hborrow (hπ_l ▸ hloan)
        hα₀ hsplit hwriteInner hwrite_b
    /- The stored types and the well-formedness of the new value. -/
    have hcmbSub :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).toBC
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC := by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hαPending) (.refl rfl)
        (hpres.subtype.mono_alpha (Finset.empty_subset _))
    have hcmbOrigin :
        BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).toBC
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC := by
      simp only [Value.toBC]
      exact BCOriginStep.mutBorrow_ge (.deadLe hαPending)
        (Value.write_origin_back hreadInner hwriteInner hcmlOrigin hvWf.annotationsWf)
    have hcurrentCompat : BC.Compat D v.toBC τ_p := hborrowWf.2.1
    have hretainedCompat : BC.Compat D v'_c.toBC τ_p :=
      BC.Compat.trans (hpres.subtype.toCompatRec hD hv'Wf.toBC hv'Wf.toBC_closed) hcurrentCompat
    /- The pinned initial current view is the shared core of the original
       borrowed value: it is a shared view of the original image, which is
       below the image of the rebuilt value (the loan's lifetime only moves
       to a dead one). -/
    have hcmlUp :
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
          (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC
          (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC := by
      have hle : BC.LftLe (Γ.killSet Alpha) (some α_l) α'_l := by
        rcases hsplit with ⟨_, rfl⟩ | ⟨hdead, rfl⟩
        · exact BC.LftLe.refl rfl
        · exact BC.LftLe.deadLe hdead
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl hle (.refl rfl)
      | false =>
          simp only [Value.toBC]
          exact .refl rfl
    have hvUp : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ v.toBC v'_c.toBC :=
      Value.write_subtype_forward hreadInner hwriteInner hcmlUp hvWf.annotationsWf
    have hcoreBC := Value.sharedCore_toBC hD hvWf
    have hcoreWf : BC.Value.WellFormed D Δ.toBC (v.sharedCore D) :=
      (hvWf.weak hD).sharedCore_wf hD
    have hcoreShared : Pin D Δ (.ext (Γ.killSet Alpha)) ∅ .sharedStrict
          (v.sharedCore D) v'_c.toBC :=
      hcoreBC.snoc (BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
        hvUp.toExt)
    have hcmbWf :
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).WellFormed
          D Δ (Γ.killSet Alpha) ∅ true :=
      ⟨hretainedCompat.symm, .empty,
        HasType.refl _, hv'Wf,
        hborrowWf.2.2.2.2, (hv'Wf.weak hD).toBCWF, hborrowWf.2.2.1, hcoreShared, hcoreWf⟩
    have hcmbEnd :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).Endable D Δ (Γ.killSet Alpha) →
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).Endable
          D Δ (Γ.killSet Alpha) := by
      intro hold
      simp only [Value.Endable] at hold ⊢
      /- `Value.Endable` of a cyclic mutable borrow is the BC endability of its
         projection, and the projection's current type is `v'_c.toBC`. The
         give-back half comes from the borrow's own; the recursive half is the
         retained value's endability, replayed at `hidden = false` and pushed
         through `Value.Endable.toBC`. -/
      refine .mutBorrow (α := none) rfl
        (fun _ => BC.Subtype.trans hpres.subtype (hold.1 hαPending)) ?_
      have hpresEnd :=
        Value.endWrite_preserves_transport (hidden := false) (Alpha := Alpha)
          hD hvWf (fun _ => hold.2) hreadInner hwriteInner
          (fun {mode} hm => by
        have hmt : mode = true := hm rfl
        subst hmt
        exact hcmlWf) hcmlForget hcmlEnd hcmlFrozen hcmlSub hcmlOrigin
          hborrowValid.2.2.2.2 ⟨hα'Live, fun _ h => by simp at h, hloanValid.2.2.1, hloanValid.2.2.2⟩
          hcmlHidden (Value.fresh_of_hiddenAdt_eq_empty (by simp only [Value.hiddenAdt]))
          (Value.newBC_of_subset hcmlLfts) hvHidden
      exact (hpresEnd.endable rfl).toBC hv'Wf
    have hcmbFrozen :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).FrozenValue (Γ.killSet Alpha) →
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).FrozenValue
          (Γ.killSet Alpha) := by
      intro hfrozen
      simp only [Value.FrozenValue, Value.Frozen] at hfrozen
      exact (hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hfrozen.1)).elim
    /- The cyclic mutable borrow *is* well formed at `∅`, so its index-generic
       and forgettability obligations both come from that one fact. -/
    have hcmbWfAt : ∀ {Α : BC.LftSet},
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).WellFormed
          D Δ (Γ.killSet Alpha) Α true →
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).WellFormed
          D Δ (Γ.killSet Alpha) Α true :=
      fun _ => hcmbWf.of_empty_alpha
    have hcmbValid :
        (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c).AllValidLifetimes Γ :=
      ⟨trivial, fun _ h => by simp at h, hborrowValid.2.2.1, hborrowValid.2.2.2.1,
        Value.sharedCore_allLive hborrowValid.2.2.2.2,
        toBC_allLive (hv'Wf.weak hD) hv'Valid rfl, hv'Valid⟩
    have hcmbForget : ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
        Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α Y inside
          (Value.cyclicMutBorrow ℓ ∅ none τ_p_0 τ_p (v.sharedCore D) v'_c.toBC v'_c) := by
      intro μ Α Y inside _
      -- TODO(exadt-w3): forgettability of the created cyclic borrow
      -- `CMB(ℓ, ∅, ∅, τ_p_0, τ_p, sharedCore(v), toBC(v'_c), v'_c)` from that of
      -- `MB(ℓ, α₀, α, τ_p_0, τ_p, v)` in `ext(Γ.killSet Alpha)`: Forgettable-CyclicMutableBorrow
      -- needs `toBC(v'_c)` BC-extended-forgettable in `⟨Γ.killSet Alpha, X, ∅⟩` for some
      -- `X ⊆ hidden(v'_c)` and a chain `toBC(v'_c) ≤ τ_p` budgeted by `hidden(v'_c)`, while
      -- Forgettable-MutableBorrow gives the chain from `toBC(v)` and only the LLBCα
      -- forgettability of `v` (chains; the deleted `Forgettable.toBC` was FALSE).
      exact sorry
    have hlocal :=
      hwrite_b.endWrite_preserves hD
        hinv.wellFormed.bindingsWf hinv.endable
        hinv.anonDroppable hborrow
        hcmbWf hcmbForget (fun hold => hcmbEnd hold) (fun h => absurd h.1 hα₀.not_live)
        (fun h _ => absurd h hα₀.not_live) hcmbFrozen hcmbSub hcmbOrigin hinv.allValid hcmbValid
        (.wrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
          (by simp only [Value.retained]) (by simp only [Value.retained])
          (hwriteInner.hiddenGrows hreadInner hcmlHidden))
        (Value.fresh_of_hiddenAdt_subset (fun x hx => by
          simp only [Value.hiddenAdt] at hx ⊢
          rcases Finset.mem_union.mp (Write.hiddenAdt_subset_union hwriteInner hreadInner hx) with
            h | h
          · exact h
          · simp only [Value.hiddenAdt, Finset.notMem_empty] at h))
        (Value.newBC_of_subset (by
          intro x hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with (hx | hx) | hx
          · simp at hx
          · exact Or.inl (Or.inr hx)
          · have h := Write.toBC_lifetimes_subset_union (X := ∅) hwriteInner hreadInner
              (by rw [Finset.union_empty]; exact hcmlLfts) hx
            rw [Finset.union_empty] at h
            exact Or.inr h))
        (hinv.hiddenOf_live hhid)
    /- Lifetime validity. -/
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ :=
      hwrite_b.allValid hinv.allValid hborrow hcmbValid
    /- The hard-obligation count strictly decreases: the borrow's own `α₀` and
       the loan's `α₀` both go, and the cyclic loan's lifetime is not hard. -/
    have hinnerLt :
        v'_c.hardCountIn (Γ.killSet Alpha) < v.hardCountIn (Γ.killSet Alpha) := by
      refine Value.hardCount_write_lt hreadInner hwriteInner ?_
      simp only [Value.hardCountIn_mutLoan, Value.hardCountIn_cyclicMutLoan,
        hα₀.not_live, hα'valid, not_false_eq_true, not_true_eq_false, ↓reduceIte]
      omega
    have hlt : Ω₁.hardCountIn (Γ.killSet Alpha) < Ω.hardCountIn (Γ.killSet Alpha) := by
      refine Env.hardCount_write_lt hborrow hwrite_b ?_
      simp only [Value.hardCountIn_mutBorrow, Value.hardCountIn_cyclicMutBorrow,
        hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    /- The BC step is the same `End-MutableBorrow` the `-Kill` branch takes. -/
    have hcmlSameEnd : ∀ {target : BC.Value},
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.EndLifetimes D (Γ.killSet Alpha) target →
        (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC.EndLifetimes
          D (Γ.killSet Alpha) target := by
      intro target hold
      cases vis with
      | false =>
          simpa only [Value.toBC] using hold
      | true =>
          rcases hsplit with ⟨hlive, rfl⟩ | ⟨hdead, rfl⟩
          · simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.LftVar.ofOpt_none] using hold
          · have hold' :
                BC.Value.EndLifetimes D (Γ.killSet Alpha)
                  (.mutLoan (some α_l) (latestFuture τ_f τs)) target := by
              simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                  BC.LftVar.ofOpt_none] using hold
            simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some, BC.LftVar.ofOpt_none] using
              BC.Value.EndLifetimes.mutLoan_none_left hdead hold'
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Value.EndLifetimes D (Γ.killSet Alpha)
                (.mutBorrow none τ_p v.toBC) target := by
            exact BC.Value.EndLifetimes.mutBorrow_none_left hαPending
              (by simpa only [Value.toBC] using hold)
          cases hold' with
          | symbolic hv | ifThenElse hv => cases hv
          | resLoan hv | resBorrow hv => cases hv
          | mutBorrowDead hsource htarget hmem hp hc =>
              injection hsource with hαx hpx hcx
              simp only [BC.LftVar.none_eq_monadLift] at hαx
              subst hαx
              subst hpx
              subst hcx
              simp only [Value.toBC]
              exact .mutBorrowDead rfl htarget .empty hp
                (BC.Value.EndLifetimes.write_left_llbca
                  hc hreadInner hwriteInner hcmlSameEnd)
          | mutBorrowLive hsource htarget hnot hp hc =>
              injection hsource with hαx hpx hcx
              simp only [BC.LftVar.none_eq_monadLift] at hαx
              subst hαx
              exact hnot.elim
          | var hsource _ => cases hsource
          | lit hsource _ => cases hsource
          | fnPtr hsource => cases hsource
          | tuple hsource _ _ _ => cases hsource
          | shrBorrowDead hsource _ _ _ => cases hsource
          | shrBorrowLive hsource _ _ _ => cases hsource
          | mutLoanDead hsource _ _ _ => cases hsource
          | mutLoanLive hsource _ _ _ => cases hsource
          | shrLoanDead hsource _ _ _ => cases hsource
          | shrLoanLive hsource _ _ _ => cases hsource
          | box hsource _ _ => cases hsource
          | bot hsource _ => cases hsource
          | adt => simp only [reduceCtorEq] at *
          | cons => simp_all)
    obtain ⟨hwf₁, hnosb₁⟩ :=
      Env.cyclicPairCreated_wellFormed
        hinv.wellFormed hnosb
        hlocal.bindingsWf hborrow (hπ_l ▸ hloan)
        hα₀ rfl
        (HasType.write_back_of_step_nf hD (by simp only [Value.hiddenAdt])
          (by simp only [Value.retained])
          (fun hΓ ht => HasTypeY.leaf_of_step hD (hvWeak.read hreadInner)
            (by simp only [Value.hiddenAdt])
            (by simp only [Value.retained]) (by simp only [Value.own]) (by trivial)
            (fun _ hnf => cmlCreate_step hα'opt hnf)
            (fun _ hnf hf => cmlCreate_forget hD (mutLoan_latest_wf (hvWeak.read hreadInner))
              hα'opt hnf hf) hΓ ht)
          (fun _ hnf => cmlCreate_step hα'opt hnf)
          (fun _ hf => cmlCreate_forget_nf hD (mutLoan_latest_wf (hvWeak.read hreadInner))
            hα'opt hf)
          hvWeak (hcyclicFuture hdisj) hreadInner hwriteInner)
        hwriteInner hwrite_b
        ⟨(fun {_} {mode} hm => by
            have hmt : mode = true := hm rfl
            subst hmt
            exact hcmlWf),
          hcmlForget, hcmlEnd, (fun hfrozen => by
            simp only [Value.Frozen] at hfrozen
            exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim), hcmlSub⟩
        ⟨(fun {_} {mode} hm => by
            have hmt : mode = true := hm rfl
            subst hmt
            exact hcmbWfAt),
          hcmbForget, hcmbEnd, (fun hfrozen => by
            simp only [Value.Frozen] at hfrozen
            exact (hα₀.not_live ((Γ.killSet Alpha).frozenLive hfrozen.1)).elim), hcmbSub⟩
    exact ⟨Ω₁, ℓ, τ_p_0, τ_p, (v.sharedCore D), v'_c.toBC, v'_c,
      ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep, hwrite_b.read_written,
      hvalid₁, hlt, htarget₁,
      ⟨hinv.group, hlocal.endable, hvalid₁,
        hinv.outerFrozen.envWrite hborrow hwrite_b
          (fun hold => (hinv.frozenOrHidden_not_dead hhid hα₀ hold.1).elim),
        ⟨Ω₁.toBC, rfl, htarget₁⟩, hwf₁, hlocal.anonDroppable,
        /- `ReorgEnd-MutableBorrow-Cyclic` writes one binding, and the pair it
           creates lives entirely inside that binding. -/
        Env.CyclicPairsSameFrame.envWrite hinv.cyclicPairsSameFrame
          hinv.wellFormed hwf₁ hwrite_b,
        Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar
          hinv.wellFormed hwf₁ hborrow hwrite_b
          (hinv.wellFormed.envRead_no_var_of_not_frozen hborrow
            (fun hf => hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
          (by
            simp only [Call.varPayloads]
            exact hwriteInner.varPayloads_eq_of_no_var hreadInner
              (hinv.wellFormed.read_no_var_of_not_frozen
                (hborrow.append (.derefMutBorrow rfl rfl (.base rfl rfl))) hreadInner
                (fun hf => hα₀.not_live ((Γ.killSet Alpha).hiddenAsFrozen.frozenLive hf.1)))
              (by simp only [Call.varPayloads])),
        hstep.borrowDepAcyclic hinv.borrowDepAcyclic,
        (by
          have hM : v'_c.hiddenAdtM = v.hiddenAdtM := by
            simpa only [Value.hiddenAdtM, add_zero] using
              hwriteInner.hiddenAdtM_add hreadInner
          have hsub : Ω₁.hiddenOf.toFinset ⊆ Γ.hidden := by
            refine hwrite_b.hiddenOf_toFinset_subset hborrow hinv.hiddenInv.hiddenSub ?_
            intro x hx
            have hx' : x ∈ v'_c.hiddenOf := by
              simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using
                Multiset.mem_toFinset.mp hx
            rcases hwriteInner.mem_hiddenOf hreadInner hx' with h | h
            case inl =>
              exact (hborrow.hiddenOf_subset.trans hinv.hiddenInv.hiddenSub)
                (Multiset.mem_toFinset.mpr
                  (by simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using h))
            case inr =>
              simp [Value.hiddenOf, Value.hiddenAdt, Value.retained] at h
          have hrest : Env.CyclicSetsCoveredAt (Γ.killSet Alpha) Ω₁ ∧ Ω₁.TransportHiddenFree :=
            Env.mbCyclic_coveredAndTransportFree hinv.hiddenInv.cyclicCover
              hinv.hiddenInv.transportFree hinv.wellFormed.loanUnique
              hinv.wellFormed.borrowUnique hborrow hreadInner hα₀ hα'opt hwriteInner
              (Finset.ext fun x => by rw [← Value.mem_hiddenAdtM, ← Value.mem_hiddenAdtM, hM])
              hwrite_b
          exact ⟨hsub, hwrite_b.hiddenListsDistinct hborrow hinv.hiddenInv.hiddenDistinct
            (by simpa only [Value.hiddenAdtM] using hM.le), hrest.1, hrest.2⟩)⟩,
      hnosb₁⟩
  refine ⟨fun _ => ?_, fun hn => (hn hdisj).elim⟩
  by_cases hα_l : BC.LftDead (Γ.killSet Alpha) (some α_l)
  · let α'_l : Option Lifetime := none
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists
        (new := if vis then Value.fakeMutLoan α'_l v_r else v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        hα₀ (Or.inr ⟨hα_l, rfl⟩)
        hwrite_b hsrc houter hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l
        (if vis then Value.fakeMutLoan α'_l v_r else v_r) :=
      hwrite_l.read_written
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hold := hinv.allValid.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList).AllValidLifetimes Γ :=
        ⟨trivial, hold.2.2.1, hold.2.2.2.1, Value.sharedCore_allLive hold.2.2.2.2,
          toBC_allLive hvWeak hold.2.2.2.2 rfl⟩
      exact hwrite_b.allValid hinv.allValid hborrow hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (if vis then Value.fakeMutLoan α'_l v_r else v_r).AllValidLifetimes
            Γ := by
        cases vis with
        | true =>
            show (Value.fakeMutLoan α'_l v_r).AllValidLifetimes Γ
            exact ⟨trivial, hvalid_r⟩
        | false =>
            show v_r.AllValidLifetimes Γ
            exact hvalid_r
      exact hwrite_l.allValid hvalid₁ hloan₁ hnew
    have hbalanceBorrow :=
      Env.hardCount_write_balance
        (Γ := Γ.killSet Alpha) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList).hardCountIn (Γ.killSet Alpha) = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.hardCount_write_balance
        (Γ := Γ.killSet Alpha) hloan₁ hwrite_l
    have hborrowCount :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hardCountIn (Γ.killSet Alpha) =
          1 + v.hardCountIn (Γ.killSet Alpha) := by
      simp only [Value.hardCountIn_mutBorrow, hα₀.not_live, not_false_eq_true, ↓reduceIte]
    have hloanPos :
        0 < (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hardCountIn (Γ.killSet Alpha) := by
      simp only [Value.hardCountIn_mutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hgivenCount :
        (if vis then Value.fakeMutLoan α'_l v_r else v_r).hardCountIn (Γ.killSet Alpha) =
          v_r.hardCountIn (Γ.killSet Alpha) := by
      cases vis with
      | true => rfl
      | false => rfl
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Value.EndLifetimes D (Γ.killSet Alpha)
                (.mutBorrow α τ_p v.toBC) target := by
            simpa only [τ_c, Value.toBC] using hold
          simpa [τ_c, Value.toBC] using
            BC.Value.EndLifetimes.mutBorrow_none_left hαPending hold')
    have htarget₂ :
        BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          cases vis with
          | true =>
              /- `toBC`'s visible-ML case: the loan is a mutable loan in the BC
                 view, and so is the fake mutable loan given back, so
                 `End-MutableLoan-Dead` relates the two. -/
              show BC.Value.EndLifetimes D (Γ.killSet Alpha)
                (Value.fakeMutLoan α'_l v_r).toBC target
              simp only [Value.toBC]
              rw [hto_r]
              have hold' :
                  BC.Value.EndLifetimes D (Γ.killSet Alpha)
                    (.mutLoan (some α_l) (latestFuture τ_f τs))
                    target := by
                simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
                    BC.LftVar.ofOpt_none] using hold
              simpa [α'_l, hα_l, Value.toBC] using
                BC.Value.EndLifetimes.mutLoan_none_left hα_l hold'
          | false =>
              /- `toBC`'s hidden-ML case: the loan is absent from the BC view, and
                 the bare value written back converts to exactly the loan's own
                 BC image `latestFuture τ_f τ̄s`, so the BC end point does not
                 move at all. -/
              show BC.Value.EndLifetimes D (Γ.killSet Alpha) v_r.toBC target
              rw [hto_r]
              simpa only [Value.toBC] using hold)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack_dead hhid hnosb
        hborrow hloan hdisj hα₀ hαPending
        rfl rfl hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.deadLe .empty) (Or.inr rfl) hwrite_l
        hvalid₂ htarget₂ (Multiset.coe_toList _).symm.le
        (by rw [Multiset.coe_toList]) hret_r
    exact ⟨Ω₂, v_r, α'_l, τ_p_0, τ_p, τ_c_0, τ_c, _,
      ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
      hborrow₂, by
        cases vis with
        | true =>
            exact Or.inl hroot₂
        | false =>
            exact Or.inr ⟨rfl, hroot₂⟩,
      hvalid₂, by omega,
      htarget₂, hinv₂, hnosb₂⟩
  · let α'_l : Option Lifetime := some α_l
    have hα_l_live : BC.LftLive (Γ.killSet Alpha) α_l :=
      BC.LftLiveNonempty.of_not_dead (α := some α_l) hα_l
    /- The loan is visible here: its current lifetime is target-live, whereas
       well-formedness requires a hidden loan's current lifetime to be dead. -/
    have hvisible : vis = true := by
      cases vis with
      | true => rfl
      | false =>
          exact (LftCtxWellFormed.not_live_of_dead
              ((Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan hinv.wellFormed.declsWf).2.1 rfl)
              hα_l_live).elim
    subst hvisible
    obtain ⟨Ω₁, hwrite_b⟩ :=
      hborrow.write_exists
        (new := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList)
    have hloan₁ : EnvRead Ω₁ π_l
        (.mutLoan true ℓ α₀ α_l τ_f τs) :=
      (EnvWrite.read_disjoint hwrite_b hdisj.symm).mpr hloan
    obtain ⟨Ω₂, hwrite_l⟩ :=
      hloan₁.write_exists (new := .fakeMutLoan α'_l v_r)
    have hstep : DirectReorgEnd D Δ
        (Γ.killSet Alpha) Ω Ω₂ :=
      .mutBorrowKill hborrow hloan hdisj.symm
        hα₀
        (Or.inl ⟨hα_l_live, rfl⟩)
        hwrite_b hsrc houter hsequence hwrite_l
    have hroot₂ : EnvRead Ω₂ π_l (.fakeMutLoan α'_l v_r) :=
      hwrite_l.read_written
    have hborrow₂ : EnvRead Ω₂ π_b
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList) :=
      (EnvWrite.read_disjoint hwrite_l hdisj).mpr
        hwrite_b.read_written
    have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := by
      have hold := hinv.allValid.read hborrow
      have hnew :
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList).AllValidLifetimes Γ :=
        ⟨trivial, hold.2.2.1, hold.2.2.2.1, Value.sharedCore_allLive hold.2.2.2.2,
          toBC_allLive hvWeak hold.2.2.2.2 rfl⟩
      exact hwrite_b.allValid hinv.allValid hborrow hnew
    have hvalid₂ : Env.AllValidLifetimes Γ Ω₂ := by
      have hnew :
          (Value.fakeMutLoan α'_l v_r).AllValidLifetimes Γ :=
        ⟨(hinv.allValid.read hloan).2.1, hvalid_r⟩
      exact hwrite_l.allValid hvalid₁ hloan₁ hnew
    have hbalanceBorrow :=
      Env.hardCount_write_balance
        (Γ := Γ.killSet Alpha) hborrow hwrite_b
    have hdeadZero :
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c v.hiddenOf.toList).hardCountIn (Γ.killSet Alpha) = 0 := by
      rfl
    rw [hdeadZero] at hbalanceBorrow
    have hbalanceLoan :=
      Env.hardCount_write_balance
        (Γ := Γ.killSet Alpha) hloan₁ hwrite_l
    have hborrowCount :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hardCountIn (Γ.killSet Alpha) =
          1 + v.hardCountIn (Γ.killSet Alpha) := by
      simp only [Value.hardCountIn_mutBorrow, hα₀.not_live, not_false_eq_true, ↓reduceIte]
    have hloanPos :
        0 < (Value.mutLoan true ℓ α₀ α_l τ_f τs).hardCountIn (Γ.killSet Alpha) := by
      simp only [Value.hardCountIn_mutLoan, hα₀.not_live, not_false_eq_true, ↓reduceIte]
      omega
    have hgivenCount :
        (Value.fakeMutLoan α'_l v_r).hardCountIn (Γ.killSet Alpha) =
          v_r.hardCountIn (Γ.killSet Alpha) := rfl
    have htarget₁ :
        BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₁.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        hend hborrow hwrite_b (by
          intro target hold
          have hold' :
              BC.Value.EndLifetimes D (Γ.killSet Alpha)
                (.mutBorrow α τ_p v.toBC) target := by
            simpa only [τ_c, Value.toBC] using hold
          simpa [τ_c, Value.toBC] using
            BC.Value.EndLifetimes.mutBorrow_none_left hαPending hold')
    have htarget₂ :
        BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω₂.toBC Ω'_r :=
      BC.Env.EndLifetimes.write_left_llbca
        htarget₁ hloan₁ hwrite_l (by
          intro target hold
          simp only [Value.toBC]
          rw [hto_r]
          simpa [α'_l, hα_l, Value.toBC] using hold)
    obtain ⟨hinv₂, hnosb₂⟩ :=
      hinv.preserve_giveBack_dead hhid hnosb
        hborrow hloan hdisj hα₀ hαPending
        rfl rfl hwrite_b hsequence hto_r
        hwf_r hendable_r hlinks_r
        (BC.LftLe.refl rfl) (Or.inl rfl) hwrite_l
        hvalid₂ htarget₂ (Multiset.coe_toList _).symm.le
        (by rw [Multiset.coe_toList]) hret_r
    exact ⟨Ω₂, v_r, α'_l, τ_p_0, τ_p, τ_c_0, τ_c, _,
      ReorgEnd.Checked.single hinv.wellFormed hinv.cyclicResPairsUnderVar hstep,
      hborrow₂, Or.inl hroot₂, hvalid₂, by omega,
      htarget₂, hinv₂, hnosb₂⟩

/-- Disjoint return consumes the actual physical sequence. Old folded-view
    HasType is not a rule premise and is needed only by the separate cycle case. -/
theorem Env.ReorgInvariant.end_mutBorrow_disjoint_restored_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b π_l : Path} {ℓ : LoanId} {α₀ α_l : Lifetime} {vis : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hloan : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hdisj : Path.Disjoint π_l π_b)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hrestored : RestoredSequenceAt D Δ (Γ.killSet Alpha) Γ Ω (Ω.alphaAt (Γ.killSet Alpha) π_l) v τ_f τs) :
    CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l := by
  exact (hinv.end_mutBorrow_dead_checked_from_restored hhid hborrow hα₀ hloan
    (.inl hdisj) (fun hn => (hn hdisj).elim) hnosb hrestored).1 hdisj

/-- A no-hard current supplies its physical restoration without generic
    transport; the complete ordinary/cyclic ending construction is shared. -/
theorem Env.ReorgInvariant.end_mutBorrow_dead_noHard_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Γ.killSet Alpha) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hnh : v.NoHardPendingIn (Γ.killSet Alpha)) :
    (∃ π_l, CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
    CheckedMutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy, hrestored⟩ :=
    hinv.restore_mutBorrow_at_noHard hborrow hα₀ hfuture hnh
  by_cases hdisj : Path.Disjoint π_l π_b
  · exact .inl ⟨π_l, hinv.end_mutBorrow_disjoint_restored_checked hhid
      hborrow hloan hα₀ hdisj hnosb hrestored⟩
  · exact .inr ((hinv.end_mutBorrow_dead_checked_from_restored hhid hborrow hα₀ hloan
      hdichotomy (fun _ => hfuture hloan) hnosb hrestored).2 hdisj)

/-- Give back the selected borrow using the unrestricted source contract. -/
theorem Env.ReorgInvariant.end_mutBorrow_dead_checked {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Γ.killSet Alpha) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    (∃ π_l,
      CheckedMutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
    CheckedMutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  classical
  by_cases hnh : v.NoHardPendingIn (Γ.killSet Alpha)
  · exact hinv.end_mutBorrow_dead_noHard_checked hhid hborrow hα₀ hfuture hnosb hnh
  · obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdichotomy, hrestored⟩ :=
      hinv.restore_mutBorrow_at hborrow hα₀ hfuture
    have h := hinv.end_mutBorrow_dead_checked_from_restored hhid hborrow hα₀ hloan
      hdichotomy (fun _ => hfuture hloan) hnosb hrestored
    by_cases hdisj : Path.Disjoint π_l π_b
    · exact .inl ⟨π_l, h.1 hdisj⟩
    · exact .inr (h.2 hdisj)

theorem Env.ReorgInvariant.end_mutBorrow_dead {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Γ.killSet Alpha) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    (∃ π_l,
      MutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
    MutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b := by
  rcases hinv.end_mutBorrow_dead_checked hhid hborrow hα₀ hfuture hnosb with
    ⟨π_l, Ω', v', α', τp₀, τp, τc₀, τc, ηs, hs, hb, hl, hv, hm, ht, hi, hn⟩ |
    ⟨Ω', ℓ', τp₀, τp, τc₀, τc, v', hs, hb, hv, hm, ht, hi, hn⟩
  · exact Or.inl ⟨π_l, Ω', v', α', τp₀, τp, τc₀, τc, ηs, hs.toReorgEnd, hb, hl, hv, hm, ht, hi,
      hn⟩
  · exact Or.inr ⟨Ω', ℓ', τp₀, τp, τc₀, τc, v', hs.toReorgEnd, hb, hv, hm, ht, hi, hn⟩

/-- Seed-specialized mutable-borrow entry point. -/
theorem Env.ReorgInvariant.end_mutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hα₀ : α₀ ∈ Alpha)
    (hfuture : ∀ {vis : Bool} {π_l : Path} {α_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      HasType D Δ (Γ.killSet Alpha) ∅ v τ_f)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha)) :
    (∃ π_l, MutBorrowEndResult D Δ Γ Alpha Ω Ω'_r π_b π_l) ∨
      MutBorrowCyclicResult D Δ Γ Alpha Ω Ω'_r π_b :=
  hinv.end_mutBorrow_dead hhid hborrow (BC.LftCtx.dead_killSet hα₀) hfuture hnosb

end BorrowCheck.LLBCA

end
