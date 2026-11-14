module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandingSource
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableDying
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ResBorrowKillStep
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableDying

@[expose] public section

/-! # The endable source of a give-back's landed value, at the step's source (E2)

Round 30 (`reports/bc3-inv-call.md` §4, `reports/bc3-atk-call.md` claims 12–13): a give-back
writes a content `v_f` whose BC view is exactly the `latest` of the loan it gives back into
(`subtypedValSequence.toBC_latest`); at the reserved-borrow returns, the content `v_p` is typed
through the reserved borrow's **own** sequence and its view is the reserved borrow's `latest`
(claim 12). At the step's source, the reorganization invariant and the outer-frame facts of the
phase give that `latest` an endable source: the dying head's (`Env.ReorgInvariant.headSource`,
the loan give-backs), or the reserved borrow's (`killCovered_or_source`, as in
`endable_dying`'s `resBorrow` / `cyclicResBorrow` clauses). The written reserved borrow itself
has its form when its initial lifetime is dead (`pending_resBorrow_return`,
`pending_cyclicResBorrow_return`).

* `Call.Env.LandingSource_oft.of_phase`: the source fact of every give-back's landed value, from
  `Env.ReorgInvariant` and `Env.PhaseOuterFacts` at the step's source, but the cases of
  `Call.Env.GiveBackOpen_oft` (passed as a hypothesis). -/

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx LftLive LftDead)

open private Env.ReorgInvariant.killCovered_or_source
  Env.ReorgInvariant.pending_resBorrow_return Env.ReorgInvariant.pending_cyclicResBorrow_return
  Forgettable.headSource_ofBC
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

open private Env.ReorgInvariant.headSource
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndableDying

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The phase context `kill(Γ, Α)^Ω` is the kill of `Γ^Ω` at the non-hidden members of `Α`,
    which keeps the frozen lifetimes of `Γ^Ω` live. -/
private theorem groupH_lsp {Γ : BC.LftCtx} {A : Finset Lifetime} {Ω : Env}
    {Ω_r : BC.Env} (hri : Env.ReorgInvariant D Δ Γ A Ω_r Ω) :
    BC.NoOutliveFrozen (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden)) := by
  intro α hα
  rw [hri.killSet_hidden]
  rcases Env.mem_hctx_frozen hα with h | h
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hri.group α h))
  · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr h)

/-- A mutable borrow read below a value that is no mutable borrow and has a single child `c` at
    `e` lies below `c`. -/
private theorem Read.mutBorrow_below_single_lsp {nv r : Value} {e : PathElem} {T : PathElems}
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hch : ∀ e' c', nv.childAt e' = some c' → e' = e)
    (hr : Read nv T r) (hmb : ∃ ℓ α₀ α τ_p_0 τ_p w, r = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    ∃ T', T = [e] ++ T' := by
  cases T with
  | nil =>
      obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl⟩ := hmb
      exact absurd (Read.det hr (.base rfl rfl)).symm (hnmb ℓ α₀ α τ_p_0 τ_p w)
  | cons e' T' =>
      obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
      obtain rfl := hch e' c' hc'
      exact ⟨T', rfl⟩

/-- A read below a mutable borrow is the borrow itself or a read below its content. -/
private theorem Read.mutBorrow_cases_lsp {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {w r : Value} {T : PathElems}
    (hr : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) T r) :
    (T = [] ∧ r = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∨ ∃ T', T = [.deref] ++ T' := by
  cases T with
  | nil => exact .inl ⟨rfl, (Read.det hr (.base rfl rfl))⟩
  | cons e T' =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | deref => exact .inr ⟨T', rfl⟩
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- **The landed value of a loan give-back**: the content `v_f` written at the loan, or below
    the fake loan replacing a visible one, whose BC view is `latest` with an endable source. -/
private theorem LandingSource_oft.loan_lsp {Γ Γv : BC.LftCtx} {A : Finset Lifetime} {K : BC.LftCtx}
    {vis : Bool} {α' : Option Lifetime} {v_f : Value} {τ : BC.Value}
    (hK : Γ.killSet A = K) (hgroup : BC.NoOutliveFrozen Γ A) (hto : v_f.toBC = τ)
    (hs : BCValueEndableSource D Δ Γ Γv A τ) :
    Env.LandingSource_oft D Δ K (if vis then .fakeMutLoan α' v_f else v_f) := by
  cases vis with
  | false =>
      show Env.LandingSource_oft D Δ K v_f
      exact ⟨Γ, Γv, A, [], v_f, hK, hgroup, .base rfl rfl, by rw [hto]; exact hs,
        fun T _ _ _ _ _ _ => .inl ⟨T, rfl⟩⟩
  | true =>
      show Env.LandingSource_oft D Δ K (.fakeMutLoan α' v_f)
      refine ⟨Γ, Γv, A, [.loan], v_f, hK, hgroup, .fakeMutLoan rfl rfl (.base rfl rfl),
        by rw [hto]; exact hs, fun T ℓ α₀ τ_p_0 τ_p w hr => .inl ?_⟩
      exact Read.mutBorrow_below_single_lsp (fun _ _ _ _ _ _ h => by cases h)
        (fun e' c' hc => by
          cases e' with
          | loan => rfl
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc)
        hr ⟨_, _, _, _, _, _, rfl⟩

/-- **The landed value of a reserved-borrow return**: the written borrow `v_b` (below an activated
    reserved borrow when `res_b`), whose content `v_p` has the reserved borrow's `latest` as BC
    view, with an endable source; the written borrow itself, when its view is `∅`, has its
    form `hb` (`toBC v_p ≤ τ_f`). -/
private theorem LandingSource_oft.resBorrow_lsp {Γ Γv : BC.LftCtx} {A : Finset Lifetime}
    {K : BC.LftCtx} {res_b : Bool} {α : Option Lifetime} {τ_l : BC.Value} {ℓ : LoanId}
    {β₀ : Lifetime} {β_b : Option Lifetime} {τ_f_0 τ_f τ : BC.Value} {v_p : Value}
    (hK : Γ.killSet A = K) (hgroup : BC.NoOutliveFrozen Γ A) (hto : v_p.toBC = τ)
    (hs : BCValueEndableSource D Δ Γ Γv A τ)
    (hb : β_b = none → HasType D Δ K ∅ v_p τ_f) :
    Env.LandingSource_oft D Δ K (if res_b then
      .activatedResBorrow α τ_l β_b τ_f (.mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p) := by
  have hin : ∀ (T : PathElems) (ℓ' : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      Read (.mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p) T (.mutBorrow ℓ' α₀ none τ_p_0 τ_p w) →
        (∃ T', T = [.deref] ++ T') ∨ HasType D Δ K ∅ w τ_p := by
    intro T ℓ' α₀ τ_p_0 τ_p w hr
    rcases Read.mutBorrow_cases_lsp hr with ⟨-, heq⟩ | h
    · injection heq with h₁ h₂ h₃ h₄ h₅ h₆
      subst h₃ h₅ h₆
      exact .inr (hb rfl)
    · exact .inl h
  cases res_b with
  | false =>
      show Env.LandingSource_oft D Δ K (.mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p)
      exact ⟨Γ, Γv, A, [.deref], v_p, hK, hgroup, .derefMutBorrow rfl rfl (.base rfl rfl),
        by rw [hto]; exact hs, hin⟩
  | true =>
      show Env.LandingSource_oft D Δ K
        (.activatedResBorrow α τ_l β_b τ_f (.mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p))
      refine ⟨Γ, Γv, A, [.loan, .deref], v_p, hK, hgroup,
        .activatedResBorrow rfl rfl (.derefMutBorrow rfl rfl (.base rfl rfl)),
        by rw [hto]; exact hs, fun T ℓ' α₀ τ_p_0 τ_p w hr => ?_⟩
      cases T with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e T' =>
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              rcases hin T' ℓ' α₀ τ_p_0 τ_p w hr' with ⟨T'', rfl⟩ | h
              · exact .inl ⟨T'', rfl⟩
              · exact .inr h
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- Forgettable-VirtualMutableLoan, inverted: the loan type's forgettability. -/
private theorem Forgettable.vml_inv_lsp {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β₀ β : Lifetime} {v : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.virtualMutLoan β₀ β v τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
      (.mutLoan (BC.LftVar.ofOpt (some β)) (latestFuture τ_f τs)) := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | virtualMutLoan htarget hbc _ =>
      injection htarget with _ hβ _ hf hs
      subst hβ hf hs
      exact hbc
  | var htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget _ => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | deadMutBorrow htarget _ => simp at htarget
  | mutLoan htarget _ => simp at htarget
  | cyclicMutLoan htarget _ => simp at htarget
  | cyclicMutBorrow htarget _ _ => simp at htarget
  | pinnedMutBorrow htarget _ _ => simp at htarget
  | fakeMutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget _ => simp at htarget
  | adt htarget _ _ _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- Forgettable-CyclicMutableLoan, inverted. -/
private theorem Forgettable.cml_inv_lsp {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (h : Forgettable D Δ Γ Α inside (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan (BC.LftVar.ofOpt α) (latestFuture τ_f τs)) := by
  cases h with
  | cyclicMutLoan htarget hbc =>
      injection htarget with hvis hℓ hA hα hf hs
      subst hvis hℓ hA hα hf hs
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using hbc
  | _ => simp_all

/-- Forgettable-ReservedBorrow, inverted: the forgettability of the mutable borrow type it
    reverses. -/
private theorem Forgettable.rb_inv_lsp {Γ : BC.LftCtx} {Α : BC.LftSet} {inside res : Bool}
    {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    BC.Forgettable D Δ.toBC Γ Α inside
      (.mutBorrow (BC.LftVar.ofOpt β) τ_f (latestFuture τ_p τs)) := by
  cases h with
  | resBorrow htarget hbc =>
      cases htarget
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using hbc
  | _ => simp_all

/-- Forgettable-CyclicReservedBorrow, inverted. -/
private theorem Forgettable.crb_inv_lsp {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
      (.mutBorrow (BC.LftVar.ofOpt β) τ_f (latestFuture τ_p τs)) := by
  cases h with
  | cyclicResBorrow htarget hbc =>
      cases htarget
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using hbc
  | _ => simp_all

/-- **Row lemma, loans (VML, CML)** (round 33, `reports/bc3-inv-landing.md` §2–§4): endable
    evidence, at the step's source, at a node whose BC view is the loan type `⌊α mut τ_l⌋` (or
    `τ_l` itself, a hidden loan) and whose LLBCα forgettability is that of the loan type gives
    `τ_l` an endable source: the forgettability through Subtype-MutableLoan-Right, or the child
    source of the loan type. -/
theorem LandingSource_oft.loanLatestEv_lsp {Γ : BC.LftCtx} {A : Finset Lifetime} {Ω : Env}
    {Ω_r : BC.Env} (hri : Env.ReorgInvariant D Δ Γ A Ω_r Ω) {π : Path} {n : Value}
    {α : Option Lifetime} {τ_l : BC.Value} (hn : EnvRead Ω π n)
    (hto : n.toBC = .mutLoan (BC.LftVar.ofOpt α) τ_l ∨ n.toBC = τ_l)
    (hfg : ∀ {Γf : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}, Forgettable D Δ Γf Α inside n →
      BC.Forgettable D Δ.toBC Γf Α inside (.mutLoan (BC.LftVar.ofOpt α) τ_l))
    (hev : n.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))) :
    BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden)) τ_l := by
  have hD := hri.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf hn hD
  rcases hev.forgettable_or_source hD hw (hri.allValid.read_hctx hn) with
    ⟨Αf, inside, Γf, hle, hf⟩ | hs
  · have hl : BC.Forgettable D Δ.toBC Γf Αf inside τ_l :=
      .subtype (.mutLoanRight (α := α) rfl rfl (.refl rfl))
        (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hfg hf)
    exact BCValueEndableSource_of_forgettable (hl.mono hle)
  · rcases hto with hto | hto
    · rw [hto] at hs
      have hwl := hw.toBC
      have hcl := (hw.weak hD).toBC_closed
      rw [hto] at hwl hcl
      have hc := BCValueEndableSource_childSources hD hwl hcl hs
      simpa only [BCValueChildSources] using hc
    · rwa [hto] at hs

/-- **Row lemma, borrow views (RB, CRB)** (round 33, `reports/bc3-inv-landing.md` §5): endable
    evidence, at the step's source, at a node whose BC view is the mutable borrow type
    `&β mut (τ_f | τ_l)` and whose LLBCα forgettability is that type's gives `τ_l` an endable
    source and, at the view `∅`, the form `τ_l ≤ τ_f` in the run context: the forgettability's
    kill-step (`BC.Forgettable.mutBorrow_inv'`), or the endable source's kill-step at `∅`
    (`BCValueEndableSource.killStep_or_live`, the live alternative being dead). -/
theorem LandingSource_oft.borrowViewEv_lsp {Γ : BC.LftCtx} {A : Finset Lifetime} {Ω : Env}
    {Ω_r : BC.Env} (hri : Env.ReorgInvariant D Δ Γ A Ω_r Ω) {π : Path} {n : Value}
    {β : Option Lifetime} {τ_f τ_l : BC.Value} (hn : EnvRead Ω π n)
    (hto : n.toBC = .mutBorrow (BC.LftVar.ofOpt β) τ_f τ_l)
    (hfg : ∀ {Γf : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}, Forgettable D Δ Γf Α inside n →
      BC.Forgettable D Δ.toBC Γf Α inside (.mutBorrow (BC.LftVar.ofOpt β) τ_f τ_l))
    (hev : n.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))) :
    BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden)) τ_l ∧
      (β = none → BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet A) Ω) ∅ τ_l τ_f) := by
  have hD := hri.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf hn hD
  have hwl := hw.toBC
  have hcl := (hw.weak hD).toBC_closed
  rw [hto] at hwl hcl
  rcases hev.forgettable_or_source hD hw (hri.allValid.read_hctx hn) with
    ⟨Αf, inside, Γf, hle, hf⟩ | hs
  · obtain ⟨hsub, hfl⟩ := BC.Forgettable.mutBorrow_inv' hD hwl hcl (hfg hf)
    refine ⟨BCValueEndableSource_of_forgettable (hfl.mono hle), fun hβ => ?_⟩
    subst hβ
    rw [← hri.killSet_hidden]
    exact hsub.mono hle
  · rw [hto] at hs
    have hc := BCValueEndableSource_childSources hD hwl hcl hs
    refine ⟨by simpa only [BCValueChildSources] using hc, fun hβ => ?_⟩
    subst hβ
    rw [← hri.killSet_hidden]
    rcases BCValueEndableSource.killStep_or_live (α := none) hD (hwl.toWF hcl) hcl
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hs) with h | ⟨b, hnd, hge⟩
    · exact h
    · exact absurd (BC.LftDead.leDead .empty hge) hnd

/-- **Row lemma, an activated-reservation borrow of view `∅`** (round 33): endable evidence at
    `RB(true, …, β₀, ∅, τ_f_0, τ_f)` gives `latest ≤ τ_f` in the run context. Its forgettability is
    that of `&∅ mut (τ_f | latest)` (Forgettable-ReservedBorrow), whose kill-step at `∅` is the
    form; an endable source of its BC view `resBorrow(α, latest, ∅, τ_f)` gives it by
    `BCValueEndableSource.resBorrowNoneForm_rbk` (round 34). -/
theorem LandingSource_oft.rbTrueEv_lsp {Γ : BC.LftCtx} {A : Finset Lifetime} {Ω : Env}
    {Ω_r : BC.Env} (hri : Env.ReorgInvariant D Δ Γ A Ω_r Ω) {π : Path} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value}
    (hn : EnvRead Ω π (.resBorrow true ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f))
    (hev : (Value.resBorrow true ℓ α₀ α τ_p τs β₀ none τ_f_0 τ_f).EndableEvidence D Δ
      (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))) :
    BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet A) Ω) ∅ (latestFuture τ_p τs) τ_f := by
  have hD := hri.wellFormed.declsWf
  have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf hn hD
  rcases hev.forgettable_or_source hD hw (hri.allValid.read_hctx hn) with
    ⟨Αf, inside, Γf, hle, hf⟩ | hs
  · have hbc := Forgettable.rb_inv_lsp hf
    have hwbc := (hw.weak hD).toBCWF
    simp only [Value.toBC, BC.Value.WellFormed.resBorrow_iff] at hwbc
    have hmb := BC.Value.WellFormed.mutBorrow_iff.mpr
      ⟨hwbc.1.symm, hwbc.2.2.1, hwbc.2.1, hwbc.2.2.2.2⟩
    obtain ⟨hsub, -⟩ := BC.Forgettable.mutBorrow_inv' hD hmb.toL hmb.closed hbc
    rw [← hri.killSet_hidden]
    exact hsub.mono hle
  · have hwbc := (hw.weak hD).toBCWF
    have hcl := (hw.weak hD).toBC_closed
    simp only [Value.toBC] at hwbc hcl hs
    rw [← hri.killSet_hidden]
    exact BCValueEndableSource.resBorrowNoneForm_rbk (a := some α) hD hwbc hcl hs

/-- The BC view of a cyclic mutable loan: its loan type, or `latest` when hidden. -/
theorem Value.cml_toBC_lsp (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) :
    (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC =
        .mutLoan (BC.LftVar.ofOpt α) (latestFuture τ_f τs) ∨
      (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC = latestFuture τ_f τs := by
  cases vis with
  | true => exact .inl (by simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt])
  | false => exact .inr (by simp only [Value.toBC])

/-- **E2 at the step's source: the endable source of a give-back's landed value**
    (`reports/bc3-inv-call.md` §4, `reports/bc3-atk-call.md` claims 12–13), from the
    reorganization invariant and the outer-frame facts of the phase at the step's source, at one
    `(Γ, A)` whose phase context is the run context. The landed content's BC view is `latest`
    (`subtypedValSequence.toBC_latest`):
    * MB-Kill, PMB-Kill: the dying mutable loan's head source (`headSource`), through the loan's
      child below a visible loan;
    * CRB-MutReturn: the dying cyclic reserved loan's head source, likewise;
    * ReservedBorrow-Activate: the reserved borrow's `latest` (claim 12) from its dying `α₀`
      (`killCovered_or_source`, as `endable_dying`'s `resBorrow` clause); the written borrow of
      view `∅` has its form at a dead `β₀` (`pending_resBorrow_return`);
    * ReorgEnd-CyclicReservedBorrow at a dead `β₀`: the cyclic reserved borrow's `latest`
      (`endable_dying`'s `cyclicResBorrow` clause) and the written borrow's form
      (`pending_cyclicResBorrow_return`).
    The other give-backs are `Call.Env.GiveBackOpen_oft`'s cases (`hopen`). -/
theorem Env.LandingSource_oft.of_phase {Γ : BC.LftCtx} {A : Finset Lifetime} {Ω Ω' Ω₁ : Env}
    {Ω_r : BC.Env} {π : Path} {nv : Value}
    (hri : Env.ReorgInvariant D Δ Γ A Ω_r Ω) (hfacts : Env.PhaseOuterFacts D Δ Γ A Ω)
    (hgb : Env.GiveBackLast_oft D Δ (Env.hctx (Γ.killSet A) Ω) Ω Ω' Ω₁ π nv)
    (hev : ∀ {n : Value}, Env.GiveBackOpen_oft D Δ (Env.hctx (Γ.killSet A) Ω) Ω Ω' Ω₁ π nv →
      EnvRead Ω π n →
      n.EndableEvidence D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))) :
    Env.LandingSource_oft D Δ (Env.hctx (Γ.killSet A) Ω) nv := by
  have hD := hri.wellFormed.declsWf
  have hK := hri.killSet_hidden
  have hgroup := groupH_lsp hri
  have hgb₀ := hgb
  /- the endable source of a dying mutable loan's `latest` -/
  have mutLoanSrc : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
      {α_l : Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f τs) →
      LftDead (Env.hctx (Γ.killSet A) Ω) (some α₀) →
      BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))
        (latestFuture τ_f τs) := by
    intro π_l vis ℓ α₀ α_l τ_f τs hl hd
    have hs := hri.headSource hfacts hl hd (fun h => h) rfl trivial
    have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf hl hD
    cases vis with
    | true =>
        have hc := BCValueEndableSource_childSources hD
          (by simpa only [Value.toBC] using hw.toBC)
          (by simpa only [Value.toBC, BC.Value.Closed] using (hw.weak hD).toBC_closed) hs
        simpa only [Value.toBC, BCValueChildSources] using hc
    | false => simpa only [Value.toBC] using hs
  /- the endable source of a dying cyclic reserved loan's `latest` -/
  have crlSrc : ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) →
      LftDead (Env.hctx (Γ.killSet A) Ω) (some β₀) →
      BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))
        (latestFuture τ_f τs) := by
    intro π_l vis ℓ Α_c β₀ β_l τ_f τs v_c hl hd
    have hs := hri.headSource hfacts hl hd (fun h => h) rfl trivial
    have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf hl hD
    cases vis with
    | true =>
        have hc := BCValueEndableSource_childSources hD
          (by simpa only [Value.toBC] using hw.toBC)
          (by simpa only [Value.toBC, BC.Value.Closed] using (hw.weak hD).toBC_closed) hs
        simpa only [Value.toBC, BCValueChildSources] using hc
    | false => simpa only [Value.toBC] using hs
  /- a reserved-borrow return from a dying `α₀`: the open case, or the landed value's source -/
  have rbCase : ∀ {π_b : Path} {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value} {v_p : Value},
      EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p τs β₀ β_b τ_f_0 τ_f) →
      LftDead (Env.hctx (Γ.killSet A) Ω) (some α₀) → v_p.toBC = latestFuture τ_p τs →
      (β_b = none → ¬ LftDead (Env.hctx (Γ.killSet A) Ω) (some β₀) →
        BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet A) Ω) ∅ (latestFuture τ_p τs) τ_f) →
        Env.LandingSource_oft D Δ (Env.hctx (Γ.killSet A) Ω) (if res_b then
          .activatedResBorrow (some α_b) (latestFuture τ_p τs) β_b τ_f
            (.mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p)
          else .mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p) := by
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p τ_f_0 τ_f τs v_p hb hd hto hform
    have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf hb hD
    have hs : BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))
        (latestFuture τ_p τs) := by
      rcases hri.killCovered_or_source hfacts hb hd (fun h => h.1) with hk | hs |
        ⟨Αf, inside, Γf, hle, hfg⟩
      · rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, heq, -, hf⟩ |
          ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
        cases heq
        rw [← hK] at hf
        exact BCValueEndableSource_of_forgettable hf
      · have hc := BCValueEndableSource_childSources hD hw.toBC (hw.weak hD).toBC_closed hs
        cases res_b with
        | true => simpa only [Value.toBC, BCValueChildSources] using hc
        | false => simpa only [Value.toBC, BCValueChildSources] using hc
      · -- Forgettable-ReservedBorrow's BC premise forgets the latest promise (S4)
        have hwbc := (hw.weak hD).toBCWF
        cases hfg with
        | resBorrow htarget hbc =>
            cases htarget
            cases res_b with
            | false =>
                simp only [Value.toBC] at hwbc
                have hf' := (BC.Forgettable.mutBorrow_inv' hD hwbc.toL hwbc.closed hbc).2.mono hle
                rw [← hK] at hf'
                exact BCValueEndableSource_of_forgettable hf'
            | true =>
                simp only [Value.toBC, BC.Value.WellFormed.resBorrow_iff] at hwbc
                have hmb := BC.Value.WellFormed.mutBorrow_iff.mpr
                  ⟨hwbc.1.symm, hwbc.2.2.1, hwbc.2.1, hwbc.2.2.2.2⟩
                have hf' := (BC.Forgettable.mutBorrow_inv' hD hmb.toL hmb.closed hbc).2.mono hle
                rw [← hK] at hf'
                exact BCValueEndableSource_of_forgettable hf'
        | _ => simp only [reduceCtorEq] at *
    refine LandingSource_oft.resBorrow_lsp hK hgroup hto hs fun hβ => ?_
    show BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet A) Ω) ∅ v_p.toBC τ_f
    rw [hto]
    by_cases hdβ : LftDead (Env.hctx (Γ.killSet A) Ω) (some β₀)
    · exact hri.pending_resBorrow_return hfacts hb hdβ
    · exact hform hβ hdβ
  /- a cyclic reserved-borrow return: the open case (`β₀` not dead), or the landed value's
     source -/
  have crbCase : ∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β_b : Option Lifetime} {τ_b_0 τ_b τ_p : BC.Value} {τs : List BC.Value} {v_p : Value},
      EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs) →
      v_p.toBC = latestFuture τ_p τs →
      (¬ LftDead (Env.hctx (Γ.killSet A) Ω) (some β₀) →
        BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))
          (latestFuture τ_p τs) ∧
        (β_b = none →
          BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet A) Ω) ∅ (latestFuture τ_p τs) τ_b)) →
        Env.LandingSource_oft D Δ (Env.hctx (Γ.killSet A) Ω) (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) := by
    intro π_b ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs v_p hb hto hnd
    by_cases hd : LftDead (Env.hctx (Γ.killSet A) Ω) (some β₀)
    swap
    · obtain ⟨hs, hform⟩ := hnd hd
      refine LandingSource_oft.resBorrow_lsp (res_b := false) (α := none) (τ_l := τ_p) hK
        hgroup hto hs fun hβ => ?_
      show BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet A) Ω) ∅ v_p.toBC τ_b
      rw [hto]
      exact hform hβ
    have hw := Env.wellFormed_read_at hri.wellFormed.bindingsWf hb hD
    have hs : BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (A.filter (· ∉ Ω.hidden))
        (latestFuture τ_p τs) := by
      rcases hri.killCovered_or_source hfacts hb hd (fun h => h) with hk | hs |
        ⟨Αf, inside, Γf, hle, hfg⟩
      · rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
          ⟨_, _, _, _, _, _, _, _, _, heq, -, hf⟩
        cases heq
        rw [← hK] at hf
        exact BCValueEndableSource_of_forgettable hf
      · have hc := BCValueEndableSource_childSources hD hw.toBC (hw.weak hD).toBC_closed hs
        simpa only [Value.toBC, BCValueChildSources] using hc
      · have hs' := Forgettable.headSource_ofBC (Γv := Env.hctx Γ Ω)
          (by rwa [← hK] at hle) hfg trivial
        have hc := BCValueEndableSource_childSources hD hw.toBC (hw.weak hD).toBC_closed hs'
        simpa only [Value.toBC, BCValueChildSources] using hc
    refine LandingSource_oft.resBorrow_lsp (res_b := false) (α := none) (τ_l := τ_p) hK
      hgroup hto hs fun _ => ?_
    show BC.Subtype D Δ.toBC (Env.hctx (Γ.killSet A) Ω) ∅ v_p.toBC τ_b
    rw [hto]
    exact hri.pending_cyclicResBorrow_return hfacts hb hd
  cases hgb with
  | mutBorrowKill _ hl _ hd _ _ _ _ hseq _ =>
      exact LandingSource_oft.loan_lsp hK hgroup hseq.toBC_latest (mutLoanSrc hl hd)
  | pinnedMutBorrowKill _ hl _ hd _ _ _ _ hseq _ =>
      exact LandingSource_oft.loan_lsp hK hgroup hseq.toBC_latest (mutLoanSrc hl hd)
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hl _ _ _ _ hseq _ =>
      exact LandingSource_oft.loan_lsp (vis := true) hK hgroup hseq.toBC_latest
        (LandingSource_oft.loanLatestEv_lsp (α := some α) hri hl
          (.inl (by simp [Value.toBC, BC.LftVar.ofOpt])) Forgettable.vml_inv_lsp
          (hev (.virtualMutLoan hgb₀ hl) hl))
  | cyclicMutBorrow _ hl _ _ _ _ hseq _ =>
      exact LandingSource_oft.loan_lsp hK hgroup hseq.toBC_latest
        (LandingSource_oft.loanLatestEv_lsp hri hl (Value.cml_toBC_lsp _ _ _ _ _ _)
          Forgettable.cml_inv_lsp (hev (.cyclicMutLoan hgb₀ hl) hl))
  | cyclicResBorrowMutReturn hl _ hd _ _ _ _ hseq _ hv _ =>
      subst hv
      exact LandingSource_oft.loan_lsp hK hgroup hseq.toBC_latest (crlSrc hl hd)
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁' P_src Α_b
      _ hb hd _ _ _ hseq hvb hv'b _ _ _ _ _ _ _ =>
      subst hvb hv'b
      refine rbCase hb hd hseq.toBC_latest fun hβ hnd => ?_
      subst hβ
      have hev' := hev (.resBorrowLive hgb₀ hb hnd) hb
      cases res_b with
      | false =>
          exact (LandingSource_oft.borrowViewEv_lsp hri hb
            (by simp [Value.toBC, BC.LftVar.ofOpt]) Forgettable.rb_inv_lsp hev').2 rfl
      | true => exact LandingSource_oft.rbTrueEv_lsp hri hb hev'
  | cyclicResBorrow _ hb _ _ _ hseq _ _ =>
      exact crbCase hb hseq.toBC_latest fun hnd =>
        LandingSource_oft.borrowViewEv_lsp hri hb
          (by simp [Value.toBC, BC.LftVar.ofOpt]) Forgettable.crb_inv_lsp
          (hev (.cyclicResBorrow hgb₀ hb hnd) hb)

end BorrowCheck.LLBCA.Call

end
