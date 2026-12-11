module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksDeadSources

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # `hiddenUnprot_blocked`: the L7.2 placement of hidden, unprotected subjects

`reports/bc3-hcs-design-v17.md` R27.25 §1 (key lemma, checkpoint C66). Proof-only; stated over
existing definitions (`Env.HiddenPinned2`, the L7.2 conjunct; `Env.PinnablePath`;
`Env.InsideFoldedHidingChain`), no rule, invariant or theorem statement is changed.

* `Env.not_pinnable_of_hiddenUnprot`: under L7.2, a mutable borrow whose initial lifetime `α₀` is
  hidden and unprotected is not at a path pinnable for `α₀`.
* `Env.hiddenUnprot_blocked`: hence, at a named binding, it lies inside a folded value hiding `α₀`
  or a lifetime of its chain, or strictly below a `⊥(some …)`, PMB, CMB, CRL, VML or `RL(false)`
  blocker (`Env.notPinnable_cases`; the generic form of `FKSScratch4.l72_blocker`).
* `Env.hiddenUnprot_deadSource`: for a dead plain subject, the `⊥`/VML/`RL(false)`/CRL blockers give
  its form in `Γ^Ω` from their WF `Forgettable`; for a non-IFHC subject what remains is a PMB/CMB
  content (the `pinned_dead_forms` subjects).
* `Env.SimInvariant.hiddenUnprot_blocked`, `Env.SimInvariant.hiddenUnprot_deadSource`: the same,
  read off the simulation invariant (`wellFormedAndLive`, `hiddenPinned2`, `varFrozen`). -/

/-- **L7.2 contrapositive.** A mutable borrow whose initial lifetime is hidden and unprotected is
    not at a path pinnable for it. -/
theorem Env.not_pinnable_of_hiddenUnprot {Γ : LftCtx} {Ω : Env} (h72 : Env.HiddenPinned2 Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) : ¬ Ω.PinnablePath α₀ π := by
  rw [Finset.mem_sdiff] at hh
  exact fun hpin => hh.2 (h72 π ℓ α₀ α τ_p_0 τ_p w hr hpin (List.mem_toFinset.mp hh.1))

/-- **`Env.hiddenUnprot_blocked`** (R27.25 §1, key lemma). Under L7.2, a mutable borrow at a named
    binding whose initial lifetime `α₀` is hidden and unprotected lies inside a folded value hiding
    `α₀` or a lifetime of `chain_Ω(α₀)`, or enters the content `c` of a `⊥(some …)`, PMB, CMB, CRL,
    VML, non-reserved RL or dead borrow `u`: `π.projs = P₁ ++ e :: P₂`, `u` read at `P₁`, `c = u.e`. -/
theorem Env.hiddenUnprot_blocked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (h72 : Env.HiddenPinned2 Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {x : String} {root : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) :
    Ω.InsideFoldedHidingChain π α₀ ∨
      ∃ P₁ e P₂ u c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧ u.childAt e = some c ∧
        Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ τ, u = .bot (some c) τ) ∨
          (∃ ℓ' α₀' β τ'_p_0 τ'_p τ_c, u = .pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c c) ∨
          (∃ ℓ' Α_c α' τ'_p_0 τ'_p τ_c_0 τ_c,
            u = .cyclicMutBorrow ℓ' Α_c α' τ'_p_0 τ'_p τ_c_0 τ_c c) ∨
          (∃ vis ℓ' Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ' Α_c β₀ β τ_f τs c) ∨
          (∃ α₀' α' τ_f τs, u = .virtualMutLoan α₀' α' c τ_f τs) ∨
          (∃ ℓ' α₀' α' τ'_p vis β₀ β τ_f τs,
            u = .resLoan false ℓ' α₀' α' τ'_p c vis β₀ β τ_f τs) ∨
          (∃ α' τ'_p_0 τ'_p τ_c_0 τ_c, u = .deadMutBorrow α' τ'_p_0 τ'_p τ_c_0 τ_c (some c)) ∨
          (∃ α' τ₀ τ, u = .deadShrBorrow α' τ₀ τ (some c))) := by
  by_cases hifhc : Ω.InsideFoldedHidingChain π α₀
  · exact .inl hifhc
  · obtain ⟨b, root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact .inr (Env.notPinnable_cases hwf hb hrd (Env.not_pinnable_of_hiddenUnprot h72 hr hh)
      hifhc)

/-- **Sources of a hidden, unprotected dead subject** (R27.25 §1, consequence of the key lemma). A
    dead plain mutable borrow at a named binding, with `α₀` hidden and unprotected and not IFHC, has
    its form in `Γ^Ω` (from the WF `Forgettable` of its `⊥`/VML/`RL(false)`/CRL blocker), or enters
    the content of a PMB or a CMB read at a strict prefix `P₁` of its path. -/
theorem Env.hiddenUnprot_deadSource {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_v : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (h72 : Env.HiddenPinned2 Γ Ω)
    (hvf : Env.VarPayloadsFrozen Γ_v Ω) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {x : String} {root : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hnifhc : ¬ Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      ∃ P₁ e P₂ u, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
        ((∃ ℓ' α₀' β τ_p_0' τ_p' τ_c v, u = .pinnedMutBorrow ℓ' α₀' β τ_p_0' τ_p' τ_c v) ∨
          (∃ ℓ' Α_c α τ_p_0' τ_p' τ_c_0 τ_c v,
            u = .cyclicMutBorrow ℓ' Α_c α τ_p_0' τ_p' τ_c_0 τ_c v)) :=
  Env.namedHiddenDeadSource hwf hvf hb hr (Env.not_pinnable_of_hiddenUnprot h72 hr hh) hnifhc

/-- `Env.hiddenUnprot_blocked`, read off the simulation invariant (stated on
    `consAnonList held Ω`, whose named bindings are those of `Ω`'s frames). -/
theorem Env.SimInvariant.hiddenUnprot_blocked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {x : String} {root : Value}
    (hb : (Env.consAnonList held Ω).bindings[π.pos]? = some (BC.Binder.named x, root))
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hh : α₀ ∈ (Env.consAnonList held Ω).hidden.toFinset \ Env.prot Γ (Env.consAnonList held Ω)) :
    (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀ ∨
      ∃ P₁ e P₂ u c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧ u.childAt e = some c ∧
        Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ τ, u = .bot (some c) τ) ∨
          (∃ ℓ' α₀' β τ'_p_0 τ'_p τ_c, u = .pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c c) ∨
          (∃ ℓ' Α_c α' τ'_p_0 τ'_p τ_c_0 τ_c,
            u = .cyclicMutBorrow ℓ' Α_c α' τ'_p_0 τ'_p τ_c_0 τ_c c) ∨
          (∃ vis ℓ' Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ' Α_c β₀ β τ_f τs c) ∨
          (∃ α₀' α' τ_f τs, u = .virtualMutLoan α₀' α' c τ_f τs) ∨
          (∃ ℓ' α₀' α' τ'_p vis β₀ β τ_f τs,
            u = .resLoan false ℓ' α₀' α' τ'_p c vis β₀ β τ_f τs) ∨
          (∃ α' τ'_p_0 τ'_p τ_c_0 τ_c, u = .deadMutBorrow α' τ'_p_0 τ'_p τ_c_0 τ_c (some c)) ∨
          (∃ α' τ₀ τ, u = .deadShrBorrow α' τ₀ τ (some c))) :=
  Env.hiddenUnprot_blocked hinv.core.wellFormedAndLive.toWellFormed hinv.hiddenPinned2.real hb hr hh

/-- `Env.hiddenUnprot_deadSource`, read off the simulation invariant. -/
theorem Env.SimInvariant.hiddenUnprot_deadSource {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {x : String} {root : Value}
    (hb : (Env.consAnonList held Ω).bindings[π.pos]? = some (BC.Binder.named x, root))
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : α₀ ∈ (Env.consAnonList held Ω).hidden.toFinset \ Env.prot Γ (Env.consAnonList held Ω))
    (hnifhc : ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀) :
    HasType D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ w τ_p ∨
      ∃ P₁ e P₂ u, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
        ((∃ ℓ' α₀' β τ_p_0' τ_p' τ_c v, u = .pinnedMutBorrow ℓ' α₀' β τ_p_0' τ_p' τ_c v) ∨
          (∃ ℓ' Α_c α τ_p_0' τ_p' τ_c_0 τ_c v,
            u = .cyclicMutBorrow ℓ' Α_c α τ_p_0' τ_p' τ_c_0 τ_c v)) :=
  Env.hiddenUnprot_deadSource hinv.core.wellFormedAndLive.toWellFormed hinv.hiddenPinned2.real
    hinv.varFrozen hb hr hh hnifhc

/-- **`Env.SimInvariant.fksDead_of`** (R27.23 §1.2, R27.24 §1, R27.26 route (F)): a dead plain
    subject of the dead clause of `frozen_kill_steps` (hidden and unprotected `α₀`, or outside the
    current frame with `α₀` neither frozen nor hidden), not inside a folded value hiding its chain,
    and not in a held value, has its form in `Γ^(Ω_H)`, from a stored source; no endability:
    * outside the current frame: `dead_forms_outer` (its frozen-or-frozen-reached disjunct is
      excluded by the subject class, `Env.fksSubject_not_badHeaderClass`);
    * in a persistent anonymous binding: `dead_forms_anon` (`Env.SimInvariant.deadFormsAnon`);
    * in a named binding: L7.2 puts it under a `⊥`/VML/`RL(false)`/CRL blocker (the WF `Forgettable`)
      or in a PMB/CMB content (`pinned_dead_forms`), `Env.SimInvariant.hiddenUnprot_deadSource`.
    The held row (`Env.heldFksDead`, R27.23 §1.2) is not covered: `held.length ≤ π_b.pos`. -/
theorem Env.SimInvariant.fksDead_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) {π_b : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hcls : α₀ ∈ (Env.consAnonList held Ω).hidden.toFinset \ Env.prot Γ (Env.consAnonList held Ω) ∨
      ((Env.consAnonList held Ω).OutsideCurFrame π_b ∧
        α₀ ∉ Γ.frozen ∪ (Env.consAnonList held Ω).hidden.toFinset))
    (hnifhc : ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π_b α₀)
    (hnh : held.length ≤ π_b.pos) :
    HasType D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ w τ_p := by
  by_cases ho : (Env.consAnonList held Ω).OutsideCurFrame π_b
  · rcases hinv.deadFormsOuter π_b ℓ α₀ τ_p_0 τ_p w hr hnifhc ho with h | hf
    · exact h
    · exact (Env.fksSubject_not_badHeaderClass hinv.hiddenWf.2.1 hcls
        ⟨fun _ => hf, fun hn => absurd ho hn⟩).elim
  · obtain ⟨b, root, hb, -⟩ := EnvRead.iff_bindings.mp hr
    cases b with
    | anon => exact hinv.deadFormsAnon π_b ℓ α₀ τ_p_0 τ_p w hr ⟨hnh, ho, root, hb⟩ hnifhc
    | named x =>
        have hh := hcls.resolve_right fun h => ho h.1
        rcases hinv.hiddenUnprot_deadSource hb hr hh hnifhc with h | ⟨P₁, e, P₂, u, hπ, hu, hpc⟩
        · exact h
        · exact hinv.pinnedDeadForms π_b ℓ α₀ τ_p_0 τ_p w hr
            ⟨.named x, root, P₁, e, P₂, u, hb, hπ, hu, hpc⟩ hh hnifhc

end BorrowCheck.LLBCA

end
