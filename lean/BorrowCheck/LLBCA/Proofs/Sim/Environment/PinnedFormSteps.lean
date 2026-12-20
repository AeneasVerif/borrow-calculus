module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenUnprotBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsImage
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MirrorTransferNl
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin

@[expose] public section

namespace BorrowCheck.LLBCA.PinnedFormSteps

open BorrowCheck BorrowCheck.LLBCA
open BorrowCheck.BC (LftCtx)
open BorrowCheck.LLBCA.DeadFormsImage (MirrorResidue)

/-! # The status-change cases S1–S4 of `pinned_dead_forms` (R27.25 §1): the form at the step

`reports/bc3-hcs-design-v17.md` R27.25 §1 (table "Every way a subject appears", rows S1–S4) and
R27.24 §2–§3. Proof-only; every lemma is stated over existing definitions, with an explicit
`HasType` conclusion in the hidden extension of the step's context; no rule, invariant or theorem
statement is changed.

A `pinned_dead_forms` subject changes status only at a hiding Fold (S1: `α₀` becomes hidden) or at
an End (S2: `α₀` loses protection; S3: a borrow inside a PMB/CMB content becomes dead, e.g.
ReorgEnd-MutableBorrow-Keep; S4: a PMB-Kill/CMB-End give-back lands a borrow, live or dead in
`v_c`). In each case the subject is read in a state `Ω` well formed in a context `Γ'` in which
`Ω.toBC` is BC-endable: the post-Fold context `kill(Γ, γ⃗)` at the Fold, `kill(Γ, Α)` at the End.
Where that BC-endability comes from is the consumer's obligation (see `form_S1_fold`,
`form_postEnd`).

* `form_of_pmb_content_visible`, `form_of_cmb_content_visible`: the PMB/CMB mirror. A dead plain
  mutable borrow at a structural position of the content of a PMB/CMB that lies at a BC-visible
  position of a named current-frame binding, the stored `τ_c` naming no hidden lifetime and no
  hidden lifetime being live in `Γ'`, has its form in `Γ'^Ω`, unless `τ_c` leaves the structural
  heads (`MirrorResidue`, R-IMG-HDR).
* `form_of_pinnedStored`, `form_pinnedContent`: the case split for a subject entering a PMB/CMB
  content (`Env.EntersPinnedContent`, `Sim/Environment/DeadForms.lean`, at a named current-frame
  binding): the form, or a named residue (`PinnedResidue`: R-IMG-NEST, R-IMG-PATH,
  R-IMG-HID, R-IMG-HDR). No L7.2 is used, so this applies mid-End too, where L7.2 only holds with
  pins pending.
* `form_atStep_hiddenUnprot`: the case split for a named, current-frame, non-IFHC dead subject with
  `α₀ ∈ hidden(Ω) \ prot(Γ', Ω)`, in a state satisfying L7.2 (`Env.hiddenUnprot_blocked`): a
  `⊥`/VML/`RL(false)`/CRL blocker gives the form from its WF `Forgettable`, a PMB/CMB blocker goes
  through `form_of_pinnedStored`.
* `form_S1_fold` (S1, at the post-Fold state, where L7.2 holds in `kill(Γ, γ⃗)`) and `form_postEnd`
  (S2, S3, S4, placement-based, `kill(Γ, Α)`, `hidden_wf_end`). The S4 statement assumes nothing on
  the landed borrow's status in `v_c` (live or dead).
* Round 8 (R-IMG-NEST, R-IMG-PATH): `form_nestedG` / `form_chain` follow the subject from the
  root and compose the mirrors through nested PMB/CMB contents; their residue `NestResidueG` /
  `ChainResidue` is narrower than `PinnedResidue`. Consumers: `form_pinnedContent_nestedG`,
  `form_atStep_hiddenUnprot_nestedG` (the `_nestedG` twins of the lemmas above).
* Round 25 (R-IMG-PATH, `E2Core.lean`): `form_chain` also composes through the other path nodes
  of a content (loans, visible reserved loans, conditionals, activated reserved loans and borrows,
  folds: `node_tie`, by `BC.SubtypeInvNodes.nodeInv`); `NestResidue.stop` is gone. -/

/-- **R-IMG-NEST** (R27.25 §1): BC's `endable` does not reach the PMB/CMB read at `P₁` in `root`,
    which lies below a non-visible position (nested in a `⊥`, another PMB/CMB, a folded value, an
    `RL(false)`, an activated RL, a CRL or a VML): the mirror has to be composed through the enclosing containers.
    Narrowed by `form_nestedG` (`NestResidueG`). -/
def RImgNest (root : Value) (P₁ : PathElems) : Prop :=
  ¬ root.VisibleAlong P₁

/-- The residues of the PMB/CMB mirror, for a PMB/CMB `u` read at `P₁` with stored type `τ_c` and
    content `c`, the subject being read at `P₂` in `c`:
    * the PMB/CMB is not reached (`RImgNest`, R-IMG-NEST);
    * it is reached, but `P₂` is not structural in `c` (it enters a loan, a fold, a `⊥`, another
      PMB/CMB, …: R-IMG-PATH);
    * both hold, but `τ_c` names a hidden lifetime (by `hidden_wf`, only in a layout annotation:
      `Env.HiddenWf` excludes hidden lifetimes from the `toBC.lifetimes` of a named binding, while
      `BC.Ty.HiddenFree` reads `fullLifetimes`: R-IMG-HID);
    * or all three hold, but `τ_c` leaves the structural heads along `P₂` (`MirrorResidue`,
      R-IMG-HDR). -/
def PinnedResidue (Ω : Env) (root : Value) (P₁ P₂ : PathElems) (u c : Value) : Prop :=
  ∃ τ_c, PinnedStored u c τ_c ∧
    (RImgNest root P₁ ∨ (root.VisibleAlong P₁ ∧ ¬ c.StructAlong P₂) ∨
      (root.VisibleAlong P₁ ∧ c.StructAlong P₂ ∧ ¬ τ_c.HiddenFree Ω) ∨
      (root.VisibleAlong P₁ ∧ c.StructAlong P₂ ∧ τ_c.HiddenFree Ω ∧
        MirrorResidue τ_c (PathElems.toBCS P₂)))

/-- **PMB mirror at the step.** In a state `Ω` well formed in `Γ'`, with `Ω.toBC` endable in `Γ'`
    and no hidden lifetime live in `Γ'`, a dead plain mutable borrow at a structural position `P₂`
    of the content `v` of a PMB read at a BC-visible position `P₁` of a named current-frame binding,
    the PMB's stored type `τ_c` naming no hidden lifetime, has its form in `Γ'^Ω`, unless `τ_c`
    leaves the structural heads along `P₂`. -/
theorem form_of_pmb_content_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ' Ω ad) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC)
    (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) {π : Path} {x : String} {root : Value}
    {P₁ P₂ : PathElems} {ℓ' : LoanId} {α₀' : Lifetime} {β : Option Lifetime}
    {τ'_p_0 τ'_p τ_c : BC.Ty} {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hu : Read root P₁ (.pinnedMutBorrow ℓ' α₀' β τ'_p_0 τ'_p τ_c v))
    (hvis : root.VisibleAlong P₁) (hrc : Read v P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hs : v.StructAlong P₂) (hτ : τ_c.HiddenFree Ω) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ MirrorResidue τ_c (PathElems.toBCS P₂) := by
  have hD := hwf.declsWf
  have hwfu := (hwf.bindingsWf _ (List.mem_of_getElem? hb)).read_at hu hD
  have he := DeadFormsImage.endable_of_visible P₁ root
    (hE _ _ (DeadFormsImage.mem_toBC_of_named_cur hb hcur)) hvis hu
  have hst := Read.structAt_toBC hrc hs
  simp only [Value.toBC] at hst
  exact DeadFormsImage.form_of_pmb_mirror hD hwfu he (DeadFormsImage.MirrorTransfer.hctx hX hτ)
    hst

/-- **CMB mirror at the step**, as `form_of_pmb_content_visible`. -/
theorem form_of_cmb_content_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ' Ω ad) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC)
    (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) {π : Path} {x : String} {root : Value}
    {P₁ P₂ : PathElems} {ℓ' : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ'_p_0 τ'_p τ_c_0 τ_c : BC.Ty} {v : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hu : Read root P₁ (.cyclicMutBorrow ℓ' Α_c α τ'_p_0 τ'_p τ_c_0 τ_c v))
    (hvis : root.VisibleAlong P₁) (hrc : Read v P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hs : v.StructAlong P₂) (hτ : τ_c.HiddenFree Ω) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ MirrorResidue τ_c (PathElems.toBCS P₂) := by
  have hD := hwf.declsWf
  have hwfu := (hwf.bindingsWf _ (List.mem_of_getElem? hb)).read_at hu hD
  have he := DeadFormsImage.endable_of_visible P₁ root
    (hE _ _ (DeadFormsImage.mem_toBC_of_named_cur hb hcur)) hvis hu
  have hst := Read.structAt_toBC hrc hs
  simp only [Value.toBC] at hst
  exact DeadFormsImage.form_of_cmb_mirror hD hwfu he (DeadFormsImage.MirrorTransfer.hctx hX hτ)
    hst

/-- **The PMB/CMB case split.** A dead plain mutable borrow read along `P₂` in the content `c` of a
    PMB/CMB `u` read at `P₁` of a named current-frame binding has its form in `Γ'^Ω`, or `u`, `c`
    fall into a named residue (`PinnedResidue`). -/
theorem form_of_pinnedStored {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ' Ω ad) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC)
    (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) {π : Path} {x : String} {root : Value}
    {P₁ P₂ : PathElems} {u c : Value} {τ_c : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hu : Read root P₁ u) (hst : PinnedStored u c τ_c)
    (hrc : Read c P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ PinnedResidue Ω root P₁ P₂ u c := by
  by_cases hvis : root.VisibleAlong P₁
  · by_cases hs : c.StructAlong P₂
    · by_cases hτ : τ_c.HiddenFree Ω
      · have hf : HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨
            MirrorResidue τ_c (PathElems.toBCS P₂) := by
          rcases hst with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ | ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩
          · exact form_of_pmb_content_visible hwf hE hX hb hcur hu hvis hrc hs hτ
          · exact form_of_cmb_content_visible hwf hE hX hb hcur hu hvis hrc hs hτ
        rcases hf with hf | hres
        · exact .inl hf
        · exact .inr ⟨τ_c, hst, .inr (.inr (.inr ⟨hvis, hs, hτ, hres⟩))⟩
      · exact .inr ⟨τ_c, hst, .inr (.inr (.inl ⟨hvis, hs, hτ⟩))⟩
    · exact .inr ⟨τ_c, hst, .inr (.inl ⟨hvis, hs⟩)⟩
  · exact .inr ⟨τ_c, hst, .inl hvis⟩

/-- **A subject entering a PMB/CMB content** (`Env.EntersPinnedContent`: `π.projs = P₁ ++ e :: P₂`,
    a PMB/CMB `u` read at `P₁`), at a named current-frame binding: its form in `Γ'^Ω`, or a named
    residue for `u` and its content `c`, read by `e`. No L7.2 and no premise on `α₀`. -/
theorem form_pinnedContent {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ' Ω ad) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC)
    (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hp : Ω.EntersPinnedContent π) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨
      ∃ P₁ e P₂ u c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
        Read c P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ PinnedResidue Ω root P₁ P₂ u c := by
  obtain ⟨b₀, root₀, P₁, e, P₂, u, hb₀, hπ, hu, hpc⟩ := hp
  rw [hb] at hb₀
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
  obtain ⟨b, root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [hπ] at hrd
  obtain ⟨u', hu', hrest⟩ := Read.split hrd
  obtain rfl := Read.det hu hu'
  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
  have hst : ∃ τ_c, PinnedStored u c τ_c := by
    rcases hpc with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, τ_c, v, rfl⟩ |
        ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, τ_c, v, rfl⟩
    · cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨τ_c, .inl ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩⟩
      | _ => simp [Value.childAt] at hc
    · cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨τ_c, .inr ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩⟩
      | _ => simp [Value.childAt] at hc
  obtain ⟨τ_c, hst⟩ := hst
  rcases form_of_pinnedStored hwf hE hX hb hcur hu hst hrc with hf | hres
  · exact .inl hf
  · exact .inr ⟨P₁, e, P₂, u, c, hπ, hu, hrc, hres⟩

/-- **The form at a status-changing step, under L7.2** (R27.25 §1). In a state `Ω` well formed in
    `Γ'`, with L7.2 and `var_frozen`, and `Ω.toBC` endable in `Γ'`, a dead plain mutable borrow at a
    named current-frame binding, with `α₀ ∈ hidden(Ω) \ prot(Γ', Ω)` and not IFHC, has its form in
    `Γ'^Ω`, except when its PMB/CMB blocker (read at `P₁`, content `c`) falls into a named residue
    (`PinnedResidue`). L7.2 holds at the post-Fold state and after an End's exit pins, not in the
    middle of an End (`Env.HiddenPinned2Pending`); there, use `form_pinnedContent`. -/
theorem form_atStep_hiddenUnprot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' Γ_v : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ' Ω ad) (h72 : Env.HiddenPinned2 Γ' Ω)
    (hvf : Env.VarPayloadsFrozen Γ_v Ω) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC)
    (hX : ∀ z ∈ Ω.hidden, z ∉ Γ'.live) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ' Ω) (hnifhc : ¬ Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨
      ∃ P₁ e P₂ u c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
        Read c P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ PinnedResidue Ω root P₁ P₂ u c := by
  rcases Env.hiddenUnprot_blocked hwf h72 hb hr hh with hif | ⟨P₁, e, P₂, u, c, hπ, hu, -, hrc, hsh⟩
  · exact absurd hif hnifhc
  have hu' : EnvRead Ω ⟨π.pos, P₁⟩ u := EnvRead.iff_bindings.mpr ⟨_, root, hb, hu⟩
  rcases hsh with ⟨τ, rfl⟩ | ⟨ℓ', α₀', β, τ'_p_0, τ'_p, τ_c, rfl⟩ |
      ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, τ_c, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
      ⟨α₀', α', τ_f, τs, rfl⟩ | ⟨ℓ', α₀', α', τ'_p, vis, β₀, β, τ_f, τs, rfl⟩ |
      ⟨αd, τd_p_0, τd_p, τd_c_0, τd_c, rfl⟩ | ⟨αd, τd₀, τd, rfl⟩
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu' (.inl ⟨c, τ, rfl⟩) hr)
  · rcases form_of_pinnedStored hwf hE hX hb hcur hu (.inl ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩) hrc
      with hf | hres
    · exact .inl hf
    · exact .inr ⟨P₁, e, P₂, _, c, hπ, hu, hrc, hres⟩
  · rcases form_of_pinnedStored hwf hE hX hb hcur hu
      (.inr ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, rfl⟩) hrc with hf | hres
    · exact .inl hf
    · exact .inr ⟨P₁, e, P₂, _, c, hπ, hu, hrc, hres⟩
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inl ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, c, rfl⟩)))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inl ⟨α₀', α', c, τ_f, τs, rfl⟩)) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inl ⟨ℓ', α₀', α', τ'_p, c, vis, β₀, β, τ_f, τs, rfl⟩))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inl ⟨αd, τd_p_0, τd_p, τd_c_0, τd_c, c, rfl⟩))))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inr ⟨αd, τd₀, τd, c, rfl⟩))))) hr)

/-- **S1: a hiding Fold of `γ⃗`** (R27.25 §1, row S1). At the post-Fold state `Ω`, well formed with
    `hidden_wf`, L7.2 and `var_frozen` in the post-Fold context `kill(Γ, γ⃗)` (as the Fold
    preservation establishes L7.2, `Sim/Reorg/Fold.lean`), and with `Ω.toBC` endable in
    `kill(Γ, γ⃗)`, a subject whose `α₀` the Fold made hidden and unprotected has its form in
    `kill(Γ, γ⃗)^Ω`, up to the residues of `PinnedResidue`. The endability premise is the
    consumer's obligation: the Fold's BC premise is stated on the pre-Fold view in `Γ`. -/
theorem form_S1_fold {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_v : LftCtx} {γs : List Lifetime}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ (Γ.kill γs.toFinset) Ω ad)
    (hhw : Env.HiddenWf (Γ.kill γs.toFinset) Ω)
    (h72 : Env.HiddenPinned2 (Γ.kill γs.toFinset) Ω) (hvf : Env.VarPayloadsFrozen Γ_v Ω)
    (hE : BC.Env.Endable D Δ.toBC (Γ.kill γs.toFinset) Ω.toBC) {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.kill γs.toFinset) Ω)
    (hnifhc : ¬ Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω) ∅ w τ_p ∨
      ∃ P₁ e P₂ u c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
        Read c P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ PinnedResidue Ω root P₁ P₂ u c :=
  form_atStep_hiddenUnprot hwf h72 hvf hE hhw.not_live hb hcur hr hh hnifhc

/-- **S2, S3, S4: an End of `Α`** (R27.25 §1, rows S2–S4), placement-based. In a state `Ω'` of the
    End well formed in `kill(Γ, Α)` (`Env.ReorgInvariant.wellFormed`), with `hidden_wf_end(Γ, Α, Ω')`
    (`Env.ReorgInvariant.hiddenWf`) and `Ω'.toBC` endable in `kill(Γ, Α)`, a dead plain subject
    entering the content of a PMB/CMB `u` (`Env.EntersPinnedContent`) has its form in `kill(Γ, Α)^Ω'`, or a named residue. This
    covers the loss of protection (S2), a borrow made dead inside a PMB/CMB content (S3:
    ReorgEnd-MutableBorrow-Keep and the other ReorgEnd writes) and a give-back landing in a PMB/CMB
    content (S4: PMB-Kill, CMB-End, a promise shrunk by `subtyped_val_sequence` included). Nothing
    is assumed on the status of the subject before the step (live or dead in `v_c`), nor L7.2.

    The endability premise is the consumer's obligation: BC's `endable(kill(Γ, Α), ·)` holds of
    BC's post-End environment (`BC.Endable.endLifetimes`), while `Env.ReorgInvariant` carries only
    `Env.EndableOrNoHard` in the middle of the phase. A landing under a `⊥`/VML/`RL(false)`/CRL
    reads its form from that blocker (`Env.wfForgettableDeadForm`). -/
theorem form_postEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω' ad)
    (hhw : Env.HiddenWfEnd Γ Alpha Ω') (hE : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω'.toBC)
    {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω'.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω'.OutsideCurFrame π)
    (hp : Ω'.EntersPinnedContent π) (hr : EnvRead Ω' π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) Ω') ∅ w τ_p ∨
      ∃ P₁ e P₂ u c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
        Read c P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ PinnedResidue Ω' root P₁ P₂ u c :=
  form_pinnedContent hwf hE (hhw.not_live_killSet Alpha) hb hcur hp hr

/-! ### R-IMG-NEST and R-IMG-PATH: composing the mirrors (round 8)

`reports/bc3-hcs-design-v17.md` R27.27 §5 (round 8, w3). `PinnedResidue` gives up on the PMB/CMB
`u` that the subject enters as soon as `u` is not BC-visible (R-IMG-NEST) or the subject's path in
its content is not structural (R-IMG-PATH). Here the subject is followed from the root instead:
* along the BC-visible prefix of its path, BC's `endable` reaches the first non-visible node `n`
  (`endable_of_visible`); a `⊥`/VML/`RL(false)`/CRL `n` gives the form by its WF `Forgettable`
  (`Env.wfForgettableDeadForm`), a PMB/CMB `n` hands its endable stored type `τ_c` to the content;
* inside a content `c` tied to an endable, hidden-free BC type `T` (`c.toBC ≤ T`), along the
  structural prefix of the rest of the path: if the rest is structural, the mirror
  (`DeadFormsImage.form_of_tie`); at a `⊥`/VML/`RL(false)`/CRL node, its WF `Forgettable`; at a
  nested PMB/CMB `n'`, `T` reads a mutable-borrow type `&β mut (P | C)` at that position
  (`BC.SubtypeTF.structPath_inv`), the subtyping gives `τ'_c ≤ C` for the stored type `τ'_c` of
  `n'`, so the content of `n'` is tied to the endable `C`, and the mirror is composed; at any
  other path node, the tie of its BC view is inverted (`BC.SubtypeInvNodes.nodeInv`) and the
  mirror is composed through the child it ties (`node_tie`, round 25).
What is left is stated by `ChainResidue` and `NestResidueG`. -/

/-- The child of a PMB/CMB is its content. -/
theorem pinnedStored_childAt {u c c' : Value} {τ_c : BC.Ty} {e : PathElem}
    (h : PinnedStored u c τ_c) (hc : u.childAt e = some c') : c' = c := by
  rcases h with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ | ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩
  · cases e with
    | deref =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc.symm
    | _ => simp [Value.childAt] at hc
  · cases e with
    | cycle =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact hc.symm
    | _ => simp [Value.childAt] at hc

/-- A path entering the content of a PMB/CMB is not BC-visible. -/
theorem not_visible_of_pinnedStored {root u c : Value} {τ_c : BC.Ty} {P₁ P₂ : PathElems}
    {e : PathElem} (hu : Read root P₁ u) (hst : PinnedStored u c τ_c) :
    ¬ root.VisibleAlong (P₁ ++ e :: P₂) := by
  intro hv
  obtain ⟨-, hv'⟩ := (Read.visibleAlong_append hu (e :: P₂)).mp hv
  obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hv'
  rcases hst with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩ | ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩
  · simp [Value.visibleChildAt] at hc'
  · simp [Value.visibleChildAt] at hc'

/-- **`form_pinnedContent` with the mirrors composed** (R-IMG-NEST, R-IMG-PATH, round 8): a subject
    entering a PMB/CMB content at a named current-frame binding, its path entering no type-variable
    payload, has its form in `Γ'^Ω`, or falls into a `NestResidueG`. This replaces `PinnedResidue`
    (which gives up at the PMB/CMB that the subject enters) by the residue of the walk from the
    root. -/
theorem form_pinnedContent_nestedG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hle : BC.Ctx.Le Γ Γ')
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∈ Γ'.live)
    {ko : Bool} (hall : ko = false → Env.AllValidLifetimes Γ Ω)
    (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC) {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hnv : ∀ e ∈ π.projs, e ≠ .var) (hp : Ω.EntersPinnedContent π)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ NestResidueG D Δ.toBC (Env.hctx Γ' Ω) ko Ω root π.projs := by
  obtain ⟨b₀, root₀, P₁, e, P₂, u, hb₀, hπ, hu, hpc⟩ := hp
  rw [hb] at hb₀
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
  obtain ⟨b, root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hnvis : ¬ root.VisibleAlong π.projs := by
    rw [hπ]
    rcases hpc with ⟨ℓ', α₀', β, τ'_p_0, τ'_p, τ_c, v, rfl⟩ |
        ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, τ_c, v, rfl⟩
    · exact not_visible_of_pinnedStored hu (.inl ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩)
    · exact not_visible_of_pinnedStored hu (.inr ⟨ℓ', Α_c, α, τ'_p_0, τ'_p, τ_c_0, rfl⟩)
  exact form_nestedG hwf hhw hle hup hall hE hb hcur hnv hrd hnvis

/-- **`form_atStep_hiddenUnprot` with the mirrors composed** (R-IMG-NEST, R-IMG-PATH, round 8). In
    a state `Ω` well formed in `Γ'`, with L7.2 and `var_frozen`, and `Ω.toBC` endable in `Γ'`, a
    dead plain mutable borrow at a named current-frame binding, with
    `α₀ ∈ hidden(Ω) \ prot(Γ', Ω)` and not IFHC, has its form in `Γ'^Ω`, or falls into a
    `NestResidueG`. -/
theorem form_atStep_hiddenUnprot_nestedG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ' Γ_v : LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ' Ω ad) (h72 : Env.HiddenPinned2 Γ' Ω)
    {ko : Bool} (hall : ko = false → Env.AllValidLifetimes Γ' Ω)
    (hvf : Env.VarPayloadsFrozen Γ_v Ω) (hE : BC.Env.Endable D Δ.toBC Γ' Ω.toBC)
    (hhw : Env.HiddenWf Γ' Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ' Ω) (hnifhc : ¬ Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ (Env.hctx Γ' Ω) ∅ w τ_p ∨ NestResidueG D Δ.toBC (Env.hctx Γ' Ω) ko Ω root π.projs := by
  obtain ⟨b, root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hnv := hvf.deadMB_varFree (List.mem_of_getElem? hb) hrd
  rcases Env.hiddenUnprot_blocked hwf h72 hb hr hh with hif | ⟨P₁, e, P₂, u, c, hπ, hu, -, hrc, hsh⟩
  · exact absurd hif hnifhc
  have hu' : EnvRead Ω ⟨π.pos, P₁⟩ u := EnvRead.iff_bindings.mpr ⟨_, root, hb, hu⟩
  rcases hsh with ⟨τ, rfl⟩ | ⟨ℓ', α₀', β, τ'_p_0, τ'_p, τ_c, rfl⟩ |
      ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, τ_c, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
      ⟨α₀', α', τ_f, τs, rfl⟩ | ⟨ℓ', α₀', α', τ'_p, vis, β₀, β, τ_f, τs, rfl⟩ |
      ⟨αd, τd_p_0, τd_p, τd_c_0, τd_c, rfl⟩ | ⟨αd, τd₀, τd, rfl⟩
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu' (.inl ⟨c, τ, rfl⟩) hr)
  · have hnvis : ¬ root.VisibleAlong π.projs := hπ ▸
      not_visible_of_pinnedStored hu (.inl ⟨ℓ', α₀', β, τ'_p_0, τ'_p, rfl⟩)
    exact form_nestedG hwf hhw (BC.Ctx.Le.refl _) (fun _ _ h => h) hall hE hb hcur hnv hrd hnvis
  · have hnvis : ¬ root.VisibleAlong π.projs := hπ ▸
      not_visible_of_pinnedStored hu (.inr ⟨ℓ', Α_c, α', τ'_p_0, τ'_p, τ_c_0, rfl⟩)
    exact form_nestedG hwf hhw (BC.Ctx.Le.refl _) (fun _ _ h => h) hall hE hb hcur hnv hrd hnvis
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inl ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, c, rfl⟩)))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inl ⟨α₀', α', c, τ_f, τs, rfl⟩)) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inl ⟨ℓ', α₀', α', τ'_p, c, vis, β₀, β, τ_f, τs, rfl⟩))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inl ⟨αd, τd_p_0, τd_p, τd_c_0, τd_c, c, rfl⟩))))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inr ⟨αd, τd₀, τd, c, rfl⟩))))) hr)

end BorrowCheck.LLBCA.PinnedFormSteps

end
