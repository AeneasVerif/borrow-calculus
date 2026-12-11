module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitOSVDef
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchStored

@[expose] public section

/-!
# `outer_anchor`: the anchor half of `outer_frozen` (rounds m147D, m149A)

Proposed conjunct (`reports/bc3-wD-m147.md`, Checkpoint 1.2), ported from the scratch file
`Tests/M147DOSVScratch.lean`. Nothing reads it yet (round m149A, plan item P1): the run-time End
preservation is `Core/OuterAnchExit.lean`.

`outer_frozen` stops at an activated reserved loan (`Value.initLfts` is `∅` there). The
conjunct continues it through the anchor's own fake loan:
* **OAV** (`Env.OuterAnchViews_m147D`): in a frame below the current one, a mutable borrow at a
  structural path of the given-back value of a visible activated reserved loan, at a position
  pinnable for its initial lifetime `α₀`, has `α₀` frozen in `Γ^Ω`;
* **(C1)** (`Env.OuterAnchDirectLoan_m147D`): the direct loan of such an anchor has a frozen
  initial lifetime;
* **(C2)** (`Env.OuterAnchClean_m147D`): no bare-write site at a structural position of the
  given-back value.
-/

namespace BorrowCheck.LLBCA

/- `Env.OuterAnchViews_m147D` (OAV) moved to `Sim/Environment/OuterAnchStored.lean` (round m151D). -/

/-- OAV gives OSV (the row `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`) becomes a theorem once OAV is
    a conjunct of `Env.SimInvariantCore`). -/
theorem Env.OuterAnchViews_m147D.osv {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchViews_m147D Γ Ω) (hd : ∀ a ∈ Ω.hidden, a ∉ Γ.frozen) :
    Env.OuterStructViews_m146D Γ Ω := by
  intro i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin hh
  rcases h i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin
    with hf | hf
  · exact absurd hf (hd α₀ hh)
  · exact hf

/-- `hidden_wf` gives the side condition of `.osv`. -/
theorem Env.HiddenWf.hidden_not_frozen_m147D {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) :
    ∀ a ∈ Ω.hidden, a ∉ Γ.frozen := by
  intro a ha hf
  have hl : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, Finset.mem_union_right _ hf⟩
  rw [hhw.2.1] at hl
  simp at hl

/-- **Call entry**: with `hidden_pinned` 2 of the caller, the body of OAV holds in `Γ.freeze` at
    every binding (a live initial lifetime of the caller is frozen in the body; a hidden one is
    protected in the caller, i.e. frozen-reached in the body). -/
theorem Env.oav_callEntry_m147D {Γ : BC.LftCtx} {Ω : Env} (h : Env.HiddenPinned2 Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q R : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpin : Ω.PinnablePath α₀ ⟨i, Q ++ .loan :: .loan :: R⟩)
    (hl : α₀ ∈ Γ.live ∨ α₀ ∈ Ω.hidden) :
    α₀ ∈ Γ.freeze.frozen ∨ α₀ ∈ Env.frz Γ.freeze Ω := by
  have hfz : Γ.freeze.frozen = Γ.live := by
    simp only [BC.LftCtx.freeze]
    exact Finset.union_eq_left.mpr fun a ha => Γ.frozenLive ha
  rcases hl with hl | hh
  · exact .inl (hfz ▸ hl)
  · right
    have hfrz : Env.frz Γ.freeze Ω = Env.prot Γ Ω := by simp only [Env.frz, Env.prot, hfz]
    rw [hfrz]
    have hr : Read root (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hrM⟩⟩)
    exact h ⟨i, Q ++ .loan :: .loan :: R⟩ ℓ α₀ α τ_p_0 τ_p w
      (.base (by simp [Env.lookup, hget]) hr) hpin hh

/-- Membership in the frozen set of `Γ^Ω` grows with the frozen lifetimes. -/
theorem Env.frozenOrFrz_mono_m149A {Γ Γ' : BC.LftCtx} {Ω : Env} {α₀ : Lifetime}
    (h : α₀ ∈ Γ.frozen ∨ α₀ ∈ Env.frz Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) :
    α₀ ∈ Γ'.frozen ∨ α₀ ∈ Env.frz Γ' Ω := by
  rcases h with h₀ | h₀
  · exact .inl (hf h₀)
  · right
    simp only [Env.frz, Env.reach, Finset.mem_filter] at h₀ ⊢
    obtain ⟨hm, ζ, hζ, ht⟩ := h₀
    exact ⟨hm, ζ, hf hζ, ht⟩

/-- OAV is monotone in the frozen lifetimes (a nested call entry keeps it). -/
theorem Env.OuterAnchViews_m147D.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchViews_m147D Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) :
    Env.OuterAnchViews_m147D Γ' Ω := by
  intro i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin
  exact Env.frozenOrFrz_mono_m149A
    (h i x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hi hget hvis hrK hR hrM hpin) hf

/-! ### The per-depth carried form (the shape of `Call.Env.OuterFrz`) -/

/-- `Q_k^F` for the anchor positions: OAV read at the frames below the current one of
    `Env.outFrames^[k] Ω`, against a tracked set `F` (to be added to `Call.Env.OuterFrz F k Ω`,
    the predicate of the field `frz : Env.FrzCarry L Ω Ω'` of `Call.Env.KillCarry`; at the return
    `F` is the caller's frozen set, as for `outer_frozen`). -/
def Env.OuterAnchFrz_m147D (F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (Q R : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (BC.Binder.named x, root) ∈ (Env.outFrames^[k + 1] Ω).bindings →
    root.VisibleAlong Q →
    Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ F ∪ Ω.reach F

/-! ### The companions -/

/-- (C1) The direct loan of a visible outer anchor has a frozen initial lifetime (without it a
    give-back writes the anchor's own fake loan and the whole given-back value is new). -/
def Env.OuterAnchDirectLoan_m147D (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (vis : Bool) (ℓ : LoanId)
    (α₀ α_l : Lifetime) (τ : BC.Ty) (τs : List BC.Ty),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.VisibleAlong Q →
    Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.mutLoan vis ℓ α₀ α_l τ τs)) →
    (α₀ ∈ Γ.frozen ∨ α₀ ∈ Env.frz Γ Ω)

/-- (C1) is monotone in the frozen lifetimes. -/
theorem Env.OuterAnchDirectLoan_m147D.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchDirectLoan_m147D Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) :
    Env.OuterAnchDirectLoan_m147D Γ' Ω := by
  intro i x root Q a τ_p₁ τ_c₁ β τ_f vis ℓ α₀ α_l τ τs hi hget hvis hrK
  exact Env.frozenOrFrz_mono_m149A
    (h i x root Q a τ_p₁ τ_c₁ β τ_f vis ℓ α₀ α_l τ τs hi hget hvis hrK) hf

/-- The nodes at which a rule of `DirectReorgEnd` writes a bare value or a bare mutable borrow:
    a hidden mutable / reserved / cyclic loan (`mutBorrowKill`, `pinnedMutBorrowKill`,
    `cyclicMutBorrow`, `cyclicResBorrowMutReturn` write `v_f` unwrapped; a hidden reserved loan
    is activated into a hidden mutable loan), a cyclic reserved borrow (`cyclicResBorrow` writes
    `mutBorrow ℓ β₀ … v_p`), a reserved borrow that is no longer reserved (`resBorrowActivate`
    writes `mutBorrow ℓ β₀ … v_p` without the activated wrapper). -/
def Value.BareWriteSite_m147D : Value → Prop
  | .mutLoan false .. => True
  | .cyclicMutLoan false .. => True
  | .resLoan _ _ _ _ _ _ false .. => True
  | .cyclicResLoan false .. => True
  | .cyclicResBorrow .. => True
  | .resBorrow false .. => True
  | _ => False

/-- (C2) No bare-write site at a structural position of the given-back value of a visible outer
    anchor. At a state with valid lifetimes: hidden loans are dead (`Value.WellFormed`), a
    reserved borrow has `res = true` (`res_true_of_live_m147D`), a cycle entry is inside its cyclic
    loan (`closed_cycles`), which is not a structural node. -/
def Env.OuterAnchClean_m147D (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q R : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v n : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.VisibleAlong Q →
    Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
    v.StructAlong R → Read v R n → ¬ n.BareWriteSite_m147D

/-- **The proposed conjunct** `outer_anchor(Γ, Ω)`: OAV with its two companions. -/
structure Env.OuterAnch_m147D (Γ : BC.LftCtx) (Ω : Env) : Prop where
  mb : Env.OuterAnchViews_m147D Γ Ω
  direct : Env.OuterAnchDirectLoan_m147D Γ Ω
  clean : Env.OuterAnchClean_m147D Ω

/-- `outer_anchor` is monotone in the frozen lifetimes. -/
theorem Env.OuterAnch_m147D.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnch_m147D Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) : Env.OuterAnch_m147D Γ' Ω :=
  ⟨h.mb.mono hf, h.direct.mono hf, h.clean⟩

/-- An activated reserved borrow is not a structural node: what `ReservedBorrow-Activate` writes
    for a reserved borrow with `res = true` continues no structural path. -/
theorem structAlong_arb_m147D (α β : Option Lifetime) (τ_p τ_f : BC.Ty) (v_b : Value)
    (e : PathElem) (P : PathElems) :
    ¬ (Value.activatedResBorrow α τ_p β τ_f v_b).StructAlong (e :: P) := by
  simp [Value.StructAlong]

/-- A fake loan is not a structural node either (what a give-back at a visible loan writes). -/
theorem structAlong_fml_m147D (γ : Option Lifetime) (v : Value) (e : PathElem) (P : PathElems) :
    ¬ (Value.fakeMutLoan γ v).StructAlong (e :: P) := by
  simp [Value.StructAlong]

/-- **No transient**: a well-formed reserved borrow whose stored lifetimes are valid has
    `res = true` (`res = false` asks a dead reservation lifetime). `DirectReorgEnd` never writes
    the flag, so inside an End phase started from such a state every reserved borrow at a
    position the phase did not write has `res = true`. -/
theorem res_true_of_live_m147D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {allowDead res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty}
    (hwf : (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).WellFormed D Δ Γ Α allowDead)
    (hval : (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).AllValidLifetimes Γ) :
    res = true := by
  cases res with
  | true => rfl
  | false =>
      exfalso
      unfold Value.WellFormed at hwf
      unfold Value.AllValidLifetimes at hval
      have hd : BC.LftDead Γ (some α) := hwf.2.2.2.1 rfl
      have hl : BC.LftLive Γ α := hval.2.1
      cases hd with
      | dead he hn =>
          cases he
          exact hn hl
      | emptyDead he => cases he

/-! ### The corrected companion (C1′) (round m148I, `reports/bc3-wI-m148.md`)

(C1) speaks about a direct child `.mutLoan` only, and `Env.OuterAnch_m147D` is not kept by one
`DirectReorgEnd` step (`outerAnch_not_step_unit_m148I`, rule `virtualMutLoan`, in
`Tests/M148IAnchScratch.lean`). The corrected conjunct restates (C1) on every loan-like direct
child. Ported verbatim. -/

/- `Value.AnchChildOk_m148I` and `Env.OuterAnchChild_m148I` ((C1′)) moved to
   `Sim/Environment/OuterAnchStored.lean` (round m151D). -/

/-- **The corrected conjunct** `outer_anchor(Γ, Ω)`. `clean` is kept a separate component: m148
    finds it derivable at rest (`bareWriteSite_cycleEntry_m148I` + `closed_cycles`). -/
structure Env.OuterAnch_m148I (Γ : BC.LftCtx) (Ω : Env) : Prop where
  mb : Env.OuterAnchViews_m147D Γ Ω
  child : Env.OuterAnchChild_m148I Γ Ω
  clean : Env.OuterAnchClean_m147D Ω

/-- The corrected conjunct gives m147's. -/
theorem Env.OuterAnch_m148I.toM147 {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterAnch_m148I Γ Ω) :
    Env.OuterAnch_m147D Γ Ω where
  mb := h.mb
  direct := fun i x root Q a τ_p₁ τ_c₁ β τ_f vis ℓ α₀ α_l τ τs hi hget hvis hr =>
    h.child i x root Q a τ_p₁ τ_c₁ β τ_f (.mutLoan vis ℓ α₀ α_l τ τs) hi hget hvis hr
  clean := h.clean

/-- The per-depth carried form of (C1′) (the shape of `Call.Env.OuterFrz`, next to
    `Env.OuterAnchFrz_m147D`). -/
def Env.OuterAnchChildFrz_m148I (F : Finset Lifetime) (k : Nat) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (Q : PathElems) (a : Option Lifetime)
    (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    (BC.Binder.named x, root) ∈ (Env.outFrames^[k + 1] Ω).bindings →
    root.VisibleAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
    c.AnchChildOk_m148I (fun α₀ => α₀ ∈ F ∪ Ω.reach F)

/-- (C1′) is monotone in the frozen lifetimes. -/
theorem Env.OuterAnchChild_m148I.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchChild_m148I Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) :
    Env.OuterAnchChild_m148I Γ' Ω := by
  intro i x root Q a τ_p₁ τ_c₁ β τ_f c hi hget hvis hr
  have h₀ := h i x root Q a τ_p₁ τ_c₁ β τ_f c hi hget hvis hr
  cases c with
  | mutLoan | virtualMutLoan | resLoan | cyclicResLoan =>
      exact Env.frozenOrFrz_mono_m149A h₀ hf
  | cyclicMutLoan => exact h₀
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan
  | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt
  | variants | fnPtr | ifThenElse | bot | deadMutBorrow | deadShrBorrow => trivial

/-- The corrected conjunct is monotone in the frozen lifetimes. -/
theorem Env.OuterAnch_m148I.mono {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnch_m148I Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) : Env.OuterAnch_m148I Γ' Ω :=
  ⟨h.mb.mono hf, h.child.mono hf, h.clean⟩

end BorrowCheck.LLBCA

end
