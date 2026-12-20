module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkStepQ183

/-!
# F‴ₕ along the post-phase walk (round m307A, END-FVH-W)

Round 1 (END-FVH-W) of the plan of `reports/bc3-wI-m303.md`: `fks_view_hid`
(`Env.FksViewHidUnprot_m112D`, F‴ₕ) is carried by every step of the post-phase walk
(`Env.PostWalkStep`), hence from the walk's start to its exit
(`Env.FksViewHidUnprot_m112D.postWalk_m303I`). Not wired yet (round END-FVH-WIRE).

An F‴ₕ subject (`α₀` hidden and not protected) is an FKS subject (`Env.FksSubject`, first
disjunct, position-free), and the walk's crossing fact is given at every FKS subject (the third
disjunct of `Env.WalkGate`). So the proofs of the pre-wrap `frozen_kill_steps` carry
(`Env.FrozenKillStepsPreWrap.wrapAt` / `.vmlAt` / `.chainAt`) carry F‴ₕ verbatim, the kill-step
being read at the view (`BC.Ctx.Le.kill_self` at `some a` instead of `some α₀`):

* the twins `Env.FksViewHidUnprot_m112D.wrapAt_m303I` (a `⊥` leaf in a field of the anchor),
  `.vmlAt_m303I` (a VML leaf there) and `.chainAt_m303I` (any rewrite of the anchor whose mutable
  borrows correspond, `Value.MbCorr`);
* per step kind: `Env.PostWalkStepB.fvh_m307A` (wrapAt), `Env.PostWalkStepV.fvh_m307A` (vmlAt),
  the chain, de-reservation and ARL kinds (`Env.PostWalkStepC/R/A.fvh_m307A`) and ARL-LIFT
  (`Env.PostWalkStepAL_m140D.fvh_m307A`) through `Env.FksViewHidUnprot_m112D.fieldAt_m307A`
  (`chainAt_m303I` at a field of the anchor with `Value.MbCorr.raiseField`), the gated
  DEAD-RIGHT-F step (`Env.PostWalkStepDRG.fvh_m307A`) through its anchor rewrite
  (`Env.PostWalkStepDRG.anchor_m191A`) and `.anchorAt_m307A`;
* the dispatch: `Env.PostWalkStepW.fvh_m307A` (by `Env.PostWalkStepW.kinds`),
  `Env.FksViewHidUnprot_m112D.postWalkStep_m303I`, `.postWalk_m303I`.

The hidden lifetimes and anchor pairs are kept by every step (`Env.PostWalkStep.carry`), so
`Env.hctx` and the protected set too.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

section WalkFvh307

variable {Δ : TyVarCtx}

/-! ### The three twins of the pre-wrap `frozen_kill_steps` carry -/

/-- **The walk twin of `Env.FrozenKillStepsPreWrap.wrapAt` for F‴ₕ** (a `⊥` leaf; port of the
    kernel-checked scratch lemma of round m303I): an F‴ₕ subject of the target is an FKS subject of
    the source (hidden and unprotected; the hidden lifetimes and anchor pairs are kept), so the
    step's crossing transfer, given at every `Env.FksSubject`, carries its kill-step at the view
    (`kill_self` at `some a` instead of `some α₀`). -/
theorem Env.FksViewHidUnprot_m112D.wrapAt_m303I {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {c f' : Value} {τ_b : BC.Ty} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → Write w P₂ (.bot (some c) τ_b) w' →
      ((Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀) ∨
        (∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ a)) →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hk hr hw hrc hwP
  intro q ℓ α₀ a τ_p_0 τ_p w' hx hnv hne hnp
  rw [hK]
  rcases Call.EnvWrite.insertBot_back hrπ hwπ hx with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne', w, hx₀, hcase⟩
  · have hnv₀ : ¬ Ω.VisiblePath ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') := by
      have h₀ := Call.Env.not_visiblePath_field hr k (P ++ T')
      change ¬ Ω.VisiblePath ⟨p, (Q ++ .field k :: P) ++ T'⟩
      rw [List.append_assoc, List.cons_append]
      exact h₀
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain _ y →
        ¬ Ω.InsideFoldedHidingChain ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') y := fun y hex hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) hIFH hi)
    exact hfv _ ℓ α₀ a τ_p_0 τ_p w' hx₀ hnv₀ hne
      (hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩))
  · have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hwπ q hne').mpr hv)
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hex hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hwπ q hne').mpr hb) hi)
    have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q a) :=
      hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩)
    have hk₀ := hfv q ℓ α₀ a τ_p_0 τ_p w hx₀ hnv₀ hne hnp₀
    rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
    · exact hk₀
    have htr : Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p := by
      rcases Call.wrapAt_crossed hk hr hπ hx₀ hwr with ⟨P₁, rfl, hP, huP⟩ | hto
      · refine hcross P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hP huP hwr ?_
        rcases hnp₀ with ⟨hh₀, hnp', hex₀⟩ | ⟨hh₀, hnp', hex₀⟩
        · exact .inl ⟨.inl (Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩), fun hI => hex₀ hI.field0_m440B⟩
        · exact .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩, fun hI => hex₀ hI.field0_m440B⟩
      · intro G _ hG
        unfold HasType at hG ⊢
        rw [hto]
        exact hG
    exact htr _ (BC.Ctx.Le.kill_self _ _) hk₀

/-- **The walk twin of `Env.FrozenKillStepsPreWrap.vmlAt` for F‴ₕ** (a VML leaf, by
    `EnvWrite.insertVml_back`): a borrow below the VML is the source's one `loan` up, with the same
    content; a crossed borrow inside the field has the crossing fact (`hcross`, at the FKS subject
    the F‴ₕ subject is), one above the folded value a content with the same BC view. -/
theorem Env.FksViewHidUnprot_m112D.vmlAt_m303I {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {N f' : Value} {ρ : Lifetime} {τ_N : BC.Ty} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P N) (hwP : Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Write w P₂ (.virtualMutLoan ρ ρ N τ_N []) w' →
      ((Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀) ∨
        (∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ a)) →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hk hr hw hrc hwP
  intro q ℓ α₀ a τ_p_0 τ_p w' hx hnv hne hnp
  rw [hK]
  rcases EnvWrite.insertVml_back hrπ hwπ hx with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne', w, hx₀, hcase⟩
  · have hnv₀ : ¬ Ω.VisiblePath ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') := by
      have h₀ := Call.Env.not_visiblePath_field hr k (P ++ T')
      change ¬ Ω.VisiblePath ⟨p, (Q ++ .field k :: P) ++ T'⟩
      rw [List.append_assoc, List.cons_append]
      exact h₀
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain _ y →
        ¬ Ω.InsideFoldedHidingChain ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') y := fun y hex hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) hIFH hi)
    exact hfv _ ℓ α₀ a τ_p_0 τ_p w' hx₀ hnv₀ hne
      (hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩))
  · have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hwπ q hne').mpr hv)
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hex hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hwπ q hne').mpr hb) hi)
    have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q a) :=
      hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩)
    have hk₀ := hfv q ℓ α₀ a τ_p_0 τ_p w hx₀ hnv₀ hne hnp₀
    rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
    · exact hk₀
    have htr : Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p := by
      rcases Call.wrapAt_crossed hk hr hπ hx₀ hwr with ⟨P₁, rfl, hP, huP⟩ | hto
      · refine hcross P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hP huP hwr ?_
        rcases hnp₀ with ⟨hh₀, hnp', hex₀⟩ | ⟨hh₀, hnp', hex₀⟩
        · exact .inl ⟨.inl (Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩), fun hI => hex₀ hI.field0_m440B⟩
        · exact .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩, fun hI => hex₀ hI.field0_m440B⟩
      · intro G _ hG
        unfold HasType at hG ⊢
        rw [hto]
        exact hG
    exact htr _ (BC.Ctx.Le.kill_self _ _) hk₀

/-- **The chain twin for F‴ₕ** (`Env.FrozenKillStepsPreWrap.chainAt` at the view; port of the
    kernel-checked scratch lemma of round m303I): any rewrite of the folded value read at
    `⟨p, Q⟩` keeping its BC view whose mutable borrows correspond (`Value.MbCorr`). -/
theorem Env.FksViewHidUnprot_m112D.chainAt_m303I {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {K' : Value} (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ)) (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω')
    (hto : K'.toBC = (Value.adt T n false h τs vs ηs ζ φ).toBC)
    (hcorr : Value.MbCorr (.adt T n false h τs vs ηs ζ φ) K' P)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read (.adt T n false h τs vs ηs ζ φ) P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read K' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ((Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀) ∨
        (∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ a)) →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  intro q ℓ α₀ a τ_p_0 τ_p w' hx hnv hne hnp
  rw [hK]
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne', old, hold, hwo⟩
  · have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p, Q⟩ : Path) ++ (e :: S) :=
      fun e S hq => hd.1 (by subst hq; exact ⟨rfl, List.prefix_append _ _⟩)
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hex hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    exact hfv q ℓ α₀ a τ_p_0 τ_p w' hrE hnv₀ hne
      (hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩))
  · obtain ⟨S₀, w, hr₀, hf₀, hcase⟩ := hcorr S ℓ α₀ (some a) τ_p_0 τ_p w' hS
    have hx₀ : EnvRead Ω ((⟨p, Q⟩ : Path) ++ S₀) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
      EnvRead.append hr hr₀
    have hnv₀ : ¬ Ω.VisiblePath ((⟨p, Q⟩ : Path) ++ S₀) := by
      cases S₀ with
      | nil => cases Read.det hr₀ (.base rfl rfl)
      | cons e T₀ =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr₀
          cases e with
          | field j => exact Call.Env.not_visiblePath_field hr j T₀
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
    have hIFH : ∀ β, Ω.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S₀) β →
        Ω'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) β := by
      intro β hi
      rcases hi.append_cases hr with hi' | ⟨a', e, S₁, r, hS₀, hra, Tau, n', αs', τs', υs', ηs',
          ζ', φ', rfl, hβ⟩
      · exact ((EnvWrite.insideFoldedHiding_iff hw _
          (Path.ne_append_cons_self_pwc _)).mpr hi').append S
      · obtain ⟨a'', e', S'', _, _, _, _, _, hS', hr'⟩ :=
          hf₀ a' e S₁ _ _ _ _ _ _ _ _ hS₀ hra
        rw [hS']
        exact Env.InsideFoldedHiding.of_read hw.read_written hr'
          ⟨_, _, _, _, _, _, _, _, rfl, hβ⟩
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) y →
        ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) y := fun y hex hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) hIFH hi)
    have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) a) :=
      hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩)
    have hk₀ := hfv _ ℓ α₀ a τ_p_0 τ_p w hx₀ hnv₀ hne hnp₀
    rcases hcase with rfl | ⟨rfl, P₂, hP⟩
    · exact hk₀
    · refine hcross S₀ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hP hr₀ hS ?_ _ (BC.Ctx.Le.kill_self _ _) hk₀
      rcases hnp₀ with ⟨hh₀, hnp', hex₀⟩ | ⟨hh₀, hnp', hex₀⟩
      · exact .inl ⟨.inl (Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩),
          fun hI => hex₀ (hI.field0_read_m440B hx₀)⟩
      · exact .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩,
          fun hI => hex₀ (hI.field0_read_m440B hx₀)⟩
  · obtain ⟨w, rfl, hto'⟩ := Env.contentAbove_toBC hr hto hπ hne' hold hwo
    have hq := Path.not_below_of_prefix_pwc hπ
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hex hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    have ht := hfv q ℓ α₀ a τ_p_0 τ_p w hold hnv₀ hne
      (hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩))
    unfold HasType at ht ⊢
    rw [hto']
    exact ht

/-- **F‴ₕ across the rewrite of a node without visible children** (`chainAt_m303I` for any such
    anchor). -/
theorem Env.FksViewHidUnprot_m112D.chainAtG_m428B {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {K K' : Value} (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hr : EnvRead Ω ⟨p, Q⟩ K) (hKv : ∀ e, K.visibleChildAt e = none)
    (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω') (hto : K'.toBC = K.toBC) (hcorr : Value.MbCorr K K' P)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read K P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read K' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ((Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀) ∨
        (∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ a)) →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  intro q ℓ α₀ a τ_p_0 τ_p w' hx hnv hne hnp
  rw [hK]
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne', old, hold, hwo⟩
  · have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p, Q⟩ : Path) ++ (e :: S) :=
      fun e S hq => hd.1 (by subst hq; exact ⟨rfl, List.prefix_append _ _⟩)
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hex hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    exact hfv q ℓ α₀ a τ_p_0 τ_p w' hrE hnv₀ hne
      (hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩))
  · obtain ⟨S₀, w, hr₀, hf₀, hcase⟩ := hcorr S ℓ α₀ (some a) τ_p_0 τ_p w' hS
    have hx₀ : EnvRead Ω ((⟨p, Q⟩ : Path) ++ S₀) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
      EnvRead.append hr hr₀
    have hnv₀ : ¬ Ω.VisiblePath ((⟨p, Q⟩ : Path) ++ S₀) := by
      cases S₀ with
      | nil =>
          obtain rfl := Read.det hr₀ (.base rfl rfl)
          have h := hKv .deref
          simp [Value.visibleChildAt] at h
      | cons e T₀ => exact Env.not_visiblePath_below_m428B hr hKv e T₀
    have hIFH : ∀ β, Ω.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S₀) β →
        Ω'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) β := by
      intro β hi
      rcases hi.append_cases hr with hi' | ⟨a', e, S₁, r, hS₀, hra, Tau, n', αs', τs', υs', ηs',
          ζ', φ', rfl, hβ⟩
      · exact ((EnvWrite.insideFoldedHiding_iff hw _
          (Path.ne_append_cons_self_pwc _)).mpr hi').append S
      · obtain ⟨a'', e', S'', _, _, _, _, _, hS', hr'⟩ :=
          hf₀ a' e S₁ _ _ _ _ _ _ _ _ hS₀ hra
        rw [hS']
        exact Env.InsideFoldedHiding.of_read hw.read_written hr'
          ⟨_, _, _, _, _, _, _, _, rfl, hβ⟩
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) y →
        ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) y := fun y hex hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) hIFH hi)
    have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) a) :=
      hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩)
    have hk₀ := hfv _ ℓ α₀ a τ_p_0 τ_p w hx₀ hnv₀ hne hnp₀
    rcases hcase with rfl | ⟨rfl, P₂, hP⟩
    · exact hk₀
    · refine hcross S₀ P₂ ℓ α₀ (some a) τ_p_0 τ_p w w' hP hr₀ hS ?_ _ (BC.Ctx.Le.kill_self _ _) hk₀
      rcases hnp₀ with ⟨hh₀, hnp', hex₀⟩ | ⟨hh₀, hnp', hex₀⟩
      · exact .inl ⟨.inl (Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩),
          fun hI => hex₀ (hI.field0_read_m440B hx₀)⟩
      · exact .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨hh₀, hnp'⟩,
          fun hI => hex₀ (hI.field0_read_m440B hx₀)⟩
  · obtain ⟨w, rfl, hto'⟩ := Env.contentAbove_toBC hr hto hπ hne' hold hwo
    have hq := Path.not_below_of_prefix_pwc hπ
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hex hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    have ht := hfv q ℓ α₀ a τ_p_0 τ_p w hold hnv₀ hne
      (hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩))
    unfold HasType at ht ⊢
    rw [hto']
    exact ht

/-! ### The anchor rewrite of a walk step -/

/-- The BC view of a folded ADT does not read its fields. -/
theorem Value.toBC_adtFolded_m307A {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    (Value.adt T n false hd τs vs' ηs ζ φ).toBC = (Value.adt T n false hd τs vs ηs ζ φ).toBC := by
  cases hd with
  | none => simp [Value.toBC]
  | some p =>
      obtain ⟨αs, θ₀⟩ := p
      simp [Value.toBC]

/-- **F‴ₕ across the rewrite of a walk anchor** (`chainAt_m303I` at the fold anchor `⟨i, Q⟩` of a
    named binding): the anchor `K ↦ K'` keeps its header (so its BC view), its mutable borrows
    correspond (`hmc`), and the crossed borrows selected by the walk gate carry the crossing fact
    (`hcr`; an F‴ₕ subject is an FKS subject, the gate's third disjunct). -/
theorem Env.FksViewHidUnprot_m112D.anchorAt_m307A {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q Pf : PathElems} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd τs vs' ηs ζ φ) out)
    (hmc : Value.MbCorr (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf)
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf)
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false hd τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  exact hfv.chainAt_m303I hrE hwE Value.toBC_adtFolded_m307A hmc
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])) hh ha
    (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS =>
      hcr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂
        (hS.elim (fun h1 => .inr (.inr (.inl h1)))
          fun h2 => .inr (.inr (.inr (.inr (.inr h2))))))

/-- **F‴ₕ across the rewrite of the field `k` of a walk anchor along `Pw`** (the common part of
    kinds (C), (R), (A) and ARL-LIFT): `anchorAt_m307A` with the correspondence of the field
    raised to the anchor (`Value.MbCorr.raiseField`). -/
theorem Env.FksViewHidUnprot_m112D.fieldAt_m307A {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {Pw : PathElems} {f' : Value}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: Pw))
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hmc : Value.MbCorr vs[k] f' Pw)
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) :=
  hfv.anchorAt_m307A hget hrK hwK (Value.MbCorr.raiseField hk hmc) hcr hh ha

/-! ### Per step kind -/

/-- **F‴ₕ across a `⊥` leaf in a field of the anchor** (kind (B); `wrapAt_m303I`). -/
theorem Env.PostWalkStepB.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepB D Δ Γ Tr Ω Ω') (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hcr, hget,
    -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have htr := hcr.leaf hwP
  exact hfv.wrapAt_m303I hk hrE hwE hrc hwP
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])) hh ha
    (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hS =>
      htr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂
        (hS.elim (fun h1 => .inr (.inr (.inl h1)))
          fun h2 => .inr (.inr (.inr (.inr (.inr h2))))))

/-- **F‴ₕ across a VML leaf in a field of the anchor** (kind (V); `vmlAt_m303I`). -/
theorem Env.PostWalkStepV.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepV D Δ Γ Tr Ω Ω') (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, ρ, τ_N, f', hcr, hget,
    -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have htr := hcr.leaf hwP
  exact hfv.vmlAt_m303I hk hrE hwE hrN hwP
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])) hh ha
    (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂ hS =>
      htr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe h₁ h₂
        (hS.elim (fun h1 => .inr (.inr (.inl h1)))
          fun h2 => .inr (.inr (.inr (.inr (.inr h2))))))

/-- **F‴ₕ across a chain** (kind (C); `fieldAt_m307A` with the raise's correspondence,
    `Value.RaiseWrap.mbCorr`, written at the loan-spine path `R` of the field). -/
theorem Env.PostWalkStepC.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    {L : Value → PathElems → Value.WrapLeaf → Prop} (h : Env.PostWalkStepC D Δ Γ Tr Ω Ω' L)
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₁, K₁, K₁', f', c, lf,
    -, -, hcr, hget, -, hrK, hwK, -, -, -, hrK₁, hrw, hwR, -, rfl⟩ := h
  exact hfv.fieldAt_m307A hk hcr hget hrK hwK (Value.MbCorr.write hwR hrK₁ hrw.mbCorr rfl) hh ha

/-- **F‴ₕ across a de-reservation in a field of the anchor** (kind (R); `fieldAt_m307A`, the flip
    keeps the children and is no mutable borrow). -/
theorem Env.PostWalkStepR.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepR D Δ Γ Tr Ω Ω') (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p, v_c, vis,
    β₀, β, τ_f, τs_l, f', hcr, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, rfl⟩ := h
  exact hfv.fieldAt_m307A hk hcr hget hrK hwK
    (Value.MbCorr.write hwP hrc
      (Value.MbCorr.sameChildren (fun e => Value.resFlip_childAt e)
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h))
      (List.append_nil _).symm) hh ha

/-- **F‴ₕ across an ARL wrap in a field of the anchor** (kind (A); `fieldAt_m307A`, the ARL's only
    child is the wrapped node). -/
theorem Env.PostWalkStepA.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepA D Δ Γ Tr Ω Ω') (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, α', β', τ_p', τ_c', X,
    f', hcr, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact hfv.fieldAt_m307A hk hcr hget hrK hwK
    (Value.MbCorr.write hwP hrN
      (Value.MbCorr.leaf (e₀ := .loan) rfl
        (fun e' x h => by
          cases e' with
          | loan => rfl
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm) hh ha

/-- **F‴ₕ across an ARL-LIFT step** (`fieldAt_m307A`, the lifted node's mutable borrows are the
    wrapped node's, `Value.arlLift_mbCorr_m140D`). -/
theorem Env.PostWalkStepAL_m140D.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p', τ_c',
    X, f', hcr, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, -, rfl, -⟩ := h
  exact hfv.fieldAt_m307A hk hcr hget hrK hwK
    (Value.MbCorr.write hwP hrN (Value.arlLift_mbCorr_m140D α' τ_p' τ_c' β' X N L)
      (List.append_nil _).symm) hh ha

/-- **F‴ₕ across a gated DEAD-RIGHT-F step** (`anchorAt_m307A` at the step's anchor rewrite,
    `Env.PostWalkStepDRG.anchor_m191A`: the dead borrow's only child is the crossed borrow, the
    crossing fact the gate's, at `Env.WalkGate`). -/
theorem Env.PostWalkStepDRG.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω')
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, -, -,
    hcr, rfl⟩ := h.anchor_m191A
  exact hfv.anchorAt_m307A hget hrK hwK hmc hcr hh ha

/-- **F‴ₕ across a write step of the walk** (`Env.PostWalkStepW`), by its kind
    (`Env.PostWalkStepW.kinds`): ⊥, VML, chain, de-reservation, ARL. -/
theorem Env.PostWalkStepW.fvh_m307A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
    (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω') (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  rcases h.kinds with hB | hV | hC | hR | hA
  · exact hB.fvh_m307A hfv hh ha
  · exact hV.fvh_m307A hfv hh ha
  · exact hC.fvh_m307A hfv hh ha
  · exact hR.fvh_m307A hfv hh ha
  · exact hA.fvh_m307A hfv hh ha

/-- **F‴ₕ across a RAISE-DR step** (round m391A; round m428B: the anchor-generic
    `chainAtG_m428B`, the anchor a fold or an activated reserved borrow) with the step's crossing
    fact and the chain's mutable-borrow correspondence. -/
theorem Env.PostWalkStepRD_m385I.fvh_m391A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω')
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, K, K', P, C, hcr, hget, -, hrK, hwK, hrw, hto, rfl, -⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hfv.chainAtG_m428B (.base hl hrK) hrw.ends.1 (.base hl hwK rfl) hto hrw.mbCorr
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])) hh ha
    (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS =>
      hcr P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂
        (hS.elim (fun h1 => .inr (.inr (.inl h1)))
          fun h2 => .inr (.inr (.inr (.inr (.inr h2))))))

/-! ### The walk -/

/-- **F‴ₕ across a step of the post-phase walk** (round m307A, END-FVH-W): W by its kind, gated
    DEAD-RIGHT-F, ARL-LIFT; the hidden lifetimes and anchor pairs kept by the step's carry
    (`Env.PostWalkStep.carry`). -/
theorem Env.FksViewHidUnprot_m112D.postWalkStep_m303I {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := hs.carry hinv hfks
  rcases hs with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · exact hW.fvh_m307A hfv hh ha
  · exact hDR.fvh_m307A hfv hh ha
  · exact hAL.fvh_m307A hfv hh ha
  · exact hAW.fvh_m332A hfv hh ha
  · exact hRD.fvh_m391A hfv hh ha
  · exact hFF.fvh_m605B hfv hh ha
  · /- round m620A: RC-W, its F‴ₕ conjunct (`M614I.fvh_end`) -/
    exact hRC.fvh hfv

/-- **F‴ₕ along the post-phase walk** (round m307A, END-FVH-W; plan round 1 of
    `reports/bc3-wI-m303.md`): F‴ₕ at the walk's start gives F‴ₕ at its exit, the FKS-free part of
    `sim_inv` and the pre-wrap `frozen_kill_steps` carried alongside (`Env.postWalk_carry`). No
    row, no residue. -/
theorem Env.FksViewHidUnprot_m112D.postWalk_m303I {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_w : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω_w := by
  induction hwalk with
  | refl => exact hfv
  | tail hpre hstep ih =>
      obtain ⟨-, hinv₁, hfks₁, -⟩ := Env.postWalk_carry hpre hinv hfks
      exact ih.postWalkStep_m303I hinv₁ hfks₁ hstep

end WalkFvh307

end BorrowCheck.LLBCA

end
