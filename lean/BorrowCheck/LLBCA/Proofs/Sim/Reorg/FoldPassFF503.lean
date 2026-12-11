module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRunFF500

@[expose] public section

/-! # The fold pass under R10.3: the structural ∅ kit (round m503A)

Proof-only (`reports/bc3-wA-m503.md`). A fold-pass move rewriting a node `N` into `u` at a
STRUCTURAL path `P` of the field `k` of an unanchored folded value `K` (current frame) keeps R10.3
(`Env.FoldedFieldsAtEmpty`) when the new field re-checks at `∅`. Under R10.3 the old field is typed
at `∅`; its trans-free inversion along `P` (`BC.SubtypeTF.structPath_inv`, the tracked index stays
`∅`) gives one of:

* the congruences down to `N`, `N`'s image below the field type's node `τN` at `∅`, with the
  rebuild: the move keeps R10.3 when `u`'s image is below `τN` at `∅` (its LOCAL obligation);
* a mutable borrow crossed strictly above `N` related at `∅` only by Dead-Right: the
  ∅-alternative DEAD-RIGHT-F of that crossing (`Env.DRAtEmptyAt_m500A`, round m500A);
* the field type leaving the structural heads strictly above `N`.

* `Env.ffStructOr_m503A`: the trichotomy with the move's local obligation as a premise;
* `Env.ffDeadRightStruct_m503A`: DEAD-RIGHT-F at a structural path whose new node's image is the
  field type's node keeps R10.3, or the ∅-alternative.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **The field typing at `∅`** of an unanchored folded value of a binding, read off R10.3. -/
theorem Env.FoldedFieldsAtEmpty.fieldTy_m503A {Ω : Env}
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {b : Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) {k : Nat} (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  have hroot := (Value.FFAR_iff_children.mp (hff.read_m487A hget hrK)).1
  have h := hroot αs θ₀ T_d rfl rfl hT k hk hk'
  rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at h

/-- **The structural ∅ trichotomy of a fold-field move** (round m503A): under R10.3, a move
    writing `u` over the node `N` at the structural path `P` of the field `k` of the unanchored
    folded value at `Q` (binding `i`) carries its R10.3 data (`Env.StepFF_m490B`), when its local
    obligation `hloc` holds at the field type's node; or a crossing above `N` is related at `∅`
    only by Dead-Right (`Env.DRAtEmptyAt_m500A`); or the field type leaves the structural heads
    strictly above `N`; or the local obligation's own alternative `A`. -/
theorem Env.ffStructOr_m503A {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {P : PathElems} {N u out : Value} (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hw : Write root (Q ++ .field k :: P) u out)
    (hu : N.FFAR D Δ (Env.hctx Γ Ω) → u.FFAR D Δ (Env.hctx Γ Ω)) {A : Prop}
    (hloc : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (τN : BC.Ty),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) τN →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ N.toBC τN →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ u.toBC τN ∨ A) :
    Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) ∨ Env.DRAtEmptyAt_m500A D Δ Γ Ω i ∨ A ∨
      ∃ T_d, D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
          (P₁ : BC.PathElems) (e : BC.PathElem) (P₂ : BC.PathElems) (τ₁ : BC.Ty),
          PathElems.toBCS P = P₁ ++ e :: P₂ ∧
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ τ₁ ∧
          ¬ τ₁.StructHead := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, -, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hsub0 := hff.fieldTy_m503A hget hrK hT hk hk'
  have hσP := Read.structAt_toBC hrN hP
  rcases BC.SubtypeTF.structPath_inv hσP hfwf (hsub0.toTransFree hD hfwf) with
    ⟨τu, hst, hsubN, hreb⟩ | ⟨P₁, e, P₂, τ₁, hPe, hst, hn⟩ | hdr
  · rw [BC.Ty.alphaS_empty] at hsubN hreb
    rcases hloc T_d hT hk' τu hst hsubN with hle | hA
    · refine .inl ?_
      obtain ⟨f', hwP⟩ := read_write_exists hrN u
      refine Env.stepFF_of_write_m493B hk hget hrK (Value.StructAlong.loanSpine P hP) hrN hw rfl
        hu fun f'' hwP' T_d' hT' hk'' => ?_
      cases hT.unique hT'
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
      exact (hreb _ _ (Write.toBC_replaceAt_struct P hP hrN hwP') hle).toSubtype
    · exact .inr (.inr (.inl hA))
  · exact .inr (.inr (.inr ⟨T_d, hT, hk', P₁, e, P₂, τ₁, hPe, hst, hn⟩))
  · exact .inr (.inl ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, T_d, hT, hk', hget, hQ,
      hrK, hP, hdr⟩)

/-- **DEAD-RIGHT-F at a structural path keeps R10.3, or the ∅-alternative** (round m503A): when the
    dead borrow's image is the field type's node at `P` (the producers read it off the field type),
    its local obligation is reflexive, and the field type is structural down to `P`. -/
theorem Env.ffDeadRightStruct_m503A {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {P : PathElems} {C out : Value} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P C)
    (hw : Write root (Q ++ .field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) out)
    (hτP : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutBorrow β τ'_p τ'_c)) :
    Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) ∨ Env.DRAtEmptyAt_m500A D Δ Γ Ω i := by
  rcases Env.ffStructOr_m503A (A := False) hwf hff hk hget hQ hrK hP hrN hw
      (fun h => by simpa only [Value.FFAR] using h)
      (fun T_d hT hk' τN hst _ => by
        cases hst.det (hτP T_d hT hk')
        exact .inl (.refl (by simp [Value.toBC]))) with h | h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim
  · obtain ⟨T_d, hT, hk', P₁, e, P₂, τ₁, hPe, hst, hn⟩ := h
    have hfull := hτP T_d hT hk'
    rw [hPe] at hfull
    exact absurd (hfull.prefix_structHead hst) hn

/-- **Dead-Right at an index is Dead-Right at `∅`** (round m503A): `BC.SubtypeTF.OnlyDeadRight` is
    anti-monotone in the index (the congruence's content premise at `∅` holds at every index), and
    the tracked index from `∅` stays `∅`. -/
theorem _root_.BorrowCheck.BC.SubtypeTF.DeadRightAlong.toEmpty_m503A {Δ' : BC.TyVarCtx} {Γ' : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {Q : BC.PathElems}
    (h : BC.SubtypeTF.DeadRightAlong D Δ' Γ' Α σ τ Q) :
    BC.SubtypeTF.DeadRightAlong D Δ' Γ' ∅ σ τ Q := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hd, hn⟩ := h
  refine ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, ?_⟩
  rw [BC.Ty.alphaS_empty]
  refine ⟨hd, fun ⟨hge, hp, hc, hw⟩ => hn ⟨hge, hp, ?_, hw⟩⟩
  rw [BC.LftSet.filterLe_empty] at hc
  exact hc.of_empty_alpha

/-- Proof-only (round m503A): **an R10.3-keeping alternative step of the pass** — a current-frame
    DEAD-RIGHT-F or WRAP-V-F carrying its R10.3 data. The pass takes it first under R10.3
    (`fold_pass_altFF_m503A`), so a later branch whose move breaks R10.3 refutes R10.3 by exhibiting
    one. -/
def Env.PassAltFF_m503A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ Ω', Env.StepFF_m490B D Δ Γ Ω Ω' ∧
    (Env.FoldDeadRightStep D Δ Γ Ω Ω' ∨ Env.FoldWrapVStep D Δ Γ Ω Ω')

/-- **The alternative as a step of the pass** (round m503A): it lowers `openMbCount`, keeps
    `rlTrueCount` and keeps R10.3. -/
theorem fold_pass_altFF_m503A {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω) (halt : Env.PassAltFF_m503A D Δ Γ₀ Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount ∧ Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' := by
  obtain ⟨Ω', hst, hdr | hwv⟩ := halt
  · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp hdr
      (Env.FoldDeadRightStep.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hdr)
    exact ⟨Ω', hstep, hlt, hrl, hstep.ff_m500A hst hff⟩
  · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hwv
      (Env.FoldWrapVStepM.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) hwv)
    exact ⟨Ω', hstep, hlt, hrl, hstep.ff_m500A hst hff⟩

/-- **A Dead-Right crossing at `∅` in the current frame is an alternative** (round m503A). -/
theorem Env.DRAtEmptyAt_m500A.alt_m503A {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat}
    (hcur : i < Ω.curFrame.bindings.length) (hd : Env.DRAtEmptyAt_m500A D Δ Γ Ω i) :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  obtain ⟨o, hdrs, hst⟩ := Env.FoldDeadRightAt.of_deadRightAlongFF_m500A hwf hhw hff hd
  exact ⟨_, hst, .inl (hdrs.toStep hcur)⟩

/-- **A DEAD-RIGHT-F / WRAP-V-F at a structural path whose new node's image is the field type's node
    is an alternative under R10.3** (round m503A): its local obligation is reflexive, so it carries
    its R10.3 data (`Env.ffStructOr_m503A`), or a crossing above it is a Dead-Right crossing at `∅`
    (itself an alternative); the field type is structural down to the node. -/
theorem Env.altStructView_m503A {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {P : PathElems} {N u out : Value} (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hw : Write root (Q ++ .field k :: P) u out)
    (hu : N.FFAR D Δ (Env.hctx Γ Ω) → u.FFAR D Δ (Env.hctx Γ Ω))
    (hτP : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          u.toBC)
    (hstep : Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) ∨
      Env.FoldWrapVStep D Δ Γ Ω (Ω.update i out)) :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  rcases Env.ffStructOr_m503A (A := False) hwf hff hk hget hQ hrK hP hrN hw hu
      (fun T_d hT hk' τN hst _ => by
        cases hst.det (hτP T_d hT hk')
        exact .inl (.refl rfl)) with h | h | h | h
  · exact ⟨_, h, hstep⟩
  · exact h.alt_m503A hwf hhw hff hcur
  · exact h.elim
  · obtain ⟨T_d, hT, hk', P₁, e, P₂, τ₁, hPe, hst, hn⟩ := h
    have hfull := hτP T_d hT hk'
    rw [hPe] at hfull
    exact absurd (hfull.prefix_structHead hst) hn

/-- **A structural Dead-Right crossing at the fold's value index is an alternative under R10.3**
    (round m503A, `BC.SubtypeTF.DeadRightAlong.toEmpty_m503A`). -/
theorem Env.altOfDeadRightAlong_m503A {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {P : PathElems} (hP : vs[k].StructAlong P) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {Α : BC.LftSet}
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) Α vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    Env.PassAltFF_m503A D Δ Γ Ω :=
  Env.DRAtEmptyAt_m500A.alt_m503A hwf hhw hff hcur
    ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, T_d, hT, hk', hget, hQ, hrK, hP,
      hdr.toEmpty_m503A⟩

end BorrowCheck.LLBCA

end
