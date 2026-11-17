module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx116Pass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CallRealizeRow106
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx119Pass
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward

@[expose] public section

/-! # ACT-LIFT and the "view goes down" re-checks (round m117C, design)

Proof-only, additive. `reports/bc3-wC-m117.md`. Value-level and BC-level facts behind the design
of round m117C for the residues of `Env.FoldOpen_m116C`.

**ACT-LIFT** (the realization of `Env.ActRes_m116C`, both gaps at once). At a reservation-mode
state whose node is the live reservation `RL(true, ℓ, α₀, α, τ_p, v_c, …)`, read at the value
index `V`, related to the target by Subtype-ReservedLoan-Activate with the guard
`v_c.toBC ≤ e` at `filterLe α Αn`, ONE rewrite of the node realizes it:

  `RL(true, …){v_c}  ≤  SL(vis, ℓ₁, γ₁){ … SL(vis, ℓ_k, γ_k){ RL(false, ℓ, α₀, ∅, τ_p){v_c'} } … }`

where `γ₁ … γ_k` are the live members of the derivation's index `Αn` (materialized AROUND THE
RESERVATION by Subtype-SharedLoan-Right, not at the rows that introduced them) and `v_c'` is the
backward transport of the content along the guard (`transportSubtypeBackwardCore`), with
`v_c'.toBC = e`.

* No alignment descent: the field re-check of a loan of lifetime `γ` wrapped around the node
  holds at the state's own index by Subtype-SharedLoan-Subsumed whenever `γ` is below a member of
  that index (`BC.Subtype.shrWrapSubsumed_m117C`, `BC.SubtypeTF.shrWrapSubsumed_m117C`), so
  the state's rebuild gives it; nothing about the rows above the node is needed.
* After the wraps the content's value index covers the derivation's filtered index
  (`BC.AlphaRetarget.filterLe_m117C`, `BC.AlphaRetarget.insertMembers_m117C`), so the guard moves
  to the value index (`BC.Subtype.retarget_alpha`) and is transported to the value
  (`Value.actLiftContent_m117C`): hides, stored-type rewrites, nested folds and nested
  reservations of the content are all handled by the transport, inside the single LLBCα rule
  Subtype-ReservedLoan (`Subtype.resLoan_flipRelax_m117C`, `Subtype.actLiftOne_m117C`,
  `Subtype.actLift_m117C`). No replay of a BC derivation between indices is used: neither
  `BC.ForgetReplayStruct_m101C` nor `BC.CoreReplayWF_m91D`.

**"The view goes down"** (the re-check of the type-level hide, plan item H3): erasing a shared
loan type at a covariant position gives a subtype at EVERY index
(`BC.Subtype.shrIntro_m117C`: `X ≤ shared_loan β X`; `BC.Subtype.mutLoanFutureErase_m117C` for
the future of a mutable loan), so the re-check of the holder's fold is the new view below the
old one, composed with the fold's own typing: no inversion of the derivation at the holder.

**The two BC replay hypotheses are proved** from guided erasure (`BC/Proofs/SnapErase.lean`):
`BC.SnapErasure.replay_m117C`, `BC.coreReplayWF_m117C` (`BC.CoreReplayWF_m91D`),
`BC.forgetReplayAdt_m117C`, `BC.forgetReplayStruct_m117C` (`BC.ForgetReplayStruct_m101C`).

**UNFOLD-ERASE** (the realization of `Env.HideNtUnc_m116C` / `Env.BotStructUnc_m116C`), BC side:
`BC.Subtype.unfoldErase_m117C`, `BC.Forgettable.unfoldErase_m117C`.

**Merge (round m121D).** Round m117C's `hvar` part (a copy of the pass keeping its side
invariant, written against an older tree) is superseded by round m119D's
(`Env.RealStepClass_m75D.varBack_m119D`, `Env.callRealize_m119D`) and was dropped; the copy of
`Env.foldFieldRewrite_reorg_at_m109C` without `hxr` replaced the original in
`HidingShapesIdx111At.lean` (and `hxr` left the class constructor `rewriteAt`); the keep lemma
reads the EC field F‴ₕ (`Env.FksViewHidUnprot_m112D`); with round m119D's rider it is
`Env.FoldFieldRewriteAt_m109C.keepsEC_liftR_m121D`. The two BC theorems discharge the two
pure-BC hypotheses of `Env.callRealize_m119D`: the pass `Env.callRealizeFO_m121D` and the row
derivation `Env.SimInvariant.callRealize_of_fo_m121D` rest on `Env.FoldOpen_m116C` only (the final
pass `Env.callRealize_m121D`, `HidingShapesActLift121.lean`, also closes `act` by ACT-LIFT). -/

namespace BorrowCheck.BC

/-- **A shared-loan type wrapped around the source is absorbed by the index** (round m117C):
    if `w ≤ t` at `Α` and `γ` is below a member of `Α`, then `shared_loan γ w ≤ t` at `Α`
    (Subtype-SharedLoan-Subsumed). This is the field re-check of a shared loan materialized
    around a node of a descent state, from the state's own relation. -/
theorem Subtype.shrWrapSubsumed_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {γ δ : Option Lifetime} {w t : Ty} (hδ : δ ∈ Α) (hle : LftLe Γ γ δ)
    (h : Subtype D Δ Γ Α w t) : Subtype D Δ Γ Α (.shrLoan γ w) t :=
  SubtypeM.shrLoanSubsumed rfl (by simp) hδ hle h

/-- The trans-free form of `BC.Subtype.shrWrapSubsumed_m117C` (the form of a descent state's
    relation and rebuild). -/
theorem SubtypeTF.shrWrapSubsumed_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {γ δ : Option Lifetime} {w t : Ty} (hδ : δ ∈ Α) (hle : LftLe Γ γ δ)
    (h : SubtypeTF D Δ Γ Α w t) : SubtypeTF D Δ Γ Α (.shrLoan γ w) t :=
  .shrLoanSubsumed rfl rfl hδ hle h

/-- **A type is below itself under a shared loan, at every index** (Subtype-SharedLoan-Right):
    erasing a shared-loan type gives a subtype. -/
theorem Subtype.shrIntro_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (Α : LftSet)
    (β : Option Lifetime) (X : Ty) : Subtype D Δ Γ Α X (.shrLoan β X) :=
  SubtypeM.shrLoanRight rfl .refl

/-- **The type-level hide in the future of a mutable loan lowers the view, at every index**: the
    view with the stored future `X` is below the view with the stored future `shared_loan β X`. -/
theorem Subtype.mutLoanFutureErase_m117C {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (Α : LftSet)
    (α β : Option Lifetime) (X : Ty) :
    Subtype D Δ Γ Α (.mutLoan α X) (.mutLoan α (.shrLoan β X)) :=
  SubtypeM.mutLoan rfl rfl .refl (Subtype.shrIntro_m117C Α β X)

/-- **The indices stay aligned below a borrow or a reservation**: if every member of the
    derivation's index `Α` is dead or below a member of the value index `V`, and the current
    lifetime `α` is below the initial one `α₀`, the derivation's filtered index (at the current
    lifetime) retargets to the value's (at the initial lifetime). -/
theorem AlphaRetarget.filterLe_m117C {Γ : LftCtx} {Α V : LftSet} {α : Option Lifetime}
    {α₀ : Lifetime} (h : AlphaRetarget Γ Α V) (hle : LftLe Γ α (some α₀)) :
    AlphaRetarget Γ (LftSet.filterLe Γ α Α) (LftSet.filterLe Γ (some α₀) V) := by
  intro β hβ
  obtain ⟨hlive, hβα, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hd | ⟨δ, hδ, hγδ⟩
  · exact Or.inl (hd.leDead hβγ)
  · exact Or.inr ⟨β, LftSet.mem_filterLe.mpr ⟨hlive, hβα.trans hle, δ, hδ, hβγ.trans hγδ⟩,
      LftLe.refl⟩

/-- **Materializing the members aligns the indices**: once every non-dead member of the
    derivation's index `Α` is a member of the extended value index `V'`, `Α` retargets to it. -/
theorem AlphaRetarget.insertMembers_m117C {Γ : LftCtx} {Α V' : LftSet}
    (h : ∀ γ ∈ Α, LftDead Γ γ ∨ γ ∈ V') : AlphaRetarget Γ Α V' :=
  AlphaRetarget.of_mem_or_dead fun γ hγ => (h γ hγ).symm

/-! ## The core replay hypothesis, from guided erasure

`BC.Subtype.guidedErasure_self` (`BC/Proofs/SnapErase.lean`): a subtyping at `Α` factors through
a shared-loan erasure of its source at `Α` (`BC.SnapErasure`, finitely derived, may unfold a
structure) that lies below the target at `∅`. An erasure only drops shared loans subsumed at the
local index, so it replays at another index exactly as Subtype-SharedLoan-Subsumed does
(`BC.SnapErasure.replay_m117C`: a plain induction on the erasure — no transitivity, no nested
derivation, no measure on types). Hence `BC.CoreReplayWF_m91D` (`BC.coreReplayWF_m117C`). -/

/-- **An erasure replays at another index** (round m117C, proved): if `x` erases to `x'` at `F`,
    every member of `F` is dead, below a member of `Α'` or covered by `B`, and no index reader
    of `x` is covered by `B`, then `x ≤ x'` at `Α'`. The proof of `BC.SnapErasure.sound` with
    each dropped loan re-justified at the new index (dead: Subtype-SharedLoan-Dead-Left; below a
    member of `Α'`: Subsumed; covered: excluded by `BC.Ty.Unc_m87D`). -/
theorem SnapErasure.replay_m117C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {F : LftSet} {x x' : Ty} (h : SnapErasure D Γ F x x') :
    ∀ (B Α' : LftSet), LftSet.IdxRel_m87D Γ B F Α' → Ty.Unc_m87D D Γ B x →
      x.WellFormed D Δ → Subtype D Δ Γ Α' x x' := by
  induction h with
  | refl => exact fun _ _ _ _ _ => .refl
  | tuple hlen _ ih =>
      intro B Α' hI hU hw
      have hws := Ty.WellFormed.tuple_iff.mp hw
      have hUs := hU.inv_tuple
      exact .tuple rfl rfl hlen (fun i hi => ih i hi B Α' hI (hUs _ (List.getElem_mem hi))
        (hws _ (List.getElem_mem hi)))
  | @mutBorrow F α p c c' _ ih =>
      intro B Α' hI hU hw
      have hr := Ty.WellFormed.mutBorrow_iff.mp hw
      have hUc := hU.inv_mutBorrow
      rw [LftVar.toFree?_bind_free] at hUc
      exact .mutBorrow rfl rfl (.refl) (.refl) (ih _ _ (hI.filterLe α) hUc hr.2.2.1)
  | mutLoan _ ih =>
      intro B Α' hI hU hw
      exact .mutLoan rfl rfl (.refl) (ih B Α' hI hU.inv_mutLoan
        (Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoanKeep _ ih =>
      intro B Α' hI hU hw
      exact .shrLoan rfl rfl (.refl)
        ((ih B Α' hI hU.inv_shrLoan.2 (Ty.WellFormed.shrLoan_iff.mp hw).1).mono_alpha
          Finset.subset_union_left)
  | shrLoanDrop hs _ ih =>
      intro B Α' hI hU hw
      obtain ⟨γ, hγ, hle⟩ := hs
      obtain ⟨hside, hUc⟩ := hU.inv_shrLoan
      rw [LftVar.toFree?_bind_free] at hside
      have hsub := ih B Α' hI hUc (Ty.WellFormed.shrLoan_iff.mp hw).1
      rcases hI γ hγ with hdead | ⟨γ', hmem', hle'⟩ | ⟨g, hg, hγg, hgd⟩
      · exact SubtypeM.shrLoanDeadLeft rfl (by decide) (hdead.leDead hle) hsub
      · exact .shrLoanSubsumedOld rfl rfl (by decide) hmem' (hle.trans hle') hsub
      · rcases hside with hd | hnc
        · exact SubtypeM.shrLoanDeadLeft rfl (by decide) hd hsub
        · exact absurd ⟨g, hg, hle.trans hγg, hgd⟩ hnc
  | @resBorrow F α β p p' f _ ih =>
      intro B Α' hI hU hw
      have hr := Ty.WellFormed.resBorrow_iff.mp hw
      have hUp := hU.inv_resBorrow
      rw [LftVar.toFree?_bind_free] at hUp
      exact .resBorrow rfl rfl (.refl) (.refl) (ih _ _ (hI.filterLe β) hUp hr.2.1) (.refl)
  | @resLoan F α β p c c' f f' _ _ ihc ihf =>
      intro B Α' hI hU hw
      obtain ⟨-, -, hwp, hwc, hwf, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨hUc, hUf⟩ := hU.inv_resLoan
      rw [LftVar.toFree?_bind_free] at hUc
      exact .resLoan rfl rfl (.refl) (.refl) (.refl) (ihc _ _ (hI.filterLe α) hUc hwc)
        (ihf B Α' hI hUf hwf)
  | box _ ih =>
      intro B Α' hI hU hw
      exact .box rfl rfl (ih B Α' hI hU.inv_box (Ty.WellFormed.box_iff.mp hw))
  | unfold hd hone hex hlenα hlen _ ih =>
      intro B Α' hI hU hw
      obtain ⟨⟨T_d', hd', -, harity⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      have hfw := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hw
      have hUf := hU.inv_adtFields hd
      exact .adtStructOld rfl rfl hd hlenα hone rfl (fun _ _ => .refl) rfl hlen
        (fun k hk => ih k hk B Α' hI (hUf k hk) (hfw k hk)) harity.symm hex
  | cons hlen _ ih =>
      intro B Α' hI hU hw
      have hr := Ty.WellFormed.cons_iff.mp hw
      have hUs := hU.inv_cons
      exact .cons rfl rfl rfl (fun _ _ => .refl)
        hlen (fun k hk => ih k hk B Α' hI (hUs _ (List.getElem_mem hk))
          (hr.2.2 _ (List.getElem_mem hk)))
  | ifThenElse _ _ ih₀ ih₁ =>
      intro B Α' hI hU hw
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨hU₀, hU₁⟩ := hU.inv_ifThenElse
      exact .ifThenElse rfl rfl (ih₀ B Α' hI hU₀ hw₀) (ih₁ B Α' hI hU₁ hw₁)

/-- **`BC.CoreReplayWF_m91D` holds** (round m117C, PROVED; it was a hypothesis of the realization
    pass since round m91D): a subtyping at `Α` with a well-formed source that has no covered
    index reader replays at `Α'`. Guided erasure of the source at `Α`
    (`BC.Subtype.guidedErasure_self`), the erasure replayed at `Α'`
    (`BC.SnapErasure.replay_m117C`), and the rest of the derivation, which is at `∅`. -/
theorem coreReplayWF_m117C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    CoreReplayWF_m91D D Δ := by
  intro Γ B Α Α' τ τ' hw h hI hU
  obtain ⟨e, he, hs⟩ := h.guidedErasure_self hD hw
  exact (he.replay_m117C hD B Α' hI hU hw).trans
    (hs.retarget_alpha fun β hβ => absurd hβ (Finset.notMem_empty _))

/-- **`BC.ForgetReplayAdt_m91D` holds** (round m117C, PROVED; hence the structure instances
    `BC.ForgetReplayStruct_m101C`, a hypothesis of the realization pass since round m101C, with
    no height-indexed predicate): a forgettable ADT type is below `⊥` (Subtype-Bot); that
    subtyping factors through an erasure `e` of the type with `e ≤ ⊥` at `∅`
    (`BC.Subtype.guidedErasure_self`); `e` is the ADT type or its constructed unfolding, so the
    inversion of `⊥` on the right (`BC.SubtypeTF.bot_inv`) gives `e` forgettable at `∅`; the
    erasure replays at the new index (`BC.SnapErasure.replay_m117C`) and Forgettable-Subtype
    concludes. -/
theorem forgetReplayAdt_m117C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ForgetReplayAdt_m91D D Δ := by
  intro Γ B Α Α' T αs τs hw hf hI hU
  have h₁ : Subtype D Δ Γ Α (.adt T αs τs) (.bot (.adt T αs τs)) :=
    SubtypeM.bot rfl hf (Compat.reflOld rfl) (fun h => by cases h)
  obtain ⟨e, he, hs⟩ := h₁.guidedErasure_self hD hw
  have hwe : e.WellFormed D Δ := he.wellFormed hD hw
  have hrep : Subtype D Δ Γ Α' (.adt T αs τs) e := he.replay_m117C hD B Α' hI hU hw
  have hhead : (∃ T' αs' τs', e = .adt T' αs' τs') ∨ (∃ T' n τs' υs, e = .cons T' n τs' υs) := by
    generalize hx : Ty.adt T αs τs = x at he
    cases he with
    | refl => exact .inl ⟨T, αs, τs, hx.symm⟩
    | unfold => exact .inr ⟨_, _, _, _, rfl⟩
    | _ => simp only [reduceCtorEq] at hx
  have htf := hs.toTransFree hD hwe
  have hfe : Forgettable D Δ Γ ∅ false e := by
    rcases hhead with ⟨T', αs', τs', rfl⟩ | ⟨T', n, τs', υs, rfl⟩
    · rcases htf.bot_inv rfl with hfg | heq | ⟨β, τ, heq, -⟩ | ⟨β, τ, heq, -⟩ | ⟨s, t, heq⟩ |
        ⟨a, p, c, b, f, heq⟩ | ⟨a, p, b, f, heq⟩
      · exact hfg
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · rcases htf.bot_inv rfl with hfg | heq | ⟨β, τ, heq, -⟩ | ⟨β, τ, heq, -⟩ | ⟨s, t, heq⟩ |
        ⟨a, p, c, b, f, heq⟩ | ⟨a, p, b, f, heq⟩
      · exact hfg
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
  exact .subtype hrep (hfe.mono_alpha (Finset.empty_subset _))

/-- **`BC.ForgetReplayStruct_m101C` holds** (round m117C, PROVED). -/
theorem forgetReplayStruct_m117C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ForgetReplayStruct_m101C D Δ :=
  fun Γ B Α Α' T _ αs τs _ _ hw hf hI hU =>
    forgetReplayAdt_m117C hD Γ B Α Α' T αs τs hw hf hI hU

/-! ## UNFOLD-ERASE: the BC side of the uncovered structure cases

At a nested folded structure whose fields are typed at the VALUE index `V` (well-formedness)
while the descent relates its view to the target at the derivation's index `Αn` (or, in the `⊥`
mode, has it forgettable at the mode's index), guided erasure with the split "erase at `V`, keep
`Αn`" gives the view the unfolded node must take: an erasure `e` of the constructed view
`T.C{views}` at `V` — only shared loans subsumed at the value index are dropped (visible loans:
hides; loan types in stored types: the type-level hide; deeper structures: unfolded) — that IS
below the target at `Αn` (resp. forgettable at the mode's index). No hypothesis on the readers,
no replay. -/

/-- **The view of UNFOLD-ERASE** (round m117C, proved): if the constructed view `w` is below the
    folded view `a` at the value index `V` (Subtype-Cons-Adt, from well-formedness) and `a` is
    below the target `t` at the derivation's index `Αn`, there is an erasure `e` of `w` at `V`
    with `e ≤ t` at `Αn`. -/
theorem Subtype.unfoldErase_m117C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {V Αn : LftSet} {w a t : Ty} (hw : w.WellFormed D Δ)
    (h₁ : Subtype D Δ Γ V w a) (h₂ : Subtype D Δ Γ Αn a t) :
    ∃ e, SnapErasure D Γ V w e ∧ Subtype D Δ Γ Αn e t :=
  ((h₁.mono_alpha Finset.subset_union_left).trans
    (h₂.mono_alpha Finset.subset_union_right)).guidedErasure hD hw fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Or.inl (SnapErasure.subsumed_self x hx)
      · exact Or.inr (SnapErasure.subsumed_self x hx)

/-- **The view of UNFOLD-ERASE in the `⊥` mode** (round m117C, proved): if the constructed view
    is below the folded view `a` at the value index `V` and `a` is forgettable (outside an
    indirection) at the mode's index `Α'`, there is an erasure `e` of the constructed view at `V`
    that is forgettable at `Α'`. -/
theorem Forgettable.unfoldErase_m117C {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {V Α' : LftSet} {T : String} {n : Nat} {τs υs : List Ty} {a : Ty}
    (hw : (Ty.cons T n τs υs).WellFormed D Δ) (h₁ : Subtype D Δ Γ V (.cons T n τs υs) a)
    (hf : Forgettable D Δ Γ Α' false a) :
    ∃ e, SnapErasure D Γ V (.cons T n τs υs) e ∧ Forgettable D Δ Γ Α' false e := by
  have hfw : Forgettable D Δ Γ (V ∪ Α') false (.cons T n τs υs) :=
    .subtype (h₁.mono_alpha Finset.subset_union_left) (hf.mono_alpha Finset.subset_union_right)
  have hb : Subtype D Δ Γ (V ∪ Α') (.cons T n τs υs) (.bot (.cons T n τs υs)) :=
    SubtypeM.bot rfl hfw (Compat.reflOld rfl) (fun h => by cases h)
  obtain ⟨e, he, hs⟩ := hb.guidedErasure hD hw (F := V) (G := Α') fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl (SnapErasure.subsumed_self x hx)
    · exact Or.inr (SnapErasure.subsumed_self x hx)
  have hwe : e.WellFormed D Δ := he.wellFormed hD hw
  have hhead : ∃ υs', e = .cons T n τs υs' := by
    generalize hx : Ty.cons T n τs υs = x at he
    cases he with
    | refl => exact ⟨υs, hx.symm⟩
    | cons =>
        injection hx with h1 h2 h3 h4
        subst h1 h2 h3
        exact ⟨_, rfl⟩
    | _ => simp only [reduceCtorEq] at hx
  obtain ⟨υs', rfl⟩ := hhead
  refine ⟨_, he, ?_⟩
  rcases (hs.toTransFree hD hwe).bot_inv rfl with hfg | heq | ⟨β, τ, heq, -⟩ | ⟨β, τ, heq, -⟩ |
    ⟨s, t, heq⟩ | ⟨a, p, c, b, f, heq⟩ | ⟨a, p, b, f, heq⟩
  · exact hfg
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **D-RES with the content relaxed** (round m117C; `Subtype.resLoan_flip_of_activation_frf`
    with a content step): the live reservation is a subtype of the de-reserved one whose content
    `v_c'` is an LLBCα supertype of `v_c` at the content's value index with view `e`, when
    `&∅ mut (τ_p | e)` is forgettable (the activation guard: `e ≤ τ_p` at `∅`, `e` forgettable
    inside). The guard is NOT asked of the old content. -/
theorem Subtype.resLoan_flipRelax_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs : List BC.Ty} {v_c v_c' : Value} {vis : Bool}
    (hD : D.WellFormed)
    (hsc : Subtype D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) (insert ℓ Λ) v_c v_c')
    (hto : v_c'.toBC = e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hfc : BC.Forgettable D Δ.toBC Γ ∅ true v_c'.toBC → Forgettable D Δ Γ ∅ true v_c')
    (hseq : subtypeSequence D Δ Γ Α τ_f τs) (hvis : vis = false → BC.LftDead Γ β) :
    Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs) := by
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hf
  have hep' : BC.Subtype D Δ.toBC Γ ∅ e τ_p := hep
  have hfe' : BC.Forgettable D Δ.toBC Γ ∅ true v_c'.toBC := by
    rw [hto]
    exact hfe.change_alpha_inside
  have hg : BC.Subtype D Δ.toBC Γ ∅ v_c'.toBC τ_p := by
    rw [hto]
    exact hep'
  exact Subtype.resLoan rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (BC.LftLe.reflOld rfl)
    (.reflOld rfl) hsc (List.prefix_refl _) hseq (fun _ => (.emptyDead rfl))
    (fun _ => hfc hfe') (fun _ => hg) hvis

/-- **ACT-LIFT with one materialized loan** (round m117C): the live reservation is a subtype of
    a fresh visible shared loan of lifetime `γ` around the de-reserved reservation with the
    relaxed content, the content step being taken at the value index extended by `γ`
    (Subtype-SharedLoan-Right, then `Subtype.resLoan_flipRelax_m117C`). -/
theorem Subtype.actLiftOne_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {ℓ ℓ₁ : LoanId} {α₀ β₀ : Lifetime}
    {α β γ : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs : List BC.Ty} {v_c v_c' : Value}
    {vis : Bool} (hD : D.WellFormed) (hℓΛ : ℓ₁ ∉ Λ)
    (hℓN : ℓ₁ ∉ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).loanSet)
    (hsc : Subtype D Δ Γ (BC.LftSet.filterLe Γ (some α₀) (insert γ Α)) (insert ℓ (insert ℓ₁ Λ))
      v_c v_c')
    (hto : v_c'.toBC = e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hfc : BC.Forgettable D Δ.toBC Γ ∅ true v_c'.toBC → Forgettable D Δ Γ ∅ true v_c')
    (hseq : subtypeSequence D Δ Γ (insert γ Α) τ_f τs) (hvis : vis = false → BC.LftDead Γ β) :
    Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.shrLoan true ℓ₁ γ (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)) :=
  Subtype.shrLoanRight rfl rfl hℓΛ hℓN (fun h => by cases h)
    (by
      simp only [if_true]
      exact Subtype.resLoan_flipRelax_m117C hD hsc hto hwm hcl hf hfc hseq hvis)

/-- **The content lift** (round m117C): a well-formed content at its value index `A`, whose view
    is below `e` at an index `Α'` that retargets to `A` (every member dead or below a member of
    `A`), is an LLBCα subtype, at `A`, of a value whose view is exactly `e`
    (`BC.Subtype.retarget_alpha`, then `transportSubtypeBackwardCoreHKept`). The transport keeps
    the folded values, the unreserved loans and the fold anchors (`Value.TransportKept`). -/
theorem Value.actLiftContent_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α' A : BC.LftSet}
    {Λ : Finset LoanId} {ad : Bool} {v_c : Value} {e : BC.Ty} (hD : D.WellFormed)
    (hΛ : v_c.loanSet ⊆ Λ) (hwf : v_c.WellFormed D Δ Γ A ad)
    (hval : v_c.AllValidLifetimes Γ) (he : BC.Ty.ValidLifetimes Γ e)
    (hsub : BC.Subtype D Δ.toBC Γ Α' v_c.toBC e) (hre : BC.AlphaRetarget Γ Α' A)
    (hHL : v_c.HiddenLive Γ) (hAD : v_c.AnchorsDead Γ) :
    ∃ v_c', Subtype D Δ Γ A Λ v_c v_c' ∧ v_c'.toBC = e ∧ v_c'.WellFormed D Δ Γ A true ∧
      v_c'.AllValidLifetimes Γ ∧ v_c.TransportKept D Δ Γ A v_c' := by
  have hsubA : BC.Subtype D Δ.toBC Γ A v_c.toBC e := hsub.retarget_alpha hre
  obtain ⟨⟨v_c', hs, hto, hw, hv, -, hk⟩, -⟩ :=
    transportSubtypeBackwardCoreHKept (Γ' := Γ) (Γh := Γ) hD hΛ hwf
      (Value.AllValidLifetimesH.of_valid hval) (fun _ h => h) rfl he hsubA hHL hAD
  exact ⟨v_c', hs, hto, hw, hv.valid, hk⟩

/-- **ACT-LIFT, one loan, from the BC guard** (round m117C): at a live reservation whose content
    is well formed at the value index extended by `γ`, with the activation guard
    `v_c.toBC ≤ e` at an index `Α'` retargeting to that content index, there is a relaxed
    content `v_c'` with view `e` such that the reservation is an LLBCα subtype of the fresh loan
    of lifetime `γ` around the de-reserved reservation. The premise `hfc` (the LLBCα
    forgettability of the relaxed content from the BC one) is `Forgettable.of_toBC` at the
    relaxed content. -/
theorem Subtype.actLift_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {Λ : Finset LoanId} {ℓ ℓ₁ : LoanId} {α₀ β₀ : Lifetime}
    {α β γ : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    {vis ad : Bool} (hD : D.WellFormed) (hℓΛ : ℓ₁ ∉ Λ)
    (hℓN : ℓ₁ ∉ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).loanSet)
    (hΛ : v_c.loanSet ⊆ insert ℓ (insert ℓ₁ Λ))
    (hwf : v_c.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) (insert γ Α)) ad)
    (hval : v_c.AllValidLifetimes Γ) (he : BC.Ty.ValidLifetimes Γ e)
    (hsub : BC.Subtype D Δ.toBC Γ Α' v_c.toBC e)
    (hre : BC.AlphaRetarget Γ Α' (BC.LftSet.filterLe Γ (some α₀) (insert γ Α)))
    (hHL : v_c.HiddenLive Γ) (hAD : v_c.AnchorsDead Γ)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hfc : ∀ v_c' : Value, v_c'.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) (insert γ Α))
        true → v_c'.AllValidLifetimes Γ → v_c'.toBC = e →
      BC.Forgettable D Δ.toBC Γ ∅ true v_c'.toBC → Forgettable D Δ Γ ∅ true v_c')
    (hseq : subtypeSequence D Δ Γ (insert γ Α) τ_f τs) (hvis : vis = false → BC.LftDead Γ β) :
    ∃ v_c', v_c'.toBC = e ∧ v_c.TransportKept D Δ Γ
        (BC.LftSet.filterLe Γ (some α₀) (insert γ Α)) v_c' ∧
      Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
        (.shrLoan true ℓ₁ γ (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs)) := by
  obtain ⟨v_c', hs, hto, hw, hv, hk⟩ :=
    Value.actLiftContent_m117C hD hΛ hwf hval he hsub hre hHL hAD
  exact ⟨v_c', hto, hk, Subtype.actLiftOne_m117C hD hℓΛ hℓN hs hto hwm hcl hf
    (hfc v_c' hw hv hto) hseq hvis⟩

/-- **The content lift with a strictly well-formed result** (round m117C): the transported
    content is only well formed with dead lifetimes allowed; its strict view
    (`Value.strictify`, a further LLBCα subtype with the same BC view, from the strict source's
    islands: `Value.WellFormed.strictIslands`, `Subtype.strictIslands`) is strictly well formed,
    valid, and keeps the unreserved loans of the content. This removes the second obstacle of
    round m75D to the rewrite "D-RES with transported content". -/
theorem Value.actLiftContentStrict_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α' A : BC.LftSet}
    {Λ : Finset LoanId} {v_c : Value} {e : BC.Ty} (hD : D.WellFormed)
    (hΛ : v_c.loanSet ⊆ Λ) (hwf : v_c.WellFormed D Δ Γ A)
    (hval : v_c.AllValidLifetimes Γ) (he : BC.Ty.ValidLifetimes Γ e)
    (hsub : BC.Subtype D Δ.toBC Γ Α' v_c.toBC e) (hre : BC.AlphaRetarget Γ Α' A)
    (hHL : v_c.HiddenLive Γ) (hAD : v_c.AnchorsDead Γ) :
    ∃ v_c', Subtype D Δ Γ A Λ v_c v_c' ∧ v_c'.toBC = e ∧ v_c'.WellFormed D Δ Γ A ∧
      v_c'.AllValidLifetimes Γ ∧ v_c.ResKept v_c' := by
  obtain ⟨v₁, hs, hto, hw, hv, hk⟩ :=
    Value.actLiftContent_m117C hD hΛ hwf hval he hsub hre hHL hAD
  obtain ⟨hw', hs'⟩ := Value.strictify hD hw hv (hs.strictIslands hwf.strictIslands)
  refine ⟨v₁.strictView, .transRule hs (hs' _), ?_, hw', Value.strictView_allLive hv, ?_⟩
  · rw [Value.strictView_toBC, hto]
  · exact Value.ResKept.trans hk.2.1 (Value.resKept_strictView v₁)

/-- **The content lift to an erasure of the content's own view** (round m117C, proved): the form
    ACT-LIFT uses. From the activation guard `v_c.toBC ≤ e` at an index retargeting to the
    content's value index `A`, guided erasure (`BC.Subtype.guidedErasure_self`) gives an erasure
    `e₀` of `v_c.toBC` at `A` with `e₀ ≤ e` at `∅`; `e₀` mentions no lifetime the content does
    not (so no validity premise on `e`), and the content is an LLBCα subtype, at `A`, of a
    strictly well-formed `v_c'` with view exactly `e₀`. The view of `v_c'` only differs from the
    content's by dropped shared loans (and unfolded structures): borrow lifetimes and promises
    are untouched, and `e₀ ≤ v_c.toBC` at every index (`BC.SnapErasure.le`). -/
theorem Value.actLiftContentErase_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α' A : BC.LftSet}
    {Λ : Finset LoanId} {v_c : Value} {e : BC.Ty} (hD : D.WellFormed)
    (hΛ : v_c.loanSet ⊆ Λ) (hwf : v_c.WellFormed D Δ Γ A)
    (hval : v_c.AllValidLifetimes Γ)
    (hsub : BC.Subtype D Δ.toBC Γ Α' v_c.toBC e) (hre : BC.AlphaRetarget Γ Α' A)
    (hHL : v_c.HiddenLive Γ) (hAD : v_c.AnchorsDead Γ) :
    ∃ (v_c' : Value) (e₀ : BC.Ty), Subtype D Δ Γ A Λ v_c v_c' ∧ v_c'.toBC = e₀ ∧
      v_c'.WellFormed D Δ Γ A ∧ v_c'.AllValidLifetimes Γ ∧ v_c.ResKept v_c' ∧
      BC.SnapErasure D Γ A v_c.toBC e₀ ∧ BC.Subtype D Δ.toBC Γ ∅ e₀ e := by
  have hwBC : v_c.toBC.WellFormed D Δ.toBC := (hwf.weak hD).toBCWF
  obtain ⟨e₀, hE, hs0⟩ := (hsub.retarget_alpha hre).guidedErasure_self hD hwBC
  have hv0 : BC.Ty.ValidLifetimes Γ e₀ :=
    hE.allValidLifetimes Γ (toBC_allLiveH (hwf.weak hD) (Value.AllValidLifetimesH.of_valid hval)
      rfl)
  obtain ⟨v_c', hs, hto, hw, hv, hk⟩ :=
    Value.actLiftContentStrict_m117C hD hΛ hwf hval hv0 (hE.sound hD hwBC)
      BC.AlphaRetarget.same hHL hAD
  exact ⟨v_c', e₀, hs, hto, hw, hv, hk, hE, hs0⟩

/-! ## The stack of materialized loans

The wraps of ACT-LIFT for a list `L` of (fresh loan id, lifetime) pairs: the value, its view, the
value index below, the LLBCα subtyping, the BC re-check and the alignment. -/

/-- Proof-only (round m117C): the node wrapped in the visible shared loans of `L`, outermost
    first. -/
def Value.shrWrap_m117C : List (LoanId × Option Lifetime) → Value → Value
  | [], w => w
  | (ℓ, γ) :: L, w => .shrLoan true ℓ γ (Value.shrWrap_m117C L w)

/-- Proof-only (round m117C): the view of the wrapped node. -/
def shrWrapTy_m117C : List (LoanId × Option Lifetime) → BC.Ty → BC.Ty
  | [], τ => τ
  | (_, γ) :: L, τ => .shrLoan γ (shrWrapTy_m117C L τ)

/-- Proof-only (round m117C): the value index below the wraps. -/
def shrWrapIdx_m117C : List (LoanId × Option Lifetime) → BC.LftSet → BC.LftSet
  | [], Α => Α
  | (_, γ) :: L, Α => shrWrapIdx_m117C L (insert γ Α)

/-- Proof-only (round m117C): the loan set below the wraps. -/
def shrWrapLoans_m117C : List (LoanId × Option Lifetime) → Finset LoanId → Finset LoanId
  | [], Λ => Λ
  | (ℓ, _) :: L, Λ => shrWrapLoans_m117C L (insert ℓ Λ)

/-- Proof-only (round m117C): the ids of `L` are pairwise distinct and fresh for `Λ`. -/
def shrWrapFresh_m117C : List (LoanId × Option Lifetime) → Finset LoanId → Prop
  | [], _ => True
  | (ℓ, _) :: L, Λ => ℓ ∉ Λ ∧ shrWrapFresh_m117C L (insert ℓ Λ)

theorem Value.shrWrap_toBC_m117C : ∀ (L : List (LoanId × Option Lifetime)) (w : Value),
    (Value.shrWrap_m117C L w).toBC = shrWrapTy_m117C L w.toBC
  | [], _ => rfl
  | (ℓ, γ) :: L, w => by
      simp only [Value.shrWrap_m117C, shrWrapTy_m117C, Value.toBC, Value.shrWrap_toBC_m117C L w]

/-- The index below the wraps holds the index above and every lifetime of `L`. -/
theorem mem_shrWrapIdx_m117C : ∀ (L : List (LoanId × Option Lifetime)) (Α : BC.LftSet)
    (γ : Option Lifetime), (γ ∈ Α ∨ ∃ p ∈ L, p.2 = γ) → γ ∈ shrWrapIdx_m117C L Α
  | [], _, _, h => by
      rcases h with h | ⟨p, hp, -⟩
      · exact h
      · cases hp
  | (ℓ, γ') :: L, Α, γ, h => by
      refine mem_shrWrapIdx_m117C L (insert γ' Α) γ ?_
      rcases h with h | ⟨p, hp, rfl⟩
      · exact .inl (Finset.mem_insert_of_mem h)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl (Finset.mem_insert_self _ _)
        · exact .inr ⟨p, hp, rfl⟩

/-- **The wraps are one LLBCα subtyping** (round m117C): if the node is a subtype of `w` at the
    index and loan set below the wraps, it is a subtype of the wrapped `w` above them
    (Subtype-SharedLoan-Right at each loan; the ids fresh and not loans of the node). -/
theorem Subtype.shrWrap_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx} {N w : Value} :
    ∀ (L : List (LoanId × Option Lifetime)) (Α : BC.LftSet) (Λ : Finset LoanId),
      shrWrapFresh_m117C L Λ → (∀ p ∈ L, p.1 ∉ N.loanSet) →
      Subtype D Δ Γ (shrWrapIdx_m117C L Α) (shrWrapLoans_m117C L Λ) N w →
      Subtype D Δ Γ Α Λ N (Value.shrWrap_m117C L w)
  | [], _, _, _, _, h => h
  | (ℓ, γ) :: L, Α, Λ, hf, hn, h =>
      Subtype.shrLoanRight rfl rfl hf.1 (hn (ℓ, γ) List.mem_cons_self) (fun hv => by cases hv)
        (by
          simp only [if_true]
          exact Subtype.shrWrap_m117C L (insert γ Α) (insert ℓ Λ) hf.2
            (fun p hp => hn p (List.mem_cons_of_mem _ hp)) h)

/-- **The re-check of the wraps from the state's relation** (round m117C): if `τ ≤ t`
    (trans-free) at `Α` and every lifetime of `L` is below a member of `Α`, the wrapped view is
    below `t` at `Α` (Subtype-SharedLoan-Subsumed at each loan). -/
theorem shrWrapTy_subtypeTF_m117C {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ t : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α τ t) :
    ∀ (L : List (LoanId × Option Lifetime)),
      (∀ p ∈ L, ∃ δ ∈ Α, BC.LftLe Γ p.2 δ) → BC.SubtypeTF D Δ Γ Α (shrWrapTy_m117C L τ) t
  | [], _ => h
  | (ℓ, γ) :: L, hL => by
      obtain ⟨δ, hδ, hle⟩ := hL (ℓ, γ) List.mem_cons_self
      exact BC.SubtypeTF.shrWrapSubsumed_m117C hδ hle
        (shrWrapTy_subtypeTF_m117C h L fun p hp => hL p (List.mem_cons_of_mem _ hp))

/-- **After the wraps the content's value index covers the derivation's filtered index** (round
    m117C): if every non-dead member of the derivation's index `Αn` is a lifetime of `L` and the
    current lifetime is below the initial one, `filterLe α Αn` retargets to the content's value
    index below the wraps. -/
theorem shrWrapIdx_align_m117C {Γ : BC.LftCtx} {Αn V : BC.LftSet} {α : Option Lifetime}
    {α₀ : Lifetime} (L : List (LoanId × Option Lifetime))
    (hL : ∀ γ ∈ Αn, BC.LftDead Γ γ ∨ ∃ p ∈ L, p.2 = γ) (hle : BC.LftLe Γ α (some α₀)) :
    BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ α Αn)
      (BC.LftSet.filterLe Γ (some α₀) (shrWrapIdx_m117C L V)) :=
  BC.AlphaRetarget.filterLe_m117C
    (BC.AlphaRetarget.insertMembers_m117C fun γ hγ =>
      (hL γ hγ).imp id fun hp => mem_shrWrapIdx_m117C L V γ (.inr hp)) hle

/-! ## The rewrite class without the borrow side condition

`Env.foldFieldRewrite_reorg_at_m109C` asked that every borrow read in the new node be read in the
old one (`hxr`), only to get the borrow linkage of the new binding. The linkage follows from the
LLBCα subtyping of the binding itself (`Subtype.linked`), so the side condition is not needed:
a rewrite whose new node RETYPES borrows (the transported content of ACT-LIFT) is still a
`Reorg-Subtype` with the usual bundle. Round m121D moved round m117C's proof into
`HidingShapesIdx111At.lean` (`Env.foldFieldRewrite_reorg_at_m109C`,
`Env.FoldFieldRewriteAt_m109C.reorg`, `.keepsEC` no longer take `hxr`) and dropped `hxr` from the
class constructor `Env.RealStepClass_m75D.rewriteAt`; the copies `…_lift_m117C` of this file were
removed. -/

/-- **A rewrite at the actual loan set keeps the EC invariant without the side condition on
    borrows** (round m117C; F‴ₕ field since round m121D): `Env.FoldFieldRewriteAt_m109C.keepsEC`
    (which no longer asks `hxr`). What is asked of the new node: its fold anchors (`hanc`), the
    unreserved loans kept (`hkept`), and the EC field F‴ₕ (`Env.FksViewHidUnprot_m112D`) of the
    target. -/
theorem Env.FoldFieldRewriteAt_m109C.keepsEC_lift_m117C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u) (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  h.keepsEC hI hanc hkept hfva

/-- **The same, with F‴ₕ of the target from the rider** (round m121D, proved): a rewrite at the
    actual loan set whose new node meets the relaxed rider (round m126D: at F‴ₕ's contexts,
    `Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u`; round m119D's `Value.MbFoldBack_m119D N u`
    with the borrow contents' typings transported)
    keeps the EC `sim_inv` (F‴ₕ by `Env.FoldFieldRewriteAt_m109C.fksViewHid_m119D`, the hidden
    lifetimes and anchors from the `Reorg` bundle). It is the class step `rewriteAt`. -/
theorem Env.FoldFieldRewriteAt_m109C.keepsEC_liftR_m121D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  have hst : Env.RealStepClass_m75D D Δ Γ Ω Ω' := .rewriteAt h hanc hkept hmb
  Env.RealStepClass_m75D.keepsEC_m77B hI hst (Env.RealStepClass_m75D.fksViewHid_m119D hI hst)

/-! ## The pass and the row without the two BC replay hypotheses (round m121D)

Round m117C's `hvar` part (`Env.RealStepClass_m75D.varFrozen_m117C`, `Env.VarRel_m117C`, the pass
with the side invariant kept, the row twins `…_m117C`) is superseded by round m119D's
(`Env.RealStepClass_m75D.varBack_m119D`, `Env.callRealizeECI_of_order_m119D`,
`Env.callRealizeAtI_m119D`, `Env.callRealize_m119D`) and was dropped at the merge (round m121D).
What remains of round m117C here: the two BC replay hypotheses of `Env.callRealize_m119D` are
theorems (`BC.forgetReplayStruct_m117C`, `BC.coreReplayWF_m117C`), so the pass and the row rest on
`Env.FoldOpen_m116C` only. -/

/-- **The realization pass from `Env.FoldOpen_m116C` only** (round m121D, proved; the final pass
    `Env.callRealize_m121D` of `HidingShapesActLift121.lean` also closes `act`):
    `Env.callRealize_m119D` with its two pure-BC hypotheses discharged by round m117C's theorems
    (`BC.forgetReplayStruct_m117C`, `BC.coreReplayWF_m117C`; the declarations are well formed by
    the start state's `sim_inv`). Hypothesis left: `hO` — `Env.FoldOpen_m116C` at the EC states of
    the run related to the start: `hideNt` (`Env.HideNtUnc_m116C`), `botStruct`
    (`Env.BotStructUnc_m116C`, both kinds), `act` (`Env.ActRes_m116C`, both kinds); all
    TRUE-argued (verdicts in `Env.FoldOpen_m116C`'s docstring). -/
theorem Env.callRealizeFO_m121D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m116C D Δ Γ Ω) :
    Env.CallRealizeECI_m119D D Δ Γ (Env.VarBack_m119D Ω₀) Ω₀ := by
  intro hinv
  have hD : D.WellFormed := hinv.realState_m68D.1.declsWf
  exact Env.callRealize_m119D (BC.forgetReplayStruct_m117C hD) (BC.coreReplayWF_m117C hD) hO hinv

/-- **The row `Env.SimKitOpen.callRealize_m106I` from `Env.FoldOpen_m116C` ONLY** (round m121D,
    proved): the conclusion of the row from `Env.callRealizeFO_m121D`; superseded by
    `Env.SimInvariant.callRealize_of_m121D_m121D` (`HidingShapesActLift121.lean`), which closes
    `act`. Hypothesis: `hO` — `Env.FoldOpen_m116C` (`hideNt`:
    `Env.HideNtUnc_m116C`; `botStruct`: `Env.BotStructUnc_m116C`, both kinds; `act`:
    `Env.ActRes_m116C`, both kinds), asked at the EC states of the run related to the start.
    No longer asked: `hkeep`, the side invariant, `hvar` (round m119D); the two pure-BC replay
    hypotheses `BC.ForgetReplayStruct_m101C`, `BC.CoreReplayWF_m91D` (round m117C's theorems,
    wired here). Supersedes `Env.SimInvariant.callRealize_of_m119D_m119D` (kept). -/
theorem Env.SimInvariant.callRealize_of_fo_m121D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hO : ∀ Ω₁, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → Env.RealRel_m68D Ω Ω₁ →
      Env.FoldOpen_m116C D Δ Γ Ω₁)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  obtain ⟨Ω', hr, hec, hHR, hPR, hto, hhid, hanc, hout, -, -, hvb⟩ :=
    Env.callRealizeFO_m121D hO h.toEC_m90I
  exact ⟨Ω', hr, hec.toSim_m68D, hec.loansLandedHS.toOld hHR, hec.promiseLandedHS.toOld hPR,
    hto, hhid, hanc, hout, hvb.frozen⟩

end BorrowCheck.LLBCA

end
