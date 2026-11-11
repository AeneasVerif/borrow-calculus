module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.CyclicRevealed

/-!
# The carried covers across a checked refinement

`Env.RevealPayload` across the steps of `Refine` (the refinements of a `match`), at any depth: the
proof of `Env.OuterRevealedCovered.checkedView`, with the tracked lifetimes given by a set. The
physical steps write in the current frame; the initial-view steps swap a shared borrow for one
with the same BC view; the current-view steps write a shared borrow off the typed containers; the
cyclic steps relate a binding node by node (`Env.RevealPayload.cyclicRepr`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **The carried covers across a write off the typed containers**
    (`Env.OuterRevealedCovered.write_offContainers`). -/
theorem Env.RevealPayload.write_offContainers {D : BC.DeclCtx} {Δ : TyVarCtx}
    {G : BC.LftCtx} {F : Finset Lifetime} {Ω : Env} {i : Nat} {root root' n nv : Value}
    {P : PathElems} (h : Env.RevealPayload D Δ G F Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root')
    (hnc : ∀ Q y, Q <+: P → Read root Q y → ¬ y.IsContentContainer)
    (hleaf : ¬ nv.IsContentContainer ∧ ∀ e, nv.childAt e = none)
    (hnleaf : ∀ e, n.childAt e = none) :
    Env.RevealPayload D Δ G F (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotext : ¬ P <+: Q₀ := by
    rintro ⟨S, rfl⟩
    obtain ⟨m, hm, hmS⟩ := hy'.split
    have hmn : m = nv := Read.det hm hw.readback
    subst hmn
    cases S with
    | nil => exact hleaf.1 ((Read.det hmS (.base rfl rfl)) ▸ hct)
    | cons e₁ S =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmS
        rw [hleaf.2] at hd
        cases hd
  have hnotpre : ¬ Q₀ <+: P := by
    intro hQP
    obtain ⟨y, hy, hyy⟩ := Write.read_back_swap hw hr (fun e => by rw [hleaf.2, hnleaf]) hy'
    rcases hyy with rfl | ⟨hQ, -⟩ | ⟨T, hT, -, hwT⟩
    · exact hnc Q₀ y' hQP hy hct
    · exact hnotext (hQ ▸ List.prefix_refl Q₀)
    · cases T with
      | nil => exact hT rfl
      | cons e₁ T => exact hnc Q₀ y hQP hy ((hwT.isContentContainer_cons).mp hct)
  have hd : PathElems.Disjoint P Q₀ := ⟨hnotext, hnotpre⟩
  have hy₀ : Read root Q₀ y' := (Write.read_disjoint_value hw hd).mp hy'
  have hvis₀ : root.VisibleAlong Q₀ :=
    (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hnotext ⟨e' :: S, hS.symm⟩)).mp hvis
  have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: R) :=
    Write.forgetFreeAlong_back_above hw (fun e' S hS => (hd.append_right (e :: R)).1
      ⟨e' :: S, hS.symm⟩) hfree
  exact h x root Q₀ e R y' c' u' hmem₀ hvis₀ hy₀ hct hyc hu hfree₀ hmb hob

/-- **The carried covers across a cyclic representation** of a binding
    (`Env.OuterRevealedCovered.cyclicRepr`), the covers typed in a context `G` equivalent to the
    context `Γh` of the representation. -/
theorem Env.RevealPayload.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {G Γh : BC.LftCtx}
    {F : Finset Lifetime} {Ω : Env} {i : Nat} {v v' : Value} (h : Env.RevealPayload D Δ G F Ω)
    (hD : D.WellFormed) (hl : Ω.lookup i = some v)
    (hwf : ∃ Α a, v.WellFormed D Δ Γh Α a)
    (hwf' : ∃ Α a, v'.WellFormed D Δ Γh Α a)
    (hanc : v'.AnchorsHidden)
    (hrel : LLBCA.CyclicRepr D Δ Γh v v')
    (hob : LLBCA.CyclicRepr.OrdinaryBases D Δ Γh v v')
    (hG : BC.Ctx.Le Γh G) (hG' : BC.Ctx.Le G Γh) :
    Env.RevealPayload D Δ G F (Ω.update i v') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, haF⟩
  rcases Env.mem_outFrames_bindings_update Ω i v' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, haF⟩
  have hw₀ : w₀ = v := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = v' := hr'
  subst r'
  obtain ⟨Αv, av, hwv⟩ := hwf
  obtain ⟨Αv', av', hwv'⟩ := hwf'
  have hchild' : ∀ {p p' : Value} {e : PathElem} {q : Value},
      LLBCA.CyclicRepr D Δ Γh p p' → p.childAt e = some q →
      ∃ q', p'.childAt e = some q' ∧ LLBCA.CyclicRepr D Δ Γh q q' := by
    intro p p' e q hpp hq
    have hr := hpp.childAt e
    rw [hq] at hr
    cases hd : p'.childAt e with
    | none =>
        rw [hd] at hr
        cases hr
    | some d =>
        rw [hd] at hr
        cases hr with
        | some hrel => exact ⟨d, rfl, hrel⟩
  have hP' : Read v' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc', hu'⟩)
  obtain ⟨u, hu, huu⟩ := hrel.read_back hP'
  have hfree : v.ForgetFreeAlong (Q₀ ++ e :: R) :=
    Value.rel_forgetFreeAlong_back (Rel := LLBCA.CyclicRepr D Δ Γh) hchild'
      (fun hpp hf => hpp.forgetSourceAt_none hf) hrel hfree'
  have hmbu := huu.not_mutBorrow hmb'
  have hau : a ∈ u.hardInitLfts := by
    rw [← huu.hardInitLfts_eq]
    exact ha
  -- the source container: `y` itself, or the outermost folded value the target exposes
  obtain ⟨Z₀, ez, Rz, z, hPZ, hZvis, hz, hzct⟩ : ∃ Z₀ ez Rz z,
      Q₀ ++ e :: R = Z₀ ++ ez :: Rz ∧ v.VisibleAlong Z₀ ∧ Read v Z₀ z ∧
        z.IsContentContainer := by
    rcases LLBCA.CyclicRepr.visibleAlong_back_outer hrel hvis with hv |
      ⟨S₁, k, S₂, z, rfl, hv₁, hz, hzct⟩
    · obtain ⟨y, hy, hyy⟩ := hrel.read_back hy'
      exact ⟨Q₀, e, R, y, rfl, hv, hy, hyy.isContentContainer_back hct'⟩
    · exact ⟨S₁, .field k, S₂ ++ e :: R, z, by simp, hv₁, hz, hzct⟩
  rw [hPZ] at hu hfree
  obtain ⟨z₁, hz₁, hzu⟩ := hu.split
  have hzz : z₁ = z := Read.det hz₁ hz
  subst z₁
  obtain ⟨cz, hzc, hcz⟩ := Read.cons_iff.mp hzu
  obtain ⟨R₁, R₂, w, hRz, hw, Α, inside, hf⟩ :=
    h x v Z₀ ez Rz z cz u hmem₀ hZvis hz hzct hzc hcz hfree hmbu ⟨a, hau, haF⟩
  replace hf := hf.mono hG'
  -- the source cover, lowered to the target
  have hW : Read v (Z₀ ++ ez :: R₁) w := hz.append (Read.cons_iff.mpr ⟨cz, hzc, hw⟩)
  obtain ⟨w', hw', hww⟩ := hrel.read hW
  have hf' : BC.Forgettable D Δ.toBC Γh Α inside w'.toBC :=
    BC.Forgettable.of_subtypeRecCS
      (hww.toBC_subtype (hob.subread hW hw') ((hwv.read_at hW hD).weak hD)) hf
  have hfull : Q₀ ++ e :: R = (Z₀ ++ ez :: R₁) ++ R₂ := by
    rw [hPZ, hRz]
    simp
  have hbelow : ∀ R₁', Z₀ ++ ez :: R₁ = Q₀ ++ e :: R₁' →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC G Α inside w.toBC := by
    intro R₁' hW'
    rw [hW'] at hfull hw'
    have hR : R = R₁' ++ R₂ := by simpa using hfull
    obtain ⟨y₂, hy₂, hy₂w⟩ := hw'.split
    obtain rfl : y₂ = y' := Read.det hy₂ hy'
    obtain ⟨c₂, hc₂, hcw⟩ := Read.cons_iff.mp hy₂w
    obtain rfl : c₂ = c' := Option.some.inj (hc₂.symm.trans hyc')
    exact ⟨R₁', R₂, w', hR, hcw, Α, inside, hf'.mono hG⟩
  rcases List.prefix_or_prefix_of_prefix (l₂ := Q₀ ++ [e]) (l₃ := Q₀ ++ e :: R)
      ⟨R₂, hfull.symm⟩
      ⟨R, by simp⟩ with hle | hle
  · rcases List.prefix_concat_iff.mp hle with heq | ⟨Dp, hQ⟩
    · exact hbelow [] (by simpa using heq)
    -- the cover lies at or above `y'`: its forgettability descends to the content of `y'`
    rw [← hQ] at hvis hy'
    have hvisw : w'.VisibleAlong Dp := Value.visibleAlong_append_read hvis hw'
    obtain ⟨y₂, hy₂, hwy⟩ := hy'.split
    obtain rfl : y₂ = w' := Read.det hy₂ hw'
    obtain ⟨Α₁, inside₁, hf₁⟩ := Value.toBC_forgettable_visibleAlong hD
      ⟨_, _, hwv'.read_at hw' hD⟩ hvisw hwy hf'
    have hancy : y'.AnchorsHidden := hanc.read_visible hvis hy'
    obtain ⟨Α₂, inside₂, hf₂⟩ :=
      hct'.forgettable_child hD (hwv'.read_at hy' hD) hancy hyc' hf₁
    exact ⟨[], R, c', by simp, .base rfl rfl, Α₂, inside₂, hf₂.mono hG⟩
  · obtain ⟨R₁', hR₁'⟩ := hle
    exact hbelow R₁' (by rw [← hR₁']; simp)

/-- A checked refinement step keeps the anchor pairs (the proof of `DirectRefine.hctx_eq`). -/
theorem _root_.BorrowCheck.LLBCA.DirectRefine.anchors_iff {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') (hD : D.WellFormed) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := by
  cases h with
  | physical hlook hsub _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact Env.anchors_update_iff hlook fun p => by rw [Subtype.anchorList_eq hsub]
  | initial hlook hread _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook]
      exact Env.anchors_update_iff hlook fun p => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hread]; exact .refl _).mem_iff
  | current hlook hspine _ _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook]
      exact Env.anchors_update_iff hlook fun p => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hspine.read_target]; exact .refl _).mem_iff
  | cyclic hlook hrel hcheck _ _ _ hw =>
      rw [hw.root_eq hlook]
      obtain ⟨-, -, -, hwfv, -⟩ := id hcheck
      exact Env.anchors_update_iff hlook (hrel.anchorList_iff hD hwfv)

/-- A checked refinement keeps the anchor pairs. -/
theorem _root_.BorrowCheck.LLBCA.Refine.anchors_iff {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') (hD : D.WellFormed) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := by
  induction h with
  | refl he => rw [he]; exact fun _ => Iff.rfl
  | step hd _ ih => exact fun p => (ih p).trans (hd.anchors_iff hD p)

/-- **The carry across a rewrite of one root**, given the step on the frames at its depth. -/
theorem Env.RevealCarry.of_root {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {i : Nat} {v v' : Value} (hlook : Ω.lookup i = some v)
    (hroot : EnvWrite Ω ⟨i, []⟩ v' Ω') (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hstep : ∀ (F : Finset Lifetime) (E : Env) (j : Nat), E.lookup j = some v →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F E →
      Env.RevealPayload D Δ (Env.hctx Ξ.thaw Ω) F (E.update j v')) :
    Env.RevealCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ hk
  rw [hW]
  rcases EnvWrite.iterate_outFrames_offset (.base hlook (.base rfl rfl)) hroot k with
    heq | ⟨π', -, hq, hr', hw'⟩
  · rw [heq]
    exact hk
  · obtain ⟨hl', hwr, hE⟩ := hw'
    obtain ⟨hl'', hrd⟩ := hr'
    rw [hq] at hwr hrd
    have hv := Read.det hrd (.base rfl rfl)
    subst hv
    have hv' := Read.det hwr.readback (.base rfl rfl)
    subst hv'
    rw [hE]
    exact hstep F _ _ (hl''.symm.trans hl' ▸ hl'') hk

/-- **The carry across a step of a checked refinement.** -/
theorem Env.RevealCarry.directRefine {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.RevealCarry D Δ L Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hW : Env.hctx Γ.thaw Ω' = Env.hctx Γ.thaw Ω :=
    id (Env.hctx_congr (fun x => by rw [h.hidden_eq]) (h.anchors_iff hwf.declsWf))
  cases h with
  | physical hlook hsub _ _ hc hw hcur =>
      have hΩ := hw.root_eq hlook
      subst hΩ
      exact Env.RevealCarry.of_outFrames_eq (update_outFrames_current _ _ _ hcur)
        (fun a ha => by rwa [hc.hidden_eq hlook] at ha)
        fun p hp => (Env.anchors_update_iff hlook (fun q => by
          simp only [Subtype.anchorList_eq hsub]) p).mpr hp
  | initial hlook hr _ _ hw hc hroot =>
      refine Env.RevealCarry.of_root hlook hroot hW
        fun F E j hl hk => hk.write_leaf hl hr hw (fun _ => .reflOld (by simp [Value.toBC]))
          (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
          fun _ ⟨a, ha, _⟩ => by simp [Value.hardInitLfts] at ha
  | current hlook hspine _ _ _ hw hc hroot =>
      refine Env.RevealCarry.of_root hlook hroot hW
        fun F E j hl hk => hk.write_offContainers hl hspine.read_target hw
          (fun Q y hQ hy => hspine.not_isContentContainer (by simp [Value.IsContentContainer]) hQ hy)
          ⟨by simp [Value.IsContentContainer], fun e => by cases e with | _ => rfl⟩
          (fun e => by cases e with | _ => rfl)
  | @cyclic i v v' hlook hrel hc _ hob _ hroot =>
      obtain ⟨⟨b, old⟩, hget, hold⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hold
      subst old
      have hc' := hc
      obtain ⟨b', old', hget', hwf', -, -, -, -, -, -, hanc, -⟩ := hc'
      obtain rfl : old' = v := by
        rw [hget] at hget'
        cases hget'
        rfl
      exact Env.RevealCarry.of_root hlook hroot hW
        fun F E j hl hk => hk.cyclicRepr hwf.declsWf hl
          ⟨_, _, hwf.bindingsWf _ (List.mem_of_getElem? hget)⟩ ⟨_, _, hwf'⟩ hanc hrel hob
          (Env.hctx_le_thaw Γ Ω) (Env.hctx_thaw_le Γ Ω)

/-- **The carry across a checked refinement.** -/
theorem Env.RevealCarry.refine {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : Env.RevealCarry D Δ L Γ Ω Γ Ω' := by
  revert hinv
  induction h with
  | refl heq =>
      intro _
      subst heq
      exact Env.RevealCarry.refl _ _
  | step hstep _ ih =>
      intro hinv
      exact (Env.RevealCarry.directRefine hstep hinv).trans (ih (hstep.preserves hinv))

end BorrowCheck.LLBCA.Call

end
