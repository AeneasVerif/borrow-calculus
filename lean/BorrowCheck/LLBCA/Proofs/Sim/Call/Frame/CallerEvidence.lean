module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandingSourcePhase
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DyingLoans
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-!
# Endable evidence at a caller position of the cleanup run (round 34)

`reports/bc3-atk-landing.md` §G-OUT: the give-backs E2 at the step's source does not cover
(`Call.Env.GiveBackOpen_oft`) land at caller positions (X1), where the node read at the written
place has endable evidence in `Ξh`, from the run-carried `outer_revealed_covered`
(`Env.OuterRevealedCoveredAt`):
* an anonymous binding is forgettable (`anon_droppable`, every frame);
* below a node whose BC view is forgettable in `Ξh`, by that forgettability
  (`Env.ReorgInvariant.cover_evidenceH`);
* below a forgettability source, by its forgettability (`forgetSource_evidenceH`);
* below a `var` (a frozen value), by its endability (`Value.Endable.of_wellFormed_frozen`);
* below a content container, `outer_revealed_covered` gives a forgettable ancestor — the node
  being a dying hard head or an escaped cycle entry at an invisible path;
* a visible caller path is excluded by the caller (`outer_frozen`, `OuterCycleFree`).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The first forgettability source crossed by a read that is not forget-free. -/
theorem Read.firstForgetSource_ce : ∀ {P : PathElems} {v u : Value}, Read v P u →
    ¬ v.ForgetFreeAlong P →
    ∃ P₁ e P₂ y c, P = P₁ ++ e :: P₂ ∧ Read v P₁ y ∧ y.forgetSourceAt e = some c ∧
      Read c P₂ u
  | [], _, _, _, h => absurd trivial h
  | e :: P, v, u, hr, h => by
      obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp hr
      cases hs : v.forgetSourceAt e with
      | some c' =>
          have hc' := Value.childAt_of_forgetSourceAt hs
          rw [hc] at hc'
          obtain rfl := Option.some.inj hc'
          exact ⟨[], e, P, v, c, rfl, .base rfl rfl, hs, hcu⟩
      | none =>
          have hnf : ¬ c.ForgetFreeAlong P := fun hf => h ⟨hs, fun c'' hc'' => by
            rw [hc] at hc''
            obtain rfl := Option.some.inj hc''
            exact hf⟩
          obtain ⟨P₁, e', P₂, y, c₂, rfl, hy, hs', hc₂⟩ := Read.firstForgetSource_ce hcu hnf
          exact ⟨e :: P₁, e', P₂, y, c₂, rfl, Read.cons_iff.mpr ⟨c, hc, hy⟩, hs', hc₂⟩

/-- **Endable evidence at a caller position** (`reports/bc3-atk-landing.md` §G-OUT): a node
    other than a mutable borrow, read in a frame outside the current one, which at a named
    binding is at an invisible path and is a dying hard head or an escaped cycle entry
    (`hob`, the trigger of `outer_revealed_covered`), has endable evidence in `Ξh`. -/
theorem Env.ReorgInvariant.callerEvidence_ce {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω_r : BC.Env} (hri : Env.ReorgInvariant D Δ Γs Alpha Ω_r Ω)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
      (Env.hctx (Γs.kill Alpha) Ω) Ω)
    {π : Path} {u : Value} (hn : EnvRead Ω π u) (hpos : Ω.curFrame.bindings.length ≤ π.pos)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hob : ∀ x root, Ω.bindings[π.pos]? = some (BC.Binder.named x, root) →
      Read root π.projs u → ¬ root.VisibleAlong π.projs ∧
        ((∃ a ∈ u.hardInitLfts, a ∉ (Γs.kill Alpha).frozen ∧ a ∉ Ω.hidden) ∨
          u.EscapedAt root π.projs)) :
    u.EndableEvidence D Δ (Env.hctx Γs Ω) (Env.hctx Γs Ω) (Alpha.filter (· ∉ Ω.hidden)) := by
  have hD := hri.wellFormed.declsWf
  obtain ⟨pos, Q⟩ := π
  cases hn with
  | @base root hlook hread =>
      obtain ⟨binding, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      have hmem : binding ∈ Ω.bindings := List.mem_of_getElem? hget
      have hrootRead : EnvRead Ω ⟨pos, []⟩ root := EnvRead.base hlook (Read.base rfl rfl)
      obtain ⟨binder, root'⟩ := binding
      change root' = root at hroot
      subst root'
      have henvAt : ∀ {P : PathElems} {w : Value}, Read root P w → EnvRead Ω ⟨pos, P⟩ w :=
        fun h => .base hlook h
      cases binder with
      | anon =>
          exact hri.read_evidenceH hrootRead (.forgettable rfl
            (by rw [hri.killSet_hidden]; exact BorrowCheck.BC.Ctx.Le.refl _)
            (hri.anonDroppable (b := .anon) (v := root) hmem rfl)) hread
      | named x =>
          obtain ⟨hnv, htrig⟩ := hob x root hget hread
          have hmemO : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
            Env.mem_outFrames_bindings_iff.mpr ⟨pos, hpos, hget⟩
          by_cases hfp : ∃ Q₁ Q₂ w, Q = Q₁ ++ Q₂ ∧ Read root Q₁ w ∧
              ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γs.kill Alpha) Ω) Α inside
                w.toBC
          · obtain ⟨Q₁, Q₂, w, rfl, hw, Α, inside, hf⟩ := hfp
            obtain ⟨w', hw', hwu⟩ := Read.split hread
            obtain rfl := Read.det hw hw'
            exact hri.cover_evidenceH (henvAt hw) hwu (.inr ⟨Α, inside, hf⟩)
          by_cases hff : root.ForgetFreeAlong Q
          · rcases Read.visibleAlong_cover' hread with
              hQv | ⟨Q₀, e, R, y, c, rfl, hQ₀, hy, hyc, hyv, hcR⟩
            · exact absurd hQv hnv
            have hfe := Value.ForgetFreeAlong.at hff hy
            have hc : Read root (Q₀ ++ [e]) c :=
              hy.append (Read.cons_iff.mpr ⟨c, hyc, .base rfl rfl⟩)
            have hcR' : Read c R u := hcR
            rcases Value.visibleBlocked_cases hyc hyv with
              ⟨name, rfl⟩ | htc | ⟨α₀', α', τ_f, τs, rfl⟩ |
                ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ |
                ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
                ⟨_, _, _, rfl⟩
            · obtain ⟨Α, hwfy⟩ := (hri.wellFormed.bindingsWf _ hmem).read hy hD
              obtain ⟨τ, -, hwc, -, hfz, -⟩ := hwfy
              have hend : c.Endable D Δ
                  ((Env.hctx Γs Ω).kill (Alpha.filter (· ∉ Ω.hidden))) :=
                Value.Endable.of_wellFormed_frozen
                  (by rw [← hri.killSet_hidden, hri.groupH.killSet_frozen]) hwc hfz hri.groupH
              exact hri.read_evidenceH (henvAt hc) (.endable rfl hend) hcR'
            · by_cases hmc : y.IsContentContainer
              · obtain ⟨R₁, R₂, w, rfl, hR₁, Α', inside, hfw⟩ :=
                  horc x root Q₀ e R y c u hmemO hQ₀ hy hmc hyc hcR hff hmb htrig
                exact absurd ⟨Q₀ ++ e :: R₁, R₂, w, by simp,
                  hy.append (Read.cons_iff.mpr ⟨c, hyc, hR₁⟩), Α', inside, hfw⟩ hfp
              · obtain ⟨Α, hwfy⟩ := (hri.wellFormed.bindingsWf _ hmem).read hy hD
                exact absurd (Value.IsTypedContainer.isContentContainer htc hwfy hyc hyv) hmc
            · cases e with
              | loan => simp [Value.forgetSourceAt] at hfe
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
            · cases e with
              | loan => simp [Value.forgetSourceAt] at hfe
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
            · cases e with
              | loan => simp [Value.forgetSourceAt] at hfe
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyc
            · cases e with
              | bot => simp [Value.forgetSourceAt] at hfe
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyc
            · cases e with
              | bot => simp [Value.forgetSourceAt] at hfe
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyc
            · cases e with
              | bot => simp [Value.forgetSourceAt] at hfe
              | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyc
          · obtain ⟨Q₁, e, Q₂, y, c, rfl, hy, hsrc, hcu⟩ := Read.firstForgetSource_ce hread hff
            have hc : Read root (Q₁ ++ [e]) c := hy.append
              (Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hsrc, .base rfl rfl⟩)
            exact hri.read_evidenceH (henvAt hc) (hri.forgetSource_evidenceH (henvAt hy) hsrc) hcu

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The facts of a give-back step read at its landing place, in the step's source: the frames keep
    their lengths; a virtual mutable loan or a reserved borrow read there has a dead initial
    lifetime; a cyclic mutable loan read there has its borrow at a disjoint place. -/
theorem Env.GiveBackLast_oft.facts_ce {Γ : BC.LftCtx} {Ω Ω' Ω₁ : Env} {π : Path} {nv : Value}
    (hgb : Env.GiveBackLast_oft D Δ Γ Ω Ω' Ω₁ π nv) :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length ∧
    (∀ {α₀ α : Lifetime} {v : Value} {τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Γ (some α₀)) ∧
    (∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty}, EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ π_b v, EnvRead Ω π_b v ∧ v.mutBorrowId = some ℓ ∧ Path.Disjoint π_b π) ∧
    (∀ {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
      {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty},
      EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) → BC.LftDead Γ (some α₀)) := by
  cases hgb with
  | mutBorrowKill _ hl _ _ _ hw₀ _ _ _ hw₁ =>
      exact ⟨hw₁.curFrame_length.trans hw₀.curFrame_length, (fun h => by cases EnvRead.det h hl),
        (fun h => by cases EnvRead.det h hl), (fun h => by cases EnvRead.det h hl)⟩
  | virtualMutLoan hl hd _ _ _ _ hw =>
      refine ⟨hw.curFrame_length, fun h => ?_, (fun h => by cases EnvRead.det h hl),
        (fun h => by cases EnvRead.det h hl)⟩
      cases EnvRead.det h hl
      exact hd
  | pinnedMutBorrowKill _ hl _ _ _ hw₀ _ _ _ hw₁ =>
      exact ⟨hw₁.curFrame_length.trans hw₀.curFrame_length, (fun h => by cases EnvRead.det h hl),
        (fun h => by cases EnvRead.det h hl), (fun h => by cases EnvRead.det h hl)⟩
  | cyclicMutBorrow hb hl hdisj hw₀ _ _ _ hw₁ =>
      refine ⟨hw₁.curFrame_length.trans hw₀.curFrame_length, (fun h => by cases EnvRead.det h hl),
        fun h => ?_, (fun h => by cases EnvRead.det h hl)⟩
      cases EnvRead.det h hl
      exact ⟨_, _, hb, by simp [Value.mutBorrowId], hdisj⟩
  | resBorrowActivate _ hb hd _ _ _ _ _ _ _ _ _ _ _ hw₀ hw₁ =>
      refine ⟨hw₁.curFrame_length.trans hw₀.curFrame_length, (fun h => by cases EnvRead.det h hb),
        (fun h => by cases EnvRead.det h hb), fun h => ?_⟩
      cases EnvRead.det h hb
      exact hd
  | cyclicResBorrow _ hb _ _ _ _ hw₀ hw₁ =>
      exact ⟨hw₁.curFrame_length.trans hw₀.curFrame_length, (fun h => by cases EnvRead.det h hb),
        (fun h => by cases EnvRead.det h hb), (fun h => by cases EnvRead.det h hb)⟩
  | cyclicResBorrowMutReturn hl _ _ _ _ _ _ _ _ _ hw =>
      exact ⟨hw.curFrame_length, (fun h => by cases EnvRead.det h hl),
        (fun h => by cases EnvRead.det h hl), (fun h => by cases EnvRead.det h hl)⟩

/-- **Endable evidence at the landing place of an open give-back at a caller position**
    (`reports/bc3-atk-landing.md` §G-OUT; the former row `Env.OuterTouchOpen.landingOpen`): the
    node read there is a virtual mutable loan or a reserved borrow with a dead initial lifetime
    (invisible by `outer_frozen`), or a cyclic mutable loan or cyclic reserved borrow (invisible by
    `OuterCycleFree`), each an escaped cycle entry — a cyclic mutable loan's borrow is at a
    disjoint place, the only one of its identifier — so `Env.ReorgInvariant.callerEvidence_ce`
    applies. -/
theorem Env.GiveBackOpen_oft.evidence_ce {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' Ω₁ : Env} {Ω_r : BC.Env} {π : Path} {nv : Value}
    (hri : Env.ReorgInvariant D Δ Γs Alpha Ω_r Ω) (hfacts : Env.PhaseOuterFacts D Δ Γs Alpha Ω)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γs.kill Alpha) Ω.hidden
      (Env.hctx (Γs.kill Alpha) Ω) Ω)
    (hop : Env.GiveBackOpen_oft D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω Ω' Ω₁ π nv)
    (hcaller : Ω'.curFrame.bindings.length ≤ π.pos) {n : Value} (hn : EnvRead Ω π n) :
    n.EndableEvidence D Δ (Env.hctx Γs Ω) (Env.hctx Γs Ω) (Alpha.filter (· ∉ Ω.hidden)) := by
  obtain ⟨-, hof, hC, -⟩ := hfacts
  have hgb : Env.GiveBackLast_oft D Δ (Env.hctx (Γs.kill Alpha) Ω) Ω Ω' Ω₁ π nv := by
    cases hop with
    | virtualMutLoan hgb _ => exact hgb
    | cyclicMutLoan hgb _ => exact hgb
    | cyclicResBorrow hgb _ _ => exact hgb
    | resBorrowLive hgb _ _ => exact hgb
  obtain ⟨hlen, hvml, hcml, hrb⟩ := hgb.facts_ce
  have hpos : Ω.curFrame.bindings.length ≤ π.pos := hlen ▸ hcaller
  /- a dying initial lifetime is neither frozen nor hidden, and not at a visible caller path -/
  have hdying : ∀ {a : Lifetime}, a ∈ n.initLfts → a ∈ n.hardInitLfts →
      BC.LftDead (Env.hctx (Γs.kill Alpha) Ω) (some a) →
      ∀ x root, Ω.bindings[π.pos]? = some (BC.Binder.named x, root) → Read root π.projs n →
        ¬ root.VisibleAlong π.projs ∧
          ((∃ a ∈ n.hardInitLfts, a ∉ (Γs.kill Alpha).frozen ∧ a ∉ Ω.hidden) ∨
            n.EscapedAt root π.projs) :=
    fun hai hah hd x root hget hrd => ⟨fun hvis => hd.not_live
      (hri.outer_visible_initLfts_live hof hpos hget hrd ⟨x, root, hget, hvis⟩ _ hai),
      .inl ⟨_, hah, dying_not_frozen_hidden hri.group hd⟩⟩
  /- a cycle entry is not at a visible caller path -/
  have hcyc : ∀ x root, Ω.bindings[π.pos]? = some (BC.Binder.named x, root) →
      Read root π.projs n → n.isCycleEntry = true → ¬ root.VisibleAlong π.projs :=
    fun x root hget hrd hce hvis => by
      have hlk : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
      have := hC.read (π := ⟨π.pos, π.projs⟩) (.base hlk hrd) ⟨x, root, hget, hvis⟩
        (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
      rw [hce] at this
      exact Bool.noConfusion this
  cases hop with
  | virtualMutLoan _ hl =>
      cases EnvRead.det hn hl
      exact hri.callerEvidence_ce horc hn hpos (fun _ _ _ _ _ _ h => by cases h)
        (hdying (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) (hvml hl))
  | cyclicMutLoan _ hl =>
      cases EnvRead.det hn hl
      obtain ⟨π_b, v_b, hb, hid_b, hdisj⟩ := hcml hl
      refine hri.callerEvidence_ce horc hn hpos (fun _ _ _ _ _ _ h => by cases h)
        fun x root hget hrd => ⟨hcyc x root hget hrd rfl,
          .inr (.inr ⟨_, rfl, fun S T y hPS _ hy hid => ?_⟩)⟩
      have hlk : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
      have he := hri.wellFormed.borrowUnique hb
        (show EnvRead Ω ⟨π.pos, S⟩ y from .base hlk hy) hid_b hid
      subst he
      exact hdisj.1 ⟨rfl, ⟨T, hPS.symm⟩⟩
  | cyclicResBorrow _ hb _ =>
      cases EnvRead.det hn hb
      exact hri.callerEvidence_ce horc hn hpos (fun _ _ _ _ _ _ h => by cases h)
        fun x root hget hrd => ⟨hcyc x root hget hrd rfl, .inr (.inl rfl)⟩
  | resBorrowLive _ hb _ =>
      cases EnvRead.det hn hb
      exact hri.callerEvidence_ce horc hn hpos (fun _ _ _ _ _ _ h => by cases h)
        (hdying (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) (hrb hb))

end BorrowCheck.LLBCA.Call

end
