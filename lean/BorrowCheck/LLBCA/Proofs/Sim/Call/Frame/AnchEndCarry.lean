module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations

@[expose] public section

/-!
# The anchor carry across one runtime step of `Reorg-EndLifetimes` (rounds m161I, m167B)

`Call.DirectReorgEnd.anchCarryP_m167B`: the field `anch` of `Env.KillCarry`
(`Call.Env.AnchCarryP_m155I`) across one `DirectReorgEnd` step, at every depth. The BC-view half
comes from the step's frame transport (as `Env.FrzCarry.of_frameTransport`); the anchor half from
m149A's per-rule preservation on the peeled roots at the binding threshold of the depth
(`DirectReorgEnd.anchOKFromP_m167B` at `n := outOffset (k + 1) Ω`), started from the carried
stored form and (C2) on the peeled outer roots of the step's source (`Call.Env.AnchCleanP_m167B`,
threaded by the run from its own per-root form, m161I's F2).
-/

namespace BorrowCheck.LLBCA

open Call (write_frames FrameTransport NamedImage)

/-! ### The same-shape borrow class (ActNORM) on the stored form (no (C2)) -/

/-- `Value.AnchOK_m149A` without (C2). -/
structure Value.AnchOK2_m167B (G : Finset Lifetime) (H : Lifetime → Lifetime → Prop)
    (root : Value) : Prop where
  direct : ∀ Q c, root.AnchorAt_m149A Q c → c.DirectOK_m149A G
  mb : ∀ Q γ v R ℓ α₀ α τ_p_0 τ_p w, root.AnchorAt_m149A Q (.fakeMutLoan γ v) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    root.PinnableAlong (H α₀) (Q ++ .loan :: .loan :: R) → α₀ ∈ G

/-- The text of `Value.AnchOK_m149A.write_same` with the (C2) bullet removed. -/
theorem Value.AnchOK2_m167B.write_same {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {root out old nt : Value} {W : PathElems}
    (h : root.AnchOK2_m167B G H) (hr : Read root W old) (hw : Write root W nt out)
    (hs : old.SameShape_m149A nt) : out.AnchOK2_m167B G H := by
  /- the structural configurations, read back -/
  have key : ∀ {Q γ v R n}, out.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R →
      Read v R n → ∃ γ₀ v₀ n₀, root.AnchorAt_m149A Q (.fakeMutLoan γ₀ v₀) ∧ v₀.StructAlong R ∧
        Read v₀ R n₀ ∧ (n₀ = n ∨ (n₀ = old ∧ n = nt) ∨ ∃ e Z, Write n₀ (e :: Z) nt n) := by
    intro Q γ v R n hA hR hn
    obtain ⟨c₀, hA₀, hrel⟩ := Value.anchorAt_back_same_m149A hr hw hs hA
    rcases hrel with rfl | ⟨-, rfl, hnt⟩ | ⟨e, Z, hWZ, hwc⟩
    · exact ⟨γ, v, n, hA₀, hR, hn, .inl rfl⟩
    · obtain ⟨γ', hγ'⟩ := hs.fml _ _ hnt.symm
      subst hγ'
      exact ⟨γ', v, n, hA₀, hR, hn, .inl rfl⟩
    · obtain ⟨v₀, rfl, hwv, rfl⟩ := Write.cons_inv_fakeMutLoan_m146D hwc
      have hrv : Read v₀ Z old := hA₀.read_inner (by rw [← hWZ]; exact hr)
      refine ⟨γ, v₀, ?_⟩
      obtain ⟨y, hy, hrel'⟩ := Write.read_back_sameChildren_m146D hrv hwv hs.child hn
      refine ⟨y, hA₀, Value.StructAlong.of_visibleAlong_m146D
        (Write.visibleAlong_back_sameVis_m146D hrv hwv hs.vis
          (Value.StructAlong.visibleAlong_m146D hR)) (Value.StructAlong.edges_m146D hR), hy, ?_⟩
      rcases hrel' with rfl | ⟨-, rfl, rfl⟩ | ⟨e', Z', -, hwy⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr ⟨e', Z', hwy⟩)
  refine ⟨?_, ?_⟩
  · intro Q c hA
    obtain ⟨c₀, hA₀, hrel⟩ := Value.anchorAt_back_same_m149A hr hw hs hA
    have hd := h.direct Q c₀ hA₀
    rcases hrel with rfl | ⟨-, rfl, rfl⟩ | ⟨e, Z, -, hwc⟩
    · exact hd
    · exact hs.direct G hd
    · exact Write.directOK_of_cons_m149A hwc G hd
  · intro Q γ v R ℓ α₀ α τ_p_0 τ_p w hA hR hn hpin
    obtain ⟨γ₀, v₀, n₀, hA₀, hR₀, hn₀, hrel⟩ := key hA hR hn
    have hpin₀ := Value.pinnable_back_same_m149A hr hw hs (hA.read_end hn) hpin
    rcases hrel with rfl | ⟨rfl, hnt⟩ | ⟨e, Z, hwn⟩
    · exact h.mb Q γ₀ v₀ R ℓ α₀ α τ_p_0 τ_p w hA₀ hR₀ hn₀ hpin₀
    · obtain ⟨α', τ_p_0', τ_p', hold⟩ := hs.mb _ _ _ _ _ _ hnt.symm
      subst hold
      exact h.mb Q γ₀ v₀ R ℓ α₀ α' τ_p_0' τ_p' w hA₀ hR₀ hn₀ hpin₀
    · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwn
      exact h.mb Q γ₀ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hA₀ hR₀ hn₀ hpin₀

theorem Value.AnchStored_m151D.toAnchOK2_m167B {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root : Value} (h : root.AnchStored_m151D G) :
    root.AnchOK2_m167B G H :=
  ⟨fun Q c ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hr⟩ => h.child Q a τ_p₁ τ_c₁ β τ_f c hvis hr,
    fun Q γ v R ℓ α₀ α τ_p_0 τ_p w ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hrM _ =>
      h.mb Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hrK hR hrM⟩

theorem Value.AnchOK2_m167B.toStored {G : Finset Lifetime} {root : Value}
    (h : root.AnchOK2_m167B G (fun _ _ => False)) : root.AnchStored_m151D G :=
  ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis hr => h.direct Q c ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hr⟩,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hrK hR hrM =>
      h.mb Q γ v R ℓ α₀ α τ_p_0 τ_p w ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ hR hrM
        (Value.anchPinnableFalse_m151D hvis hrK hR)⟩

/-- m155's `anchStep_mbView_stmt_m155I` (the same-shape borrow class, ActNORM), PROVED on the
    peeled stored form: a mutable borrow rewritten with another current lifetime. -/
theorem Value.AnchStep_m155I.mbView_m167B {root out : Value} {W : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α α' : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root W (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) out) : root.AnchStep_m155I out := by
  intro G _ h
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  refine (Value.AnchOK2_m167B.write_same (H := fun _ _ => False)
    (Value.AnchStored_m151D.toAnchOK2_m167B h) (hr' _ hr) hw' ?_).toStored
  exact ⟨(fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl),
    (fun e _ hs => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact hs),
    (fun _ _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
    (fun _ _ _ _ _ _ he => by
      cases he
      exact ⟨_, _, _, rfl⟩),
    fun hb => hb, fun _ hd => hd, fun _ hp => hp⟩


/-! ### Root steps of the write classes (m155I / m158I, at the root) -/

/-- `Value.AnchOK_m149A.endLifetimes` without (C2): `Value.EndLifetimes` keeps every node kind,
    every initial lifetime, every visible path and every pin blocker. -/
theorem Value.AnchOK2_m167B.endLifetimes {D : BC.DeclCtx} {Ξ : BC.LftCtx} {G : Finset Lifetime}
    {H : Lifetime → Lifetime → Prop} {root root' : Value} (h : root.AnchOK2_m167B G H)
    (hend : root.EndLifetimes D Ξ root') : root'.AnchOK2_m167B G H := by
  have anch : ∀ {Q c'}, root'.AnchorAt_m149A Q c' →
      ∃ c, root.AnchorAt_m149A Q c ∧ c.EndLifetimes D Ξ c' := by
    intro Q c' hA
    obtain ⟨hvis, a, τ_p₁, τ_c₁, β, τ_f, hrK⟩ := hA
    obtain ⟨r, hr, hre⟩ := hend.read_right hrK
    obtain ⟨τ_p', τ_c', τ_f', c, rfl, hc⟩ := Value.EndLifetimes.inv_arl_m149A hre
    exact ⟨c, ⟨(Value.EndLifetimes.visibleAlong_iff hend).mpr hvis, a, τ_p', τ_c', β, τ_f', hr⟩,
      hc⟩
  refine ⟨fun Q c' hA => ?_, fun Q γ v' R ℓ α₀ α τ_p_0 τ_p w hA hR hn hpin => ?_⟩
  · obtain ⟨c, hA₀, hc⟩ := anch hA
    exact hc.directOK_m149A G (h.direct Q c hA₀)
  · obtain ⟨c, hA₀, hc⟩ := anch hA
    obtain ⟨v, rfl, hv⟩ := Value.EndLifetimes.inv_fml_m149A hc
    obtain ⟨n, hn₀, hne⟩ := hv.read_right hn
    obtain ⟨τ_p_0', τ_p', w₀, rfl⟩ := Value.EndLifetimes.inv_mb_m149A hne
    refine h.mb Q γ v R ℓ α₀ α τ_p_0' τ_p' w₀ hA₀ (Value.EndLifetimes.structAlong_back_m149A hv hR)
      hn₀ ?_
    intro P₁ e P₂ y hP hy hbk
    obtain ⟨y', hy', hye⟩ := Value.EndLifetimes.read_left hend hy
    exact hpin P₁ e P₂ y' hP hy' (hye.pinBlocks_m149A _ hbk)

/-- **The metadata End keeps the peeled per-root form** (no (C2) needed). -/
theorem Value.AnchStoredP_m155I.endLifetimes_m167B {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {G : Finset Lifetime} {root root' : Value} (h : root.AnchStoredP_m155I G)
    (hend : root.EndLifetimes D Ξ root') : root'.AnchStoredP_m155I G :=
  ((Value.AnchStored_m151D.toAnchOK2_m167B (H := fun _ _ => False) h).endLifetimes
    hend.peelW_m160A).toStored

/-- **The same-shape borrow class** as a root step: a mutable borrow with another current
    lifetime, no more BC lifetimes. -/
theorem Value.AnchRootStep_m167B.mbView {root out : Value} {W : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α α' : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root W (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) out)
    (hbc : out.toBC.lifetimes ⊆ root.toBC.lifetimes) : root.AnchRootStep_m167B out :=
  Value.AnchRootStep_m167B.of_write hr hw hbc (by simp [Value.initLfts])
    (Value.AnchStep_m155I.mbView_m167B hr hw)

/-- Enlarging cyclic sets keeps the frame shape. -/
theorem EnlargeCyclicSets.frames_eq_m167B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : Ω.frames = Ω'.frames := by
  induction h with
  | refl => rfl
  | tail _ hlast ih =>
      obtain ⟨_, _, _, _, _, hw₀, hw₁⟩ := hlast.writes
      rw [ih, ← write_frames hw₀, ← write_frames hw₁]

/-- **A runtime step of `Reorg-EndLifetimes` keeps the frame shape.** -/
theorem DirectReorgEnd.frames_eq_m167B {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} (hs : DirectReorgEnd D Δ Ξ Ω Ω') : Ω.frames = Ω'.frames := by
  cases hs with
  | deadMutBorrow _ hw => exact (write_frames hw).symm
  | pinnedMutBorrowReset _ _ hw => exact (write_frames hw).symm
  | deadShrBorrow _ hw => exact (write_frames hw).symm
  | shrBorrowKeep _ _ _ hw => exact (write_frames hw).symm
  | shrBorrowKill _ _ hw => exact (write_frames hw).symm
  | shrLoan _ _ hw => exact (write_frames hw).symm
  | mutBorrowKeep _ _ _ hw => exact (write_frames hw).symm
  | mutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ => rw [write_frames hw₁, write_frames hw₀]
  | virtualMutLoan _ _ _ _ _ _ hw => exact (write_frames hw).symm
  | fakeMutLoan _ _ hw => exact (write_frames hw).symm
  | cyclicMutBorrowKeep _ hw => exact (write_frames hw).symm
  | cyclicMutLoan _ _ hw => exact (write_frames hw).symm
  | mutBorrowCyclic _ _ _ _ _ hw => exact (write_frames hw).symm
  | pinnedMutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ => rw [write_frames hw₁, write_frames hw₀]
  | pinnedMutBorrowCyclic _ _ _ _ _ hw => exact (write_frames hw).symm
  | cyclicMutBorrow _ _ _ hw₀ _ _ _ hw₁ => rw [write_frames hw₁, write_frames hw₀]
  | resBorrowKeep _ _ _ hw => exact (write_frames hw).symm
  | resBorrowActivate _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw₀ hw₁ =>
      rw [write_frames hw₁, write_frames hw₀]
  | resBorrowCyclic _ _ _ _ _ _ _ _ _ _ _ hw => exact (write_frames hw).symm
  | cyclicResBorrow _ _ _ _ _ _ hw₀ hw₁ => rw [write_frames hw₁, write_frames hw₀]
  | cyclicResBorrowMutReturn _ _ _ _ _ _ _ _ _ _ hw => exact (write_frames hw).symm
  | cyclicResBorrowKeep _ _ _ hw => exact (write_frames hw).symm
  | activatedResBorrow _ _ _ hw => exact (write_frames hw).symm
  | resLoanKeep _ _ _ hw => exact (write_frames hw).symm
  | activatedResLoan _ _ _ hw => exact (write_frames hw).symm
  | enlargeCyclicSets h => exact h.frames_eq_m167B

/-- (C2) on the peeled outer named roots (all frames below the current one; no target set). -/
def Call.Env.AnchCleanP_m167B (Ω : Env) : Prop :=
  ∀ i x root, Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    ∀ Q γ v R n, root.peelW_m155I.AnchorAt_m149A Q (.fakeMutLoan γ v) → v.StructAlong R →
      Read v R n → ¬ n.BareWriteSite_m147D

/-- (C2) of the peeled outer roots, from the run's own per-root form at the current frame. -/
theorem Call.Env.AnchCleanP_m167B.of_own {G : Finset Lifetime} {H : Lifetime → Lifetime → Prop}
    {Ω : Env} (h : Env.AnchOKAllP_m160A G H Ω) : Call.Env.AnchCleanP_m167B Ω :=
  fun i x root hi hget => (h i x root hi hget).clean

/-- **The End lemma of the carry** (one runtime step of `Reorg-EndLifetimes`, any depth): the
    field `anch` across a `DirectReorgEnd` step, from the step's own `outer_frozen` (`hF`, all
    outer frames, the run's frozen set), (C2) on the peeled outer roots of the source (`hclean`),
    the liveness of the tracked lifetimes (`hLl`) and of the hidden ones (`hhid`) in the step
    context, and the frame transport of the step (`ht`, for the BC-view half). -/
theorem DirectReorgEnd.anchCarryP_m167B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γf Ξ : BC.LftCtx}
    {L : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Ξ Ω Ω') (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a)
    (hLl : ∀ k, ∀ a ∈ L k, BC.LftLive Ξ a) (hhid : ∀ a ∈ Ω.hidden, BC.LftLive Ξ a)
    (hclean : Call.Env.AnchCleanP_m167B Ω)
    (ht : FrameTransport Ω.outFrames Ω'.outFrames)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Call.Env.AnchCarryP_m155I L Ω Ω' := by
  have hfr : Ω.frames = Ω'.frames := h.frames_eq_m167B
  have htk : ∀ k, FrameTransport (Env.outFrames^[k + 1] Ω) (Env.outFrames^[k + 1] Ω') := by
    intro k
    induction k with
    | zero => exact ht
    | succ k ih =>
        rw [Function.iterate_succ_apply' Env.outFrames (k + 1) Ω,
          Function.iterate_succ_apply' Env.outFrames (k + 1) Ω']
        exact ih.outFrames
  intro k F hFL hb hA
  have hmono : F ∪ Ω.reach F ⊆ F ∪ Ω'.reach F :=
    Finset.union_subset_union subset_rfl (Env.reach_mono_of_anchors subset_rfl ha)
  refine ⟨fun x v' hm => ?_, fun x root' hm => ?_⟩
  · /- the BC-view half: the step transports the outer frames -/
    have key : ∀ {ps qs : List (Binder × Value)}, List.Forall₂ NamedImage ps qs →
        ∀ q ∈ qs, q.fst = .named x → ∃ p ∈ ps, p.fst = .named x ∧
          q.snd.toBC.lifetimes = p.snd.toBC.lifetimes ∧ q.snd.initLfts = p.snd.initLfts := by
      intro ps qs hf
      induction hf with
      | nil => intro q hq; cases hq
      | @cons p q ps qs hpq _ ih =>
          intro q' hq' hn
          rcases List.mem_cons.mp hq' with rfl | hq'
          · have hx := hpq.right (by rw [hpq.left, hn]; simp)
            exact ⟨p, List.mem_cons_self .., hpq.left.trans hn,
              BC.Ty.lifetimes_eq_of_skel hx.left.skel, hx.right⟩
          · obtain ⟨p', hp', h'⟩ := ih q' hq' hn
            exact ⟨p', List.mem_cons_of_mem _ hp', h'⟩
    obtain ⟨⟨b, v⟩, hp, hbn, hl, hi⟩ := key (htk k).bindings _ hm rfl
    change b = .named x at hbn
    subst hbn
    simp only at hl hi
    rw [hl, hi]
    exact (hb x v hp).trans hmono
  · /- the anchor half: the End lemma at the threshold `outOffset (k + 1) Ω` -/
    classical
    have hG : ∀ a ∈ F ∪ Ω.reach F, BC.LftLive Ξ a := by
      intro a ha'
      rcases Finset.mem_union.mp ha' with h₁ | h₁
      · exact hLl k a (hFL h₁)
      · exact hhid a (List.mem_toFinset.mp (Env.reach_subset_hidden Ω F h₁))
    have hstart : Env.AnchOKFromP_m167B (Call.Env.outOffset (k + 1) Ω) (F ∪ Ω.reach F)
        (fun _ _ => False) Ω := by
      refine ⟨Call.Env.curFrame_le_outOffset_m167B k Ω, fun i y root hi hget => ?_⟩
      have hmem : (BC.Binder.named y, root) ∈ (Env.outFrames^[k + 1] Ω).bindings :=
        Call.Env.mem_iterate_outFrames_iff_m167B.mpr ⟨i, hi, hget⟩
      exact Value.AnchStored_m151D.toAnchOK_m151D (hA y root hmem)
        (hclean i y root ((Call.Env.curFrame_le_outOffset_m167B k Ω).trans hi) hget)
    have hend := h.anchOKFromP_m167B hF hC hlive hG hstart
    obtain ⟨i, hi, hget⟩ := Call.Env.mem_iterate_outFrames_iff_m167B.mp hm
    rw [← Call.Env.outOffset_of_frames_m167B (k + 1) hfr] at hi
    exact Value.AnchStored_m151D.mono
      (Value.AnchOK_m149A.toStored_m151D (hend.right i x root' hi hget)) hmono

end BorrowCheck.LLBCA

end
