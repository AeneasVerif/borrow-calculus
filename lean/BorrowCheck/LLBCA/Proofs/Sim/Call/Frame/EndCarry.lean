module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealEndCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg

/-!
# The kill-step carry across the cleanup run of Reorg-EndLifetimes

The callee's runtime `ReorgEnd` steps may rewrite the frames of its callers. A lowering step
writes one node, and the lifetime it drops is dead in the step's context, hence in every reference
context whose live lifetimes are frozen (`no_outlive_frozen`); the lowering lemmas of
`KillStepsOuter.lean` then apply at the depth of the write (`EnvWrite.iterate_outFrames`). The
moving steps lower the written nodes too, and the moved content is re-typed from the state the
step reaches (`GiveBackCarry.lean`); MB-Keep takes the live form of the kept borrow from the
state the step leaves. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem Env.CyclicSetsEq.iterate_outFrames {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') (k : Nat) :
    Env.CyclicSetsEq (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' with
  | zero => exact h
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- **The carry up to the sets of the cyclic values** (`Reorg-EnlargeCyclicSets`). -/
theorem Env.KillCarry.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} (h : Env.CyclicSetsEq Ω Ω') : Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
  refine ⟨fun k F _ hk => ?_, fun k F _ hk => ?_⟩ <;> rw [h.hidden]
  · exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h (k + 1))
  · exact hk.of_cyclicSetsEq (Env.CyclicSetsEq.iterate_outFrames h (k + 1))

/-- **The carry across a write keeping the hidden lifetimes**, given the step on the outer frames
    at the depth of the write. -/
theorem Env.KillStepsCarry.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ω Ω' : Env} {Ξ : BC.LftCtx} {π : Path} {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hh : new.hidden = old.hidden)
    (hstep : ∀ (F : Finset Lifetime) (E E' : Env) (π' : Path),
      EnvRead E π' old → EnvWrite E π' new E' →
      Env.CallerKillSteps D Δ Ξ.thaw F Ω.hidden E → Env.CallerKillSteps D Δ Ξ.thaw F Ω.hidden E') :
    Env.KillStepsCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ hk
  have hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := fun a ha =>
    (hw.hidden_mem_iff_of_eq hr hh a).mp ha
  rcases EnvWrite.iterate_outFrames hr hw (k + 1) with heq | ⟨π', hr', hw'⟩
  · rw [heq]
    exact hk.mono_hidden hhid
  · exact (hstep F _ _ π' hr' hw' hk).mono_hidden hhid

/-- A lifetime dead in the context of a cleanup run is dead in its thawed form, with fewer hidden
    lifetimes. -/
theorem lftDead_of_end {Ξ : BC.LftCtx} {X Y : List Lifetime} (hY : ∀ a ∈ Y, a ∈ X)
    {α : Option Lifetime} (hd : BC.LftDead (Ξ.extend X []) α) : BC.LftDead (Ξ.thaw.extend Y []) α :=
  ((BC.Ctx.Le.extend_thaw Ξ X).trans (BC.Ctx.Le.extend_nil_subset Ξ.thaw hY)).lftDead hd

/-- **The carry across a step of the cleanup run.** The lowerings carry by the lemmas of
    `KillStepsOuter.lean`. The moving steps carry by `Env.KillCarry.one_write` /
    `Env.KillCarry.two_writes`, the moved content being re-typed from the state the step reaches
    (`htgt`, `Env.CallerKillStepsBelow.of_facts`). MB-Keep carries by
    `Env.KillStepsOutside.mutBorrowKeep`, the live form of the kept borrow coming from the state the
    step leaves (`hsrc`, `Env.killStep_or_container`). The carried covers of
    `outer_revealed_covered` survive every write off the written subtree
    (`Env.RevealPayload.write`); below a written leaf or a written value keeping the tracked hard
    lifetimes of the replaced node they are those of the replaced node
    (`Env.RevealPayload.envWrite_hardIn`), below the moving sites and the swapped heads they are
    the residual `hbelowR`. -/
theorem Env.KillCarry.reorgEndStep {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormed D Δ (Ξ.extend Ω.hidden []) Ω true)
    (hsrc : Env.CleanupFacts D Δ (Ξ.extend Ω.hidden []) Ω)
    (htgt : Env.CleanupFacts D Δ (Ξ.extend Ω.hidden []) Ω')
    (hstep : DirectReorgEnd D Δ (Ξ.extend Ω.hidden []) Ω Ω')
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) :
    Env.KillCarry D Δ L Ξ Ω Ξ Ω' := by
  have hD : D.WellFormed := hwf.declsWf
  have hext : (Ξ.extend Ω.hidden []).extend Ω.hidden [] = Ξ.extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_of_live fun x hx => (BC.LftCtx.extend_nil_live _ _ x).2 (Or.inr hx)
  have hwfb := hwf.bindingsWf
  rw [hext] at hwfb
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead (Ξ.extend Ω.hidden []) α →
      BC.LftDead (Ξ.thaw.extend Ω.hidden []) α :=
    fun hd => lftDead_of_end (fun _ h => h) hd
  /- The clauses below the moving site the last write of the step rewrites, in the state it
     reaches. -/
  have hbelow : ∀ (π_w : Path) (v_w : Value) (Ω₁ : Env) (new : Value), EnvRead Ω π_w v_w →
      v_w.IsMovingSite → EnvWrite Ω₁ π_w new Ω' → Env.KillCarryBelow D Δ L Ξ Ω Ω' π_w := by
    intro π_w v_w Ω₁ new hr hg hw k F hF hk π' hp hq
    refine Env.CallerKillStepsBelow.of_facts (k + 1) hD htgt hhid ?_
    /- TODO(selfref): Q5/Q6, the moving steps of the cleanup run writing outside the current frame
       (give-backs MB/PMB/CMB/VML, MB/PMB/RB-Cyclic, RB-Activate, CRB and CRB-MutReturn). Proved
       but for the tracked borrows of the moved content `new` (below the projection `π'` of the
       moving site `π_w` of `Ω` that the last write of the step rewrites, in the frames at depth
       `k + 1` of the state `Ω'` the step reaches) that lie below a typed container (an anchored value, a folded value visible up to
       folded values, a PMB/CMB/ARL/ARB content) or below a var payload: every other one is
       re-typed from the forgettability of its context (`Env.CallerKillStepsBelow.of_state`,
       `Env.killStep_or_container`). This is the outer-frame form, in the thawed context of the
       run and for frozen initial lifetimes too, of the residual `Env.TypedContainerBelow` of
       `ReorgEnd.frozenKillSteps` (`FksExit.lean`). -/
    sorry
  /- The carried covers of `outer_revealed_covered` below the last write of the step, in the state
     it reaches. -/
  have hbelowR : ∀ (π_w : Path) (Ω₁ : Env) (new : Value), EnvWrite Ω₁ π_w new Ω' →
      Env.RevealCarryBelow D Δ L Ξ Ω Ω' π_w := by
    intro π_w Ω₁ new hw k F hF hk π' hp hq root' hl
    /- TODO(selfref): `reports/bc3-hcs-design-v16.md` §5.10 `endStep` (ii)/(iii), the tracked
       nodes (hard initial lifetime in `F`, frozen in the callee) at or below the last write `π_w`
       of a cleanup step writing outside the current frame, in the frames at depth `k + 1`: the
       moved content of the give-backs MB/PMB/CMB/VML, MB/PMB/RB-Cyclic, RB-Activate, CRB and
       CRB-MutReturn, and the swapped heads of MB/PMB/CMB/FML/SL/RL/ARB/ARL-Keep. The covers off
       the written subtree are proved (`Env.RevealPayload.write`, case (i)), and so are the
       written leaves and the values keeping the tracked hard lifetimes of the replaced node. The
       moved content lands below the cover of the loan given back into (NCD-pos (c), paper P35a;
       that loan's own cover comes from the callee's `outer_revealed_covered` in the run,
       `DirectReorgEnd.outerRevealedCoveredAt`, not threaded here), and a swapped head keeps the
       children of the replaced node. -/
    sorry
  have hth := BC.Ctx.Le.extend_thaw Ξ Ω.hidden
  have leafR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Ξ.extend Ω.hidden []) Α nv.toBC n.toBC) →
      nv.HardIn n.hardInitLfts → (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
    fun hr hw hsub hin hmb => Env.RevealCarry.of_write hr hw hhid
      fun _ _ _ _ _ _ hr' hw' h => h.envWrite_hardIn hr' hw' (fun Α => (hsub Α).mono hth) hin hmb
  have oneR : ∀ {π : Path} {n nv : Value}, EnvRead Ω π n → EnvWrite Ω π nv Ω' →
      (∀ Α, BC.Subtype D Δ.toBC (Ξ.extend Ω.hidden []) Α nv.toBC n.toBC) →
      Env.RevealCarry D Δ L Ξ Ω Ξ Ω' :=
    fun hr hw hsub => Env.RevealCarry.one_write hr hw (fun Α => (hsub Α).mono hth) hhid
      (hbelowR _ _ _ hw)
  cases hstep with
  | deadMutBorrow hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.1
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.deadMutBorrow h hr' (hdead hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)) (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)⟩
  | deadShrBorrow hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).1
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.deadShrBorrow h hr' (hdead hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.refl rfl)) (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)⟩
  | shrBorrowKeep hr hd _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrBorrowKeep h hr' (hdead hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hd) (.refl rfl)) (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)⟩
  | shrBorrowKill hr hd hw =>
      have hle := (Env.wellFormed_read_at hwfb hr hwf.declsWf).1
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrBorrowKill h hr' (hdead (BC.LftDead.leDead hd hle)) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (BC.LftDead.leDead hd hle)) (.refl rfl)) (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)⟩
  | @shrLoan π vis ℓ α v hr _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.shrLoan h hr' hw',
        oneR hr hw fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .shrLoan rfl rfl (.deadLe .empty) (.refl rfl)
          | false => simp only [Value.toBC]; exact .refl rfl⟩
  | mutBorrowKeep hr hd _ hw =>
      refine ⟨fun k F _ hk => ?_, oneR hr hw fun _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)⟩
      rcases EnvWrite.iterate_outFrames_offset hr hw (k + 1) with heq | ⟨π', -, -, hr', hw'⟩
      · rw [heq]
        exact hk.mono_hidden hhid
      refine Env.CallerKillSteps.mono_hidden (Env.KillStepsOutside.mutBorrowKeep hk hr' (hdead hd)
        (fun hnv hout hF hfr => ?_) hw') hhid
      obtain ⟨hwfs, hanons, Γv, hvals⟩ := hsrc
      rcases Env.killStep_or_container (E := Env.outFrames^[k + 1] Ω) hD
          (fun p hp => hwfs p (Env.mem_bindings_of_mem_iterate_outFrames _ hp))
          (fun p hp => hvals p (Env.mem_bindings_of_mem_iterate_outFrames _ hp))
          (fun η hη => (BC.LftCtx.extend_nil_live _ _ η).2
            (Or.inr (Env.mem_hidden_of_mem_iterate_outFrames _ hη)))
          (fun hp hb => hanons (Env.mem_bindings_of_mem_iterate_outFrames _ hp) hb) hr' hnv with
        hk' | ⟨π_y, y, e, c, R, hy, hcont, hyc, hcR, hpos, hprojs⟩
      · exact HasType.mono (BC.Ctx.Le.extend_thaw Ξ Ω.hidden)
          (HasType.mono (BC.Ctx.Le.kill_dead hd) hk')
      · /- TODO(selfref): Q5, MB-Keep on a tracked borrow outside the current frame (frames at depth
           `k + 1`): the live form `hkeep` of `Env.KillStepsOutside.mutBorrowKeep` when the kept
           borrow lies below a typed container `y` (an anchored value, a folded value visible up
           to folded values, a PMB/CMB/ARL/ARB content) or a var payload, in the state the step
           leaves. Elsewhere it is the kill-step at the dead current lifetime
           (`Env.killStep_or_container`). This is the typed-container residual of
           `Env.KillStepsOutside.keep_of_state`, i.e. case N of `outerHead_selfref`
           (`Schedule.lean`), here in the thawed context of the run and for frozen initial
           lifetimes too. -/
        sorry
  | mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hb
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden []) hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.refl rfl) (.refl rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden [])
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact ⟨Env.KillStepsCarry.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hhid (hbelow _ _ _ _ hl trivial hw₁),
        Env.RevealCarry.two_writes hb hw₀ (fun _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' hs₀
          (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hhid
          (hbelowR _ _ _ hw₁)⟩
  | pinnedMutBorrowKill hb hl hdisj _ hsplit hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hb
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden []) hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.refl rfl) (.refl rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden [])
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact ⟨Env.KillStepsCarry.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hhid (hbelow _ _ _ _ hl trivial hw₁),
        Env.RevealCarry.two_writes hb hw₀ (fun _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' hs₀
          (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hhid
          (hbelowR _ _ _ hw₁)⟩
  | cyclicMutBorrow hb hl hdisj hw₀ _ _ hseq hw₁ =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hb
      have hs₀ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden []) hb hw₀ fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.1)) (.refl rfl) (.refl rfl)
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden [])
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ fun _ _ =>
          Value.giveBack_cyclicMutLoan_le hseq.toBC_latest
      exact ⟨Env.KillStepsCarry.two_writes hb hw₀ hs₀
        (Value.NoMutBorrow.of_childless (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ => nofun))
        ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hhid (hbelow _ _ _ _ hl trivial hw₁),
        Env.RevealCarry.two_writes hb hw₀ (fun _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' hs₀
          (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts])) ((hw₀.read_disjoint hdisj).mpr hl) hw₁ hs₁ hhid
          (hbelowR _ _ _ hw₁)⟩
  | virtualMutLoan hl _ hsplit _ _ hseq hw =>
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden []) hl hw fun _ _ =>
        Value.giveBack_virtualMutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2))
      exact ⟨Env.KillStepsCarry.one_write hl hw hs hhid (hbelow _ _ _ _ hl trivial hw),
        Env.RevealCarry.one_write hl hw hs hhid (hbelowR _ _ _ hw)⟩
  | mutBorrowCyclic hb hl hα₀ hsplit hwi hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hb
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Ξ.thaw.extend Ω.hidden [])
        (hb.child_read rfl hl) (Value.cyclicMutLoan_le_mutLoan (hsplit.imp (·.2) (·.2)))
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden []) hb hw fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead (hα₀.leDead hv.1))) (.refl rfl) (hle _)
      exact ⟨Env.KillStepsCarry.one_write hb hw hs hhid (hbelow _ _ _ _ hb trivial hw),
        Env.RevealCarry.one_write hb hw hs hhid (hbelowR _ _ _ hw)⟩
  | pinnedMutBorrowCyclic hb _ _ _ _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hb
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden []) hb hw fun _ _ _ => by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe (hdead hv.2.2.2.2.2.2)) (.refl rfl) (.refl rfl)
      exact ⟨Env.KillStepsCarry.one_write hb hw hs hhid (hbelow _ _ _ _ hb trivial hw),
        Env.RevealCarry.one_write hb hw hs hhid (hbelowR _ _ _ hw)⟩
  | fakeMutLoan hr _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.fakeMutLoan h hr' hw',
        oneR hr hw fun _ => by
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe .empty) (.refl rfl)⟩
  | cyclicMutBorrowKeep hr hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.1
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicMutBorrowKeep h hr' (hdead hd) hw',
        oneR hr hw fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)⟩
  | pinnedMutBorrowReset hr _ hw =>
      have hd := (Env.wellFormed_read_at hwfb hr hwf.declsWf).2.2.2.2.2.2
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.pinnedMutBorrowReset h hr' (hdead hd) hw',
        oneR hr hw fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)⟩
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicMutLoan h hr' hw',
        leafR hr hw (fun _ => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (.deadLe .empty) (.refl rfl)
          | false => simp only [Value.toBC]; exact .refl rfl) (.of_leaf (by simp [Value.hardInitLfts]) (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)⟩
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.resBorrowKeep h hr' (hdead hd) hw',
        leafR hr hw (fun _ => by
          cases res with
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                (τ'_f := τ_f) rfl (by cases β <;> rfl) (.refl rfl) (.deadLe hd)
                (.refl rfl) (.refl rfl)
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)⟩
  | resBorrowActivate hl hb _ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      obtain ⟨heq₀, hno₀⟩ := Value.resActivate_loan
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden [])
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ fun _ _ _ =>
          .refl (Value.resActivate_borrow hseq.toBC_latest)
      exact ⟨Env.KillStepsCarry.two_writes hl hw₀ (fun _ => .refl heq₀) hno₀
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hhid (hbelow _ _ _ _ hb trivial hw₁),
        Env.RevealCarry.two_writes hl hw₀ (fun _ _ _ _ hr' hw' h =>
          h.envWrite_hardIn hr' hw' (fun _ => .refl heq₀) Value.resActivate_loan_hardIn
            (fun _ _ _ _ _ _ h => by cases h))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hhid (hbelowR _ _ _ hw₁)⟩
  | resBorrowCyclic hl hrb _ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Ξ.thaw.extend Ω.hidden []) hrb
        (fun _ => .refl Value.resCyclic_borrow)
      exact ⟨Env.KillStepsCarry.one_write hl hw (Value.resCyclic_loan_le hle) hhid
        (hbelow _ _ _ _ hl trivial hw),
        Env.RevealCarry.one_write hl hw (Value.resCyclic_loan_le hle) hhid (hbelowR _ _ _ hw)⟩
  | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hs₁ := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden [])
        ((hw₀.read_disjoint hdisj).mpr hb) hw₁ fun _ _ _ =>
          .refl (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest)
      exact ⟨Env.KillStepsCarry.two_writes hl hw₀ (fun _ => .refl Value.cyclicResLoan_mutLoan)
        Value.NoMutBorrow.mutLoan ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hhid
        (hbelow _ _ _ _ hb trivial hw₁),
        Env.RevealCarry.two_writes hl hw₀ (fun _ _ _ _ hr' hw' h =>
          h.envWrite_hardIn hr' hw' (fun _ => .refl Value.cyclicResLoan_mutLoan)
            (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
              (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl))
            (fun _ _ _ _ _ _ h => by cases h))
          ((hw₀.read_disjoint hdisj).mpr hb) hw₁ hs₁ hhid (hbelowR _ _ _ hw₁)⟩
  | cyclicResBorrowMutReturn hl _ _ _ _ _ _ hseq hβ hv hw =>
      subst hβ hv
      have hs := EnvWrite.subtype_at (D := D) (Δ := Δ.toBC) (G := Ξ.thaw.extend Ω.hidden []) hl hw fun _ _ =>
        Value.mutReturn_le hseq.toBC_latest (BC.LftLe.endLft_le _ hth).1
      exact ⟨Env.KillStepsCarry.one_write hl hw hs hhid (hbelow _ _ _ _ hl trivial hw),
        Env.RevealCarry.one_write hl hw hs hhid (hbelowR _ _ _ hw)⟩
  | cyclicResBorrowKeep hr hd _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.cyclicResBorrowKeep h hr' (hdead hd) hw',
        leafR hr hw (fun _ => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl))
          (.of_leaf (fun a ha => by simpa [Value.hardInitLfts] using ha)
            (by simp [Value.IsContentContainer]) (fun e => by cases e <;> rfl)) (fun _ _ _ _ _ _ h => by cases h)⟩
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.activatedResBorrow h (fun _ hd => hdead hd) hr' hw',
        oneR hr hw fun _ => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (.refl rfl) (.refl rfl)⟩
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd _ hw =>
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.resLoanKeep h hr' (hdead hd) hw',
        oneR hr hw fun _ => by
          cases res with
          | false => cases vis <;> simp only [Value.toBC] <;> exact .refl rfl
          | true =>
              simp only [Value.toBC]
              exact .resLoan rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl) (.refl rfl)
                (.refl rfl)⟩
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      exact ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
        Env.KillStepsOutside.activatedResLoan h (fun _ hd => hdead hd) hr' hw',
        oneR hr hw fun _ => by
          simp only [Value.toBC]
          exact .resLoan rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
            (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
            (.refl rfl) (.refl rfl) (.refl rfl)⟩
  | enlargeCyclicSets he => exact Env.KillCarry.of_cyclicSetsEq he.cyclicSetsEq

/-- **The carry across a checked cleanup run**, whose context keeps the hidden lifetimes of its
    source, and whose end satisfies the reorganization invariant (each step reaches the source of
    the next one, or the end: `Env.CleanupFacts` of the state it reaches). -/
theorem Env.KillCarry.reorgEndChecked {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hhw : Env.HiddenWfEnd Γs Alpha Ω) (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X)
    (hsteps : ReorgEnd.Checked D Δ ((Γs.killSet Alpha).extend X []) Ω Ω')
    (hfin : Env.ReorgInvariant D Δ Γs Alpha Ω_r Ω') :
    Env.KillCarry D Δ L (Γs.killSet Alpha) Ω (Γs.killSet Alpha) Ω' := by
  have hctx₀ : (Γs.killSet Alpha).extend X [] = (Γs.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _ fun a => (hX a).symm
  rw [hctx₀] at hsteps
  have facts : ∀ s : Env, (∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
      (Γs.killSet Alpha).extend Ω.hidden [] = (Γ₀.killSet A₀).extend s.hidden [] ∧
        Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s) →
      Env.CleanupFacts D Δ ((Γs.killSet Alpha).extend Ω.hidden []) s := by
    rintro s ⟨Γ₀, A₀, Ω_r, heq, hri⟩
    rw [heq]
    exact ⟨fun p hp => hri.wellFormed.bindingsWf p hp, hri.anonDroppable, _, hri.allValid⟩
  have hfinF : Env.CleanupFacts D Δ ((Γs.killSet Alpha).extend Ω.hidden []) Ω' :=
    facts Ω' ⟨Γs, Alpha, Ω_r, BC.LftCtx.extend_nil_congr _ fun a =>
      ((Env.HiddenWfEnd.reorgEnd_selfref (ReorgEnd.Checked.toReorgEnd hsteps) hhw).1 a).symm,
      hfin⟩
  suffices key : ∀ s, ReorgEnd.Checked D Δ ((Γs.killSet Alpha).extend Ω.hidden []) s Ω' →
      (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) →
      Env.KillCarry D Δ L (Γs.killSet Alpha) s (Γs.killSet Alpha) Ω' from
    key Ω hsteps fun _ => Iff.rfl
  intro s hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => Env.KillCarry.refl _ _
  | @head s t hlast hrest ih =>
      intro hh
      obtain ⟨hwf, -, hstep, hri⟩ := hlast
      have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
        fun a => (DirectReorgEnd.hiddenEndStep hstep).perm.mem_iff
      have hctx : (Γs.killSet Alpha).extend s.hidden [] =
          (Γs.killSet Alpha).extend Ω.hidden [] :=
        BC.LftCtx.extend_nil_congr _ hh
      have htgt : Env.CleanupFacts D Δ ((Γs.killSet Alpha).extend Ω.hidden []) t := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨c, ⟨-, -, -, hnext⟩, -⟩
        · exact hfinF
        · exact facts t hnext
      rw [← hctx] at hwf hstep htgt
      exact (Env.KillCarry.reorgEndStep hwf (facts s hri |>.congr_hidden fun a => (hh a)) htgt
        hstep fun a ha => (hhs a).mp ha).trans (ih fun a => (hhs a).trans (hh a))

/-- **The carry across the batch of hard shared borrows**: each step is
    ReorgEnd-SharedBorrow-Kill on a shared borrow of the source, whose current lifetime is below
    its initial one. -/
theorem Env.KillCarry.shrEnvEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Finset Lifetime}
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd (Ξ.extend Ω.hidden []) Ω Ω')
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Ξ.extend Ω.hidden []) α (some α₀)) :
    Env.KillCarry D Δ L Ξ Ω Ξ Ω' ∧ ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  induction hsteps with
  | refl => exact ⟨Env.KillCarry.refl _ _, fun _ => Iff.rfl⟩
  | @tail b c hprefix hlast ih =>
      obtain ⟨hk, hh⟩ := ih
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          have hdd := lftDead_of_end (fun a ha => (hh a).mp ha) (BC.LftDead.leDead hd hle)
          refine ⟨hk.trans ⟨Env.KillStepsCarry.of_write hr hw rfl fun _ _ _ _ hr' hw' h =>
            Env.KillStepsOutside.shrBorrowKill h hr' hdd hw',
            Env.RevealCarry.of_write hr hw (fun a => (hw.hidden_mem_iff_of_eq hr rfl a).mp)
              fun _ _ _ _ _ _ hr' hw' h => h.envWrite_leaf hr' hw' (fun _ => by
                simp only [Value.toBC]
                exact .shrBorrow rfl rfl (.deadLe hdd) (.refl rfl))
                (fun e => by cases e <;> rfl) (by simp [Value.IsContentContainer])
                (by simp [Value.hardInitLfts])⟩,
            fun a => (hw.hidden_mem_iff_of_eq hr rfl a).trans (hh a)⟩

end BorrowCheck.LLBCA.Call

end
