module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RuntimeCleanupFrame
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift

@[expose] public section

/-!
  Framing of the caller frames across `Reorg-EndLifetimes` (`doc/Proofs/llbca.typ`,
  § Environments, *outer frames are frozen*; `reports/bc3-phase2-design.md` § 2.5). A callee
  ending its lifetimes keeps the BC view and the initial lifetimes of every named caller
  binding (`FrameTransport`): those lifetimes are frozen, hence live in the ending context, so
  no rule changes a position BC sees there. Anonymous caller bindings and the positions BC does
  not see may change.
-/

namespace BorrowCheck.LLBCA.Call

open private Value.endLifetimes_lift
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift

/-- A write that keeps the BC view and the initial lifetimes of the overwritten value, when it
    lies at a position BC sees, transports every binding. -/
theorem FrameTransport.of_envWrite {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hnew : Ω.VisiblePath π → new.toBC = old.toBC ∧ new.initLfts = old.initLfts) :
    FrameTransport Ω Ω' := by
  cases hw with
  | @base root target hl hwr hΩ =>
      subst Ω'
      cases hr with
      | @base root' hl' hrd =>
          have hroot := Option.some.inj (hl'.symm.trans hl)
          subst root'
          obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
          change w₀ = root at heq
          subst w₀
          refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
          rw [Env.bindings_update _ _ _ hg]
          apply List.forall₂_iff_get.mpr
          refine ⟨by simp, ?_⟩
          intro i hi hi'
          simp only [List.get_eq_getElem]
          by_cases hpos : i = π.pos
          · subst i
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hg).2]
            refine ⟨rfl, fun hb => ?_⟩
            by_cases hvis : root.VisibleAlong π.projs
            · cases b with
              | anon => exact absurd rfl hb
              | named x =>
                  obtain ⟨hto, hin⟩ := hnew ⟨x, root, hg, hvis⟩
                  exact ⟨ViewImage.of_eq (hwr.toBC_congr hrd hto),
                    hwr.initLfts_congr hrd hin⟩
            · obtain ⟨hto, hin⟩ := hwr.outer_eq_of_not_visibleAlong hvis
              exact ⟨ViewImage.of_eq hto, hin⟩
          · simp only [List.getElem_set_ne (Ne.symm hpos)]
            exact NamedImage.refl _

theorem FrameTransport.of_hiddenEq {Ω Ω' : Env} (h : HiddenEq Ω Ω') :
    FrameTransport Ω Ω' := by
  refine ⟨h.1, h.2.imp ?_⟩
  intro p q hpq
  refine ⟨hpq.1, fun _ => ⟨?_, ?_⟩⟩
  · have h := congrArg Value.toBC hpq.2
    simp only [Value.toBC_eraseCyclicSets, Value.toBC_eraseHidden] at h
    first
    | exact ViewImage.of_eq h
    | exact ViewImage.of_eq h.symm
  · have h := congrArg Value.initLfts hpq.2
    simp only [Value.initLfts_eraseCyclicSets, Value.initLfts_eraseHiddenLoanLifetimes] at h
    exact h.symm

theorem FrameTransport.dropDeadHidden (Ω : Env) :
    FrameTransport Ω Ω.dropDeadHidden := by
  refine ⟨(Env.frames_dropDeadHidden Ω).symm, ?_⟩
  rw [Env.bindings_dropDeadHidden]
  have h : ∀ bs : List (Binder × Value),
      List.Forall₂ NamedImage bs (bs.map (fun p => (p.1, p.2.dropDeadHidden))) := by
    intro bs
    induction bs with
    | nil => exact .nil
    | cons p ps ih =>
        exact .cons (NamedImage.of_eq (Value.toBC_dropDeadHidden p.2)
          (Value.initLfts_dropDeadHidden p.2)) ih
  exact h Ω.bindings

/-- One write transports the caller frames when, at a position BC sees in a named caller
    binding, it keeps the BC view and the initial lifetimes of a value whose BC lifetimes and
    initial lifetimes are frozen and which has no visible cycle entry. -/
theorem FrameTransport.outFrames_of_envWrite {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {old new : Value} (hF : Env.OuterFramesFrozen Γ Ω) (hC : Ω.OuterCycleFree)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hnew : old.toBC.lifetimes ∪ old.initLfts ⊆ Γ.frozen → old.VisCycleFree →
      new.toBC = old.toBC ∧ new.initLfts = old.initLfts) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  by_cases hcur : π.pos < Ω.curFrame.bindings.length
  · rw [write_outFrames_current hcur hw]
    exact FrameTransport.refl _
  · refine (FrameTransport.of_envWrite hr hw fun hvp => ?_).outFrames
    have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
    obtain ⟨x, root, hget, hvis⟩ := hvp
    cases hr with
    | @base root' hlook hrd =>
        have hroot : root' = root := by
          have h : Ω.lookup π.pos = some root := by
            simp [Env.lookup, hget]
          exact Option.some.inj (hlook.symm.trans h)
        subst root'
        have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
          Env.mem_outFrames_bindings_iff.mpr ⟨π.pos, hle, hget⟩
        exact hnew ((Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
            (hrd.initLfts_subset hvis)).trans (hF x root hmem))
          (hC.read (.base hlook hrd) ⟨x, root, hget, hvis⟩ hle)

private theorem frozen_not_dead {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {W : BC.LftCtx}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) {a : Lifetime} (ha : a ∈ Γ.frozen)
    (hW : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive W a)
    (hd : BC.LftDead W (some a)) : False := by
  cases hd with
  | dead hdeq hn => cases hdeq; exact hn (hW a (hgroup.frozen_live ha))
  | emptyDead hdeq => cases hdeq

private theorem none_of_dead {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {W : BC.LftCtx}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) {α : Option Lifetime}
    (hW : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive W a)
    (hd : BC.LftDead W α)
    (hfr : ∀ a, α = some a → a ∈ Γ.frozen) : α = none := by
  cases α with
  | none => rfl
  | some a => exact (frozen_not_dead hgroup (hfr a rfl) hW hd).elim

private theorem endLft_frozen {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Θ : BC.LftCtx}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hΘ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Θ a)
    {α : Option Lifetime}
    (hfr : ∀ a, α = some a → a ∈ Γ.frozen) :
    Θ.endLft α = α := by
  apply BC.LftCtx.endLft_eq_self
  cases α with
  | none => exact Or.inl rfl
  | some a => exact BC.LftValid_some.mpr (hΘ a (hgroup.frozen_live (hfr a rfl)))

private theorem not_cycleEntry {old : Value} (h : old.VisCycleFree) :
    old.isCycleEntry = false :=
  h [] old (.base rfl rfl) (Value.visibleAlong_nil _)

set_option maxHeartbeats 800000 in
/-- **One runtime step of `Reorg-EndLifetimes` transports the caller frames.** At a position
    BC sees in a named caller binding, the lifetimes are frozen (`outer_frozen`), hence live in
    the ending context (`NoOutliveFrozen`): the rules that end a lifetime there are refuted, the
    rules acting on a cycle entry are refuted by `OuterCycleFree`, and the others keep the BC
    view and the initial lifetimes. -/
theorem DirectReorgEnd.namedOuterFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hwf : Env.WellFormed D Δ Θ Ω true)
    (h : DirectReorgEnd D Δ Θ Ω Ω')
    (hF : Env.OuterFramesFrozen Γ Ω) (hC : Ω.OuterCycleFree)
    (hΘ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Θ a := by
      first
        | exact fun a h => (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl h)
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl h)) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  have hWl : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive (Env.hctx Θ Ω) a :=
    fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl (hΘ a h))
  cases h with
  | @deadMutBorrow π α τ_p_0 τ_p τ_c_0 τ_c v? hr hw =>
      cases v? with
      | none =>
          refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
          have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
          have he : α = none := none_of_dead hgroup hWl hlocal.2.1
            fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
          subst he
          exact ⟨rfl, rfl⟩
      | some _ =>
          refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
          have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
          have he : α = none := none_of_dead hgroup hWl hlocal.2.1
            fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
          subst he
          exact ⟨rfl, rfl⟩
  | @deadShrBorrow π α τ₀ τ v? hr hw =>
      cases v? with
      | none =>
          refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
          have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
          have he : α = none := none_of_dead hgroup hWl hlocal.1
            fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
          subst he
          exact ⟨rfl, rfl⟩
      | some _ =>
          refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
          have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
          have he : α = none := none_of_dead hgroup hWl hlocal.1
            fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
          subst he
          exact ⟨rfl, rfl⟩
  | @shrBorrowKeep π ℓ α₀ τ₀ α τ hr hd hl hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      have he : α = none := none_of_dead hgroup hΘ hd
        fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
      subst he
      exact ⟨rfl, rfl⟩
  | @shrBorrowKill π ℓ α₀ τ₀ α τ hr hd hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      cases α with
      | none => exact ⟨by simp [Value.toBC], by simp [Value.initLfts]⟩
      | some a =>
          exact (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
  | @shrLoan π vis ℓ α v hr hd hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      cases vis with
      | false => exact ⟨by simp [Value.toBC], rfl⟩
      | true =>
          have he : α = none := none_of_dead hgroup hΘ hd
            fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
          subst he
          exact ⟨rfl, rfl⟩
  | @mutBorrowKeep π ℓ α₀ α τ_p_0 τ_p v_c hr hd hl hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      have he : α = none := none_of_dead hgroup hΘ hd
        fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
      subst he
      exact ⟨rfl, rfl⟩
  | mutBorrowKill hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      have h₁ := FrameTransport.outFrames_of_envWrite hF hC hb hw₁ fun hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
      exact h₁.trans (FrameTransport.outFrames_of_envWrite hF₁ hC₁
        ((hw₁.read_disjoint hdisj).mpr hl) hw₂ fun hold _ =>
          (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim)
  | virtualMutLoan hl hd hα hsrc hout hseq hw =>
      exact FrameTransport.outFrames_of_envWrite hF hC hl hw fun hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
  | @fakeMutLoan π α v hr hd hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      have he : α = none := none_of_dead hgroup hΘ hd
        fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
      subst he
      exact ⟨rfl, rfl⟩
  | @cyclicMutBorrowKeep π ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hr hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      have he : α = none := none_of_dead hgroup hWl hlocal.2.1
        fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
      subst he
      exact ⟨rfl, rfl⟩
  | @pinnedMutBorrowReset π ℓ α₀ β τ_p_0 τ_p τ_c v_c hr hd hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      have he : β = none := none_of_dead hgroup hΘ hd
        fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
      subst he
      exact ⟨rfl, rfl⟩
  | cyclicMutLoan hr hd hw =>
      exact FrameTransport.outFrames_of_envWrite hF hC hr hw fun _ hvcf =>
        absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry])
  | mutBorrowCyclic hb hl hd hα hwv hw =>
      exact FrameTransport.outFrames_of_envWrite hF hC hb hw fun hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
  | pinnedMutBorrowKill hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hb hwf.declsWf
      have h₁ := FrameTransport.outFrames_of_envWrite hF hC hb hw₁ fun hold _ => by
        have he := none_of_dead hgroup hWl hlocal.2.2.2.2.2.2
          fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
        subst he
        exact ⟨by simp [Value.toBC], by simp [Value.initLfts]⟩
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact h₁.trans (FrameTransport.outFrames_of_envWrite hF₁ hC₁
        ((hw₁.read_disjoint hdisj).mpr hl) hw₂ fun hold _ =>
          (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim)
  | pinnedMutBorrowCyclic hb hl hd hα hwv hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hb hwf.declsWf
      exact FrameTransport.outFrames_of_envWrite hF hC hb hw fun hold _ => by
        have he := none_of_dead hgroup hWl hlocal.2.2.2.2.2.2
          fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
        subst he
        exact ⟨by simp [Value.toBC], by simp [Value.initLfts]⟩
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hb hwf.declsWf
      have h₁ := FrameTransport.outFrames_of_envWrite hF hC hb hw₁ fun hold _ => by
        have he : β = none := none_of_dead hgroup hWl hlocal.2.1
          fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
        subst he
        exact ⟨by simp [Value.toBC], rfl⟩
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact h₁.trans (FrameTransport.outFrames_of_envWrite hF₁ hC₁
        ((hw₁.read_disjoint hdisj).mpr hl) hw₂ fun _ hvcf =>
          absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry]))
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd hl hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      have he : β = none := none_of_dead hgroup hΘ hd
        fun a ha => hold (by
          subst ha
          cases res with
          | false => simp [Value.toBC, BC.Ty.lifetimes]
          | true => simp [Value.toBC, BC.Ty.lifetimes])
      subst he
      exact ⟨rfl, rfl⟩
  | resBorrowActivate hl hb hd hdisj hsrc hout hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      have h₁ := FrameTransport.outFrames_of_envWrite hF hC hl hw₁ fun hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
      exact h₁.trans (FrameTransport.outFrames_of_envWrite hF₁ hC₁
        ((hw₁.read_disjoint hdisj).mpr hb) hw₂ fun hold _ =>
          (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim)
  | resBorrowCyclic hl hrv hd hvb hvb' hwv hβ hvis hvl hvl' hvl'' hw =>
      exact FrameTransport.outFrames_of_envWrite hF hC hl hw fun hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj hsrc hout hseq hw₁ hw₂ =>
      have h₁ := FrameTransport.outFrames_of_envWrite hF hC hl hw₁ fun _ _ => by
        cases vis with
        | false => exact ⟨by simp [Value.toBC], by simp [Value.initLfts]⟩
        | true => exact ⟨by simp [Value.toBC], by simp [Value.initLfts]⟩
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          cases vis with
          | false => simpa [Value.toBC, Value.initLfts] using hx
          | true =>
              simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
                at hx ⊢
              tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact h₁.trans (FrameTransport.outFrames_of_envWrite hF₁ hC₁
        ((hw₁.read_disjoint hdisj).mpr hb) hw₂ fun _ hvcf =>
          absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry]))
  | cyclicResBorrowMutReturn hl hrv hd hwv hseq₁ hsrc hout hseq₂ hβ hv hw =>
      exact FrameTransport.outFrames_of_envWrite hF hC hl hw fun hold _ =>
        (frozen_not_dead hgroup (hold (by simp [Value.initLfts])) hΘ hd).elim
  | cyclicResBorrowKeep hr hd hl hw =>
      exact FrameTransport.outFrames_of_envWrite hF hC hr hw fun _ hvcf =>
        absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry])
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      rw [endLft_frozen hgroup hΘ fun a ha => hold (by
          subst ha
          simp [Value.toBC, BC.Ty.lifetimes]),
        endLft_frozen hgroup hΘ fun a ha => hold (by
          subst ha
          simp [Value.toBC, BC.Ty.lifetimes])]
      exact ⟨rfl, rfl⟩
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      cases res with
      | false =>
          cases vis with
          | false => exact ⟨by simp [Value.toBC], rfl⟩
          | true => exact ⟨by simp [Value.toBC], rfl⟩
      | true =>
          have he : α = none := none_of_dead hgroup hΘ hd
            fun a ha => hold (by subst ha; simp [Value.toBC, BC.Ty.lifetimes])
          subst he
          exact ⟨rfl, rfl⟩
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine FrameTransport.outFrames_of_envWrite hF hC hr hw fun hold _ => ?_
      rw [endLft_frozen hgroup hΘ fun a ha => hold (by
          subst ha
          simp [Value.toBC, BC.Ty.lifetimes]),
        endLft_frozen hgroup hΘ fun a ha => hold (by
          subst ha
          simp [Value.toBC, BC.Ty.lifetimes])]
      exact ⟨rfl, rfl⟩
  | enlargeCyclicSets he =>
      exact FrameTransport.of_hiddenEq (enlargeCyclicSets_hiddenEq he).1.outFrames

/-- A run of `Reorg-EndLifetimes` runtime steps keeps `outer_frozen` and the absence of cycle
    entries at visible outer paths (`DirectReorgEnd.outerFramesFrozen`). -/
theorem ReorgEnd.outerFramesFrozen_cycleFree {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : ReorgEnd D Δ Θ Ω Ω')
    (hF : Env.OuterFramesFrozen Γ Ω) (hC : Ω.OuterCycleFree)
    (hΘ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Θ a := by
      first
        | exact fun a h => (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl h)
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl h)) :
    Env.OuterFramesFrozen Γ Ω' ∧ Ω'.OuterCycleFree := by
  induction h with
  | refl => exact ⟨hF, hC⟩
  | tail _ hstep ih => exact hstep.outerFramesFrozen hgroup ih.1 ih.2 hΘ

/-- A checked run of `Reorg-EndLifetimes` runtime steps transports the caller frames. -/
theorem ReorgEnd.Checked.namedOuterFrame {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : ReorgEnd.Checked D Δ Θ Ω Ω')
    (hF : Env.OuterFramesFrozen Γ Ω) (hC : Ω.OuterCycleFree)
    (hΘ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Θ a := by
      first
        | exact fun a h => (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl h)
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl h)) :
    FrameTransport Ω.outFrames Ω'.outFrames ∧ Env.OuterFramesFrozen Γ Ω' ∧
      Ω'.OuterCycleFree := by
  induction h with
  | refl => exact ⟨FrameTransport.refl _, hF, hC⟩
  | tail _ hlast ih =>
      obtain ⟨ht, hF₁, hC₁⟩ := ih
      exact ⟨ht.trans (DirectReorgEnd.namedOuterFrame hgroup hlast.1 hlast.2.2.1 hF₁ hC₁ hΘ),
        hlast.2.2.1.outerFramesFrozen hgroup hF₁ hC₁ hΘ⟩

mutual
/-- Ending the hard shared borrows keeps the BC view and the initial lifetimes of a value whose
    initial lifetimes are live: it only ends a shared borrow whose initial lifetime is dead,
    which BC sees only through its initial lifetime when its lifetime is not `∅`. -/
theorem Value.endHardShrBorrows_namedView (Ξ : BC.LftCtx) :
    ∀ v : Value, (∀ a ∈ v.initLfts, BC.LftLive Ξ a) →
      (v.endHardShrBorrows Ξ).toBC = v.toBC ∧ (v.endHardShrBorrows Ξ).initLfts = v.initLfts
  | .lit .. | .resBorrow .. | .cyclicResBorrow .. | .mutLoan .. | .cyclicMutLoan ..
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .bot none _ | .fnPtr .. => fun _ => by
      simp [Value.endHardShrBorrows]
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) => fun _ => by
      simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
  | .activatedResLoan _ _ _ _ _ _ | .activatedResBorrow _ _ _ _ _
  | .var _ _ | .cyclicMutBorrow _ _ _ _ _ _ _ _
  | .pinnedMutBorrow _ _ _ _ _ _ _ | .virtualMutLoan _ _ _ _ _ | .bot (some _) _ => fun _ => by
      simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
  | .cyclicResLoan vis _ _ _ _ _ _ _ => fun _ => by
      cases vis with
      | false => simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
      | true => simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
  | .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs => fun h => by
      cases res with
      | false =>
          cases vis with
          | false =>
              simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
          | true =>
              simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
      | true =>
          have ih := Value.endHardShrBorrows_namedView Ξ c fun a ha =>
            h a (by simp [Value.initLfts, ha])
          simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p c => fun h => by
      have ih := Value.endHardShrBorrows_namedView Ξ c fun a ha =>
        h a (by simp [Value.initLfts, ha])
      simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .shrLoan vis ℓ α c => fun h => by
      have ih := Value.endHardShrBorrows_namedView Ξ c fun a ha =>
        h a (by simpa [Value.initLfts] using ha)
      cases vis with
      | false =>
          simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
      | true =>
          simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .fakeMutLoan α c => fun h => by
      have ih := Value.endHardShrBorrows_namedView Ξ c fun a ha =>
        h a (by simpa [Value.initLfts] using ha)
      simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .box c => fun h => by
      have ih := Value.endHardShrBorrows_namedView Ξ c fun a ha =>
        h a (by simpa [Value.initLfts] using ha)
      simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .ifThenElse s b c τ_i_0 τ => fun h => by
      have ih := Value.endHardShrBorrows_namedView Ξ c fun a ha =>
        h a (by simpa [Value.initLfts] using ha)
      simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .tuple vs => fun h => by
      have ih := Values.endHardShrBorrows_namedView Ξ vs fun a ha =>
        h a (by simpa [Value.initLfts] using ha)
      simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .adt T n cons αs τs vs ηs ζ φ => fun h => by
      cases cons with
      | false =>
          cases αs with
          | none => simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
          | some αs =>
              obtain ⟨αs, θ₀⟩ := αs
              simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts]
      | true =>
          have ih := Values.endHardShrBorrows_namedView Ξ vs fun a ha =>
            h a (by simpa [Value.initLfts] using ha)
          simp [Value.endHardShrBorrows, Value.toBC, Value.initLfts, ih.1, ih.2]
  | .shrBorrow ℓ α₀ τ₀ α τ => fun h => by
      by_cases hl : BC.LftLive Ξ α₀
      · simp [Value.endHardShrBorrows, hl]
      · cases α with
        | none =>
            simp [Value.endHardShrBorrows, hl, Value.toBC, Value.initLfts]
        | some a => exact (hl (h α₀ (by simp [Value.initLfts]))).elim

theorem Values.endHardShrBorrows_namedView (Ξ : BC.LftCtx) :
    ∀ vs : List Value, (∀ a ∈ Values.initLfts vs, BC.LftLive Ξ a) →
      (Values.endHardShrBorrows Ξ vs).map Value.toBC = vs.map Value.toBC ∧
        Values.initLfts (Values.endHardShrBorrows Ξ vs) = Values.initLfts vs
  | [] => fun _ => ⟨rfl, rfl⟩
  | v :: vs => fun h => by
      have ihv := Value.endHardShrBorrows_namedView Ξ v fun a ha =>
        h a (by simp [Values.initLfts, ha])
      have ihs := Values.endHardShrBorrows_namedView Ξ vs fun a ha =>
        h a (by simp [Values.initLfts, ha])
      simp [Values.endHardShrBorrows, List.map_cons, Values.initLfts, ihv.1, ihv.2,
        ihs.1, ihs.2]
end

theorem Env.frames_endHardShrBorrows (Ξ : BC.LftCtx) (Ω : Env) :
    (Ω.endHardShrBorrows Ξ).frames = Ω.frames := by
  simp only [Env.endHardShrBorrows, Env.frames, List.map_map]
  apply List.map_congr_left
  intro e _
  cases e with
  | frame => rfl
  | binding b v => rfl

/-- Ending the hard shared borrows transports the caller frames: the initial lifetimes of the
    named caller bindings are frozen, hence live. -/
theorem FrameTransport.endHardShrBorrows_outFrames {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Θ : BC.LftCtx} {Ω : Env} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hF : Env.OuterFramesFrozen Γ Ω)
    (hΘ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Θ a := by
      first
        | exact fun a h => (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl h)
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl h)) :
    FrameTransport Ω.outFrames
      (Ω.endHardShrBorrows Θ).outFrames := by
  rw [batch_outFrames]
  refine ⟨(Env.frames_endHardShrBorrows _ _).symm, ?_⟩
  rw [Env.bindings_endHardShrBorrows]
  have key : ∀ bs : List (Binder × Value),
      (∀ x v, (BC.Binder.named x, v) ∈ bs → v.toBC.lifetimes ∪ v.initLfts ⊆ Γ.frozen) →
      List.Forall₂ NamedImage bs
        (bs.map fun p => (p.1, p.2.endHardShrBorrows Θ)) := by
    intro bs
    induction bs with
    | nil => intro _; exact .nil
    | cons p ps ih =>
        intro hfr
        refine .cons ⟨rfl, fun hn => ?_⟩
          (ih fun x v hm => hfr x v (List.mem_cons_of_mem _ hm))
        obtain ⟨b, v⟩ := p
        cases b with
        | anon => exact absurd rfl hn
        | named x =>
            obtain ⟨hto, hin⟩ := Value.endHardShrBorrows_namedView _ v fun a ha =>
              hΘ a ((hgroup.frozen_live
                (hfr x v List.mem_cons_self (Finset.mem_union_right _ ha))))
            exact ⟨ViewImage.of_eq hto, hin⟩
  exact key _ hF

/-- A named binding whose BC lifetimes are live in `Ξ` has an ending in `Ξ` with the same BC
    view and initial lifetimes. -/
theorem Value.EndLifetimes.exists_namedView {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) (hnone : v.noLifetimeFor Ξ)
    (hlive : ∀ a ∈ v.toBC.lifetimes, BC.LftLive Ξ a) :
    ∃ v', v.EndLifetimes D Ξ v' ∧ v'.toBC = v.toBC ∧ v'.initLfts = v.initLfts := by
  have hrefl : BC.Ty.EndLifetimes D Ξ v.toBC v.toBC :=
    BC.Ty.EndLifetimes.refl_of_noLifetime hD
      (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed _
        (BC.Ty.allLive_of_lifetimes _ hlive) hw.toBC_closed) hw.toBCWF
  obtain ⟨v', hend, hto⟩ := Value.endLifetimes_lift hD Ξ v v.toBC hw hnone hrefl
  exact ⟨v', hend, hto, hend.initLfts_eq⟩

/-- Pointwise endings of a list of environment elements can be chosen to keep the BC view and
    the initial lifetimes of every named binding, keeping the given ending of the anonymous
    ones. -/
theorem Env.EndLifetimes.namedEndings {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hD : D.WellFormed) :
    ∀ {es es₁ : List EnvElem},
      ((Env.mk es).frames = (Env.mk es₁).frames ∧ List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2)
        (Env.mk es).bindings (Env.mk es₁).bindings) →
      (∀ b ∈ (Env.mk es).bindings, b.2.WeakWellFormed D Δ) →
      (∀ b ∈ (Env.mk es).bindings, b.2.noLifetimeFor Ξ) →
      (∀ x v, (BC.Binder.named x, v) ∈ (Env.mk es).bindings →
        ∀ a ∈ v.toBC.lifetimes, BC.LftLive Ξ a) →
      ∃ es', ((Env.mk es).frames = (Env.mk es').frames ∧ List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2)
        (Env.mk es).bindings (Env.mk es').bindings) ∧
        FrameTransport (Env.mk es) (Env.mk es')
  | [], [], _, _, _, _ => ⟨[], ⟨rfl, .nil⟩, FrameTransport.refl _⟩
  | [], _ :: _, h, _, _, _ => by simp [Env.frames] at h
  | _ :: _, [], h, _, _, _ => by simp [Env.frames] at h
  | .frame :: _, .binding _ _ :: _, h, _, _, _ => by simp [Env.frames] at h
  | .binding _ _ :: _, .frame :: _, h, _, _, _ => by simp [Env.frames] at h
  | .frame :: es, .frame :: es₁, h, hw, hnone, hlive => by
      obtain ⟨es', ⟨hf, hr⟩, ht⟩ := Env.EndLifetimes.namedEndings hD (es := es) (es₁ := es₁)
        ⟨(List.cons.inj h.1).2, h.2⟩ hw hnone hlive
      exact ⟨.frame :: es', ⟨congrArg (List.cons true) hf, hr⟩,
        ⟨congrArg (List.cons true) ht.frames, ht.bindings⟩⟩
  | .binding b v :: es, .binding b₁ v₁ :: es₁, h, hw, hnone, hlive => by
      have hb : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2)
          ((b, v) :: (Env.mk es).bindings) ((b₁, v₁) :: (Env.mk es₁).bindings) := h.2
      cases hb with
      | cons hhead htail =>
          obtain ⟨hb₁, hend₁⟩ := hhead
          change b = b₁ at hb₁
          subst hb₁
          obtain ⟨es', ⟨hf, hr⟩, ht⟩ := Env.EndLifetimes.namedEndings hD (es := es) (es₁ := es₁)
            ⟨(List.cons.inj h.1).2, htail⟩ (fun q hq => hw q (List.mem_cons_of_mem _ hq))
            (fun q hq => hnone q (List.mem_cons_of_mem _ hq))
            (fun x w hm => hlive x w (List.mem_cons_of_mem _ hm))
          cases b with
          | anon =>
              exact ⟨.binding .anon v₁ :: es', ⟨congrArg (List.cons false) hf,
                  .cons ⟨rfl, hend₁⟩ hr⟩,
                ⟨congrArg (List.cons false) ht.frames,
                  .cons ⟨rfl, fun hn => absurd rfl hn⟩ ht.bindings⟩⟩
          | named x =>
              obtain ⟨v', hend, hto, hin⟩ := Value.EndLifetimes.exists_namedView hD
                (hw _ List.mem_cons_self) (hnone _ List.mem_cons_self)
                (hlive x v List.mem_cons_self)
              exact ⟨.binding (.named x) v' :: es', ⟨congrArg (List.cons false) hf,
                  .cons ⟨rfl, hend⟩ hr⟩,
                ⟨congrArg (List.cons false) ht.frames,
                  .cons (NamedImage.of_eq hto hin) ht.bindings⟩⟩

/-- Keep an actual current-frame metadata result and choose, for the caller frames, endings
    that keep the BC view and the initial lifetimes of every named caller binding
    (`Env.EndLifetimes.namedEndings`). The bindings end in a fixed context `Ξ`. -/
theorem select_metadata_named_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Ω Ω₁ : Env} (hD : D.WellFormed)
    (h : Ω.frames = Ω₁.frames ∧ List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) Ω.bindings Ω₁.bindings)
    (hw : ∀ b ∈ Ω.outFrames.bindings, b.2.WeakWellFormed D Δ)
    (hnone : ∀ b ∈ Ω.outFrames.bindings, b.2.noLifetimeFor Ξ)
    (hlive : ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, BC.LftLive Ξ a) :
    ∃ Ω' : Env, (Ω.frames = Ω'.frames ∧ List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) Ω.bindings Ω'.bindings) ∧
      Ω'.curFrame.bindings = Ω₁.curFrame.bindings ∧
      FrameTransport Ω.outFrames Ω'.outFrames := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω₁ with
      | nil =>
          cases Ω₁ with
          | mk es₁ =>
              cases es₁ with
              | nil => exact ⟨⟨[]⟩, h, rfl, FrameTransport.refl _⟩
              | cons e es =>
                  have hf := h.1
                  simp [Env.frames] at hf
      | cons e es ih =>
          cases Ω₁ with
          | mk es₁ =>
              cases es₁ with
              | nil =>
                  have hf := h.1
                  simp [Env.frames] at hf
              | cons e₁ es₁ =>
                  cases e with
                  | frame =>
                      cases e₁ with
                      | frame =>
                          obtain ⟨es', hend, ht⟩ := Env.EndLifetimes.namedEndings hD
                            (es := .frame :: es) (es₁ := .frame :: es₁) h hw hnone hlive
                          exact ⟨⟨es'⟩, hend, by
                            cases es' with
                            | nil =>
                                have hf := hend.1
                                simp [Env.frames] at hf
                            | cons e' es' =>
                                cases e' with
                                | frame => rfl
                                | binding b' v' =>
                                    have hf := hend.1
                                    simp [Env.frames] at hf, ht.outFrames⟩
                      | binding b₁ v₁ =>
                          have hf := h.1
                          simp [Env.frames] at hf
                  | binding b v =>
                      cases e₁ with
                      | frame =>
                          have hf := h.1
                          simp [Env.frames] at hf
                      | binding b₁ v₁ =>
                          have hf : (Env.mk es).frames = (Env.mk es₁).frames := by
                            simpa [Env.frames] using h.1
                          cases h.2 with
                          | cons hhead htail =>
                              obtain ⟨Ω', hend, hcur, hout⟩ :=
                                ih (Ω₁ := ⟨es₁⟩) ⟨hf, htail⟩ hw hnone hlive
                              refine ⟨Env.consBinding (b₁, v₁) Ω', ⟨?_, ?_⟩, ?_, ?_⟩
                              · simpa [Env.frames, Env.consBinding] using
                                  congrArg (List.cons false) hend.1
                              · exact List.Forall₂.cons hhead hend.2
                              · simpa [Env.consBinding, Env.curFrame, Env.bindings] using
                                  congrArg (List.cons (b₁, v₁)) hcur
                              · exact hout

end BorrowCheck.LLBCA.Call

end
