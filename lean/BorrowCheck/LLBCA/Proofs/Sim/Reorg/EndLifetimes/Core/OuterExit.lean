module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

/-! # The framing rule across the runtime phase of `Reorg-EndLifetimes`

`outer_frozen` (`doc/Proofs/llbca.typ`, § Environments) is required at BC-step boundaries. Across
the runtime phase of `Reorg-EndLifetimes` it is kept step by step together with a second fact
about the named bindings of the outer frames: no cyclic reserved borrow and no cyclic mutable loan
sits at a visible path (`Env.OuterCycleFree`). At phase entry this follows from `closed_cycles`.
A step then writes at a visible outer path only:
- by keeping or shrinking the BC view and the initial lifetimes (the borrow or loan only loses a
  dead current lifetime, or a pinned borrow becomes a dead or cyclic one with the same view, or a
  cyclic reserved loan becomes a mutable loan with the same view);
- never by ending a borrow or loan whose initial lifetime is visible there, since that lifetime is
  frozen, hence live (`NoOutliveFrozen`);
- never at a cyclic reserved borrow or a cyclic mutable loan (`Env.OuterCycleFree`).
So the BC views and initial lifetimes of the named outer bindings stay frozen
(`Env.OuterFramesFrozen.reorgEnd_exit`). -/

namespace BorrowCheck.LLBCA

/-- The cyclic reserved borrows and the cyclic mutable loans: the values that only sit below a
    cyclic retained content (`closed_cycles`). -/
def Value.isCycleEntry : Value → Bool
  | .cyclicResBorrow .. => true
  | .cyclicMutLoan .. => true
  | _ => false

/-- No cycle entry at a visible path of `v`. -/
def Value.VisCycleFree (v : Value) : Prop :=
  ∀ S r, Read v S r → v.VisibleAlong S → r.isCycleEntry = false

/-- No cycle entry at a visible path of a named binding of an outer frame. -/
def Env.OuterCycleFree (Ω : Env) : Prop :=
  ∀ {π : Path} {r : Value}, EnvRead Ω π r → Ω.VisiblePath π → Ω.OutsideCurFrame π →
    r.isCycleEntry = false

/-- A value whose visible children are those of a value without visible cycle entries, and which
    is not a cycle entry itself, has no visible cycle entry. -/
theorem Value.VisCycleFree.of_visibleChildAt {old new : Value} (hold : old.VisCycleFree)
    (hnew : new.isCycleEntry = false)
    (hch : ∀ e, new.visibleChildAt e = old.visibleChildAt e) : new.VisCycleFree := by
  intro S r hr hvis
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hnew
  | cons e S =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hvis
      obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c := Option.some.inj ((Value.childAt_of_visibleChildAt hc).symm.trans hc' |>.symm)
      rw [hch] at hc
      exact hold (e :: S) r (Read.cons_iff.mpr ⟨c', Value.childAt_of_visibleChildAt hc, hcr⟩)
        (Value.visibleAlong_cons.mpr ⟨c', hc, hcv⟩)

/-- A value with no visible child that is not a cycle entry has no visible cycle entry. -/
theorem Value.VisCycleFree.of_leaf {v : Value} (hv : v.isCycleEntry = false)
    (hch : ∀ e, v.visibleChildAt e = none) : v.VisCycleFree := by
  intro S r hr hvis
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hv
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvis
      rw [hch] at hc
      cases hc

/-- Writing below the top of a value keeps its constructor, so its cycle-entry tag. -/
theorem Write.isCycleEntry_of_cons {old new r : Value} {e : PathElem} {S : PathElems}
    (hw : Write old (e :: S) new r) : r.isCycleEntry = old.isCycleEntry := by
  cases hw with
  | base hP => cases hP
  | var hv _ hout | derefBox hv _ hout | derefMutBorrow hv _ hout | cyclicMutBorrow hv _ hout
  | pinnedMutBorrow hv _ hout | virtualMutLoan hv _ hout | fakeMutLoan hv _ hout
  | bot hv _ hout | deadMutBorrow hv _ hout | deadShrBorrow hv _ hout
  | shrLoan hv _ hout | activatedResBorrow hv _ hout | resLoan hv _ hout
  | activatedResLoan hv _ hout | cyclicResLoan hv _ hout | ifThenElse hv _ hout =>
      subst hv hout
      rfl
  | fieldTuple hv _ _ hout | fieldAdt hv _ _ hout | fieldVariants hv _ _ hout =>
      subst hv hout
      rfl

/-- The values read below a visible outer path have no visible cycle entry. -/
theorem Env.OuterCycleFree.read {Ω : Env} (h : Ω.OuterCycleFree) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hvis : Ω.VisiblePath π) (hout : Ω.OutsideCurFrame π) :
    v.VisCycleFree := by
  intro S r hrS hvS
  obtain ⟨pos, P⟩ := π
  exact h (EnvRead.append hr hrS) ((hr.visiblePath_append S).mpr ⟨hvis, hvS⟩) hout

/-- `closed_cycles` puts every cycle entry below a cyclic retained content, which no visible path
    enters. -/
theorem Env.ClosedCycles.outerCycleFree {Ω : Env} (h : Ω.ClosedCycles) : Ω.OuterCycleFree := by
  intro π r hr hvis _
  cases hr' : r.isCycleEntry with
  | false => rfl
  | true =>
      exfalso
      cases r with
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := h.1 hr
          obtain ⟨hpos, S, hS⟩ := hpre
          obtain ⟨pos, P⟩ := π
          obtain ⟨posb, Pb⟩ := π_b
          simp only at hpos hS
          subst hpos hS
          have hpath : (⟨posb, Pb⟩ : Path) ++ (PathElem.cycle :: S) =
              ⟨posb, Pb ++ [PathElem.cycle] ++ S⟩ :=
            congrArg (Path.mk posb) (by simp)
          have hvis' := (hb.visiblePath_append (PathElem.cycle :: S)).mp
            (by rw [hpath]; exact hvis)
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvis'.2
          simp [Value.visibleChildAt] at hc
      | cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs =>
          obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hpre⟩ := h.2 hr
          obtain ⟨hpos, S, hS⟩ := hpre
          obtain ⟨pos, P⟩ := π
          obtain ⟨posl, Pl⟩ := π_l
          simp only at hpos hS
          subst hpos hS
          have hpath : (⟨posl, Pl⟩ : Path) ++ (PathElem.loan :: S) =
              ⟨posl, Pl ++ [PathElem.loan] ++ S⟩ :=
            congrArg (Path.mk posl) (by simp)
          have hvis' := (hl.visiblePath_append (PathElem.loan :: S)).mp
            (by rw [hpath]; exact hvis)
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvis'.2
          simp [Value.visibleChildAt] at hc
      | _ => simp [Value.isCycleEntry] at hr'

/-- The named bindings of the outer frames, by index. -/
theorem Env.mem_outFrames_bindings_iff {Ω : Env} {p : Binder × Value} :
    p ∈ Ω.outFrames.bindings ↔
      ∃ i, Ω.curFrame.bindings.length ≤ i ∧ Ω.bindings[i]? = some p := by
  rw [Env.outFrames_bindings, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨Ω.curFrame.bindings.length + j, by omega, ?_⟩
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)]
    simpa using hj
  · rintro ⟨i, hi, hget⟩
    refine ⟨i - Ω.curFrame.bindings.length, ?_⟩
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hi] at hget
    exact hget

/-- **One write keeps the framing pair.** The rule-specific obligation `hnew` is only asked at a
    visible outer path, where the value read there has frozen BC lifetimes and initial lifetimes and
    no visible cycle entry. -/
theorem Env.OuterFramesFrozen.envWrite_cycleFree {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hF : Env.OuterFramesFrozen Γ Ω) (hC : Ω.OuterCycleFree)
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hnew : Ω.VisiblePath π → Ω.OutsideCurFrame π →
      old.toBC.lifetimes ∪ old.initLfts ⊆ Γ.frozen → old.VisCycleFree →
      new.toBC.lifetimes ∪ new.initLfts ⊆ Γ.frozen ∧ new.VisCycleFree) :
    Env.OuterFramesFrozen Γ Ω' ∧ Ω'.OuterCycleFree := by
  cases hwrite with
  | @base root root' hlook hw hΩ =>
  subst hΩ
  obtain ⟨hlook', hr⟩ := hread
  have hroot0 := Option.some.inj (hlook.symm.trans hlook')
  subst hroot0
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
  change root₀ = root at hroot
  subst root₀
  have hlen := Env.curFrame_bindings_length_update Ω π.pos root'
  have hbind := Env.bindings_update Ω π.pos root' hget
  have hπlt : π.pos < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  /- The obligation at a visible outer path. -/
  have hvisObl : ∀ x, b = .named x → Ω.curFrame.bindings.length ≤ π.pos →
      root.VisibleAlong π.projs →
      new.toBC.lifetimes ∪ new.initLfts ⊆ Γ.frozen ∧ new.VisCycleFree := by
    intro x hx hle hvis
    subst hx
    have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
      Env.mem_outFrames_bindings_iff.mpr ⟨π.pos, hle, hget⟩
    have hvp : Ω.VisiblePath π := ⟨x, root, hget, hvis⟩
    have hrootF := hF x root hmem
    have hold : old.toBC.lifetimes ∪ old.initLfts ⊆ Γ.frozen :=
      (Finset.union_subset_union (hr.toBC_lifetimes_subset hvis) (hr.initLfts_subset hvis)).trans
        hrootF
    exact hnew hvp hle hold (hC.read (.base hlook hr) hvp hle)
  refine ⟨?_, ?_⟩
  · intro x v hp
    obtain ⟨i, hi, hgi⟩ := Env.mem_outFrames_bindings_iff.mp hp
    rw [hlen] at hi
    rw [hbind] at hgi
    by_cases hiπ : i = π.pos
    · subst hiπ
      rw [List.getElem?_set_self hπlt] at hgi
      simp only [Option.some.injEq, Prod.mk.injEq] at hgi
      obtain ⟨rfl, rfl⟩ := hgi
      have hrootF := hF x root (Env.mem_outFrames_bindings_iff.mpr ⟨π.pos, hi, hget⟩)
      by_cases hvis : root.VisibleAlong π.projs
      · obtain ⟨hnF, -⟩ := hvisObl x rfl hi hvis
        rcases hw.outerLfts hr with hsub | ⟨-, hsub⟩
        · exact hsub.trans hrootF
        · exact hsub.trans (Finset.union_subset hrootF hnF)
      · obtain ⟨hto, hinit⟩ := hw.outer_eq_of_not_visibleAlong hvis
        rw [hto, hinit]
        exact hrootF
    · rw [List.getElem?_set_ne (Ne.symm hiπ)] at hgi
      exact hF x v (Env.mem_outFrames_bindings_iff.mpr ⟨i, hi, hgi⟩)
  · intro q r hrq hvq hoq
    have hwrite : EnvWrite Ω π new (Ω.update π.pos root') := .base hlook hw rfl
    have hoq' : Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame at hoq ⊢
      rwa [hlen] at hoq
    rcases hwrite.read_cases hrq with ⟨hdisj, hrq₀⟩ | ⟨S, rfl, hnS⟩ | ⟨S, hπq, hS, old', hold', hwo⟩
    · refine hC hrq₀ ?_ hoq'
      refine (hwrite.visiblePath_iff q ?_).mp hvq
      intro e S he
      subst he
      exact hdisj.1 ⟨rfl, List.prefix_append _ _⟩
    · obtain ⟨hvπ, hvS⟩ := (hwrite.visiblePath_append S).mp hvq
      obtain ⟨x, u, hu, hvis⟩ := hvπ
      rw [hget] at hu
      simp only [Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact (hvisObl x rfl hoq' hvis).2 S r hnS hvS
    · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
      rw [hwo.isCycleEntry_of_cons]
      refine hC hold' ?_ hoq'
      refine (hwrite.visiblePath_iff q ?_).mp hvq
      intro e' S'' he
      have h1 := congrArg Path.projs he
      have h2 := congrArg Path.projs hπq
      simp only [Path.append_projs] at h1 h2
      rw [h1] at h2
      simp at h2

theorem Value.isCycleEntry_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.isCycleEntry = v.isCycleEntry := by
  cases v with
  | bot ov τ =>
      cases ov with
      | none => rfl
      | some w => rfl
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => rfl
      | some w => rfl
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => rfl

/-- `Env.OuterCycleFree` only looks at visible outer paths and at the constructors read there,
    which the stored cyclic sets do not affect. -/
theorem Env.OuterCycleFree.of_cyclicSetsEq {Ω Ω' : Env} (h : Ω.OuterCycleFree)
    (heq : Env.CyclicSetsEq Ω Ω') : Ω'.OuterCycleFree := by
  intro π r hr hvis hout
  obtain ⟨r₀, hr₀, he⟩ := hr.cyclicSetsEq heq.symm
  rw [← Value.isCycleEntry_eraseCyclicSets, he, Value.isCycleEntry_eraseCyclicSets]
  exact h hr₀ ((heq.visiblePath_iff π).mpr hvis) ((heq.outsideCurFrame_iff π).mpr hout)

private theorem frozen_not_dead {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) {old : Value} {α : Lifetime}
    (hmem : α ∈ old.initLfts) (hold : old.toBC.lifetimes ∪ old.initLfts ⊆ Γ.frozen)
    (hΞ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Ξ a)
    (hd : BC.LftDead Ξ (some α)) : False := by
  cases hd with
  | dead hdeq hn => cases hdeq; exact hn (hΞ α (hgroup.frozen_live (hold (Finset.mem_union_right _ hmem))))
  | emptyDead hdeq => cases hdeq

private theorem not_cycleEntry {old : Value} (h : old.VisCycleFree) :
    old.isCycleEntry = false :=
  h [] old (.base rfl rfl) (Value.visibleAlong_nil _)

private theorem endLft_eq_some {Γ : BC.LftCtx} {α : Option Lifetime} {x : Lifetime}
    (h : Γ.endLft α = some x) : α = some x := by
  unfold BC.LftCtx.endLft at h
  split at h
  · cases h
  · exact h

set_option maxHeartbeats 800000 in
/-- **One runtime step of `Reorg-EndLifetimes` keeps the framing pair** (`outer_frozen` and no
    cycle entry at a visible outer path). -/
theorem DirectReorgEnd.outerFramesFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : DirectReorgEnd D Δ Ξ Ω Ω')
    (hF : Env.OuterFramesFrozen Γ Ω) (hC : Ω.OuterCycleFree)
    (hΞ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Ξ a := by
      first
        | exact fun a h => (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl h)
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl h)) :
    Env.OuterFramesFrozen Γ Ω' ∧ Ω'.OuterCycleFree := by
  cases h with
  | deadMutBorrow hr hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | deadShrBorrow hr hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | shrBorrowKeep hr hd hl hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | shrBorrowKill hr hd hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | @shrLoan π vis ℓ α v hr hd hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold hvcf => ⟨fun x hx => hold ?_, ?_⟩
      · cases vis with
        | false => simpa [Value.toBC, Value.initLfts] using hx
        | true =>
            simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
              at hx ⊢
            tauto
      · exact hvcf.of_visibleChildAt rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | mutBorrowKeep hr hd hl hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold hvcf => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact hvcf.of_visibleChildAt rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | pinnedMutBorrowReset hr hd hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold hvcf => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact hvcf.of_visibleChildAt rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | mutBorrowKill hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
      exact hF₁.envWrite_cycleFree hC₁ ((hw₁.read_disjoint hdisj).mpr hl) hw₂ fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
  | virtualMutLoan hl hd hα hsrc hout hseq hw =>
      exact hF.envWrite_cycleFree hC hl hw fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
  | fakeMutLoan hr hd hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold hvcf => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact hvcf.of_visibleChildAt rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicMutBorrowKeep hr hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicMutLoan hr hd hw =>
      exact hF.envWrite_cycleFree hC hr hw fun _ _ _ hvcf =>
        absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry])
  | mutBorrowCyclic hb hl hd hα hwv hw =>
      exact hF.envWrite_cycleFree hC hb hw fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
  | pinnedMutBorrowKill hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact hF₁.envWrite_cycleFree hC₁ ((hw₁.read_disjoint hdisj).mpr hl) hw₂ fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
  | pinnedMutBorrowCyclic hb hl hd hα hwv hw =>
      refine hF.envWrite_cycleFree hC hb hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | cyclicMutBorrow hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
        ⟨fun x hx => hold (by
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
          tauto), .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
      exact hF₁.envWrite_cycleFree hC₁ ((hw₁.read_disjoint hdisj).mpr hl) hw₂ fun _ _ _ hvcf =>
        absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry])
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd hl hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · cases res with
        | false =>
            simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
              at hx ⊢
            tauto
        | true =>
            simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
              at hx ⊢
            tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | resBorrowActivate hl hb hd hdisj hsrc hout hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
      exact hF₁.envWrite_cycleFree hC₁ ((hw₁.read_disjoint hdisj).mpr hb) hw₂ fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
  | resBorrowCyclic hl hrv hd hvb hvb' hwv hβ hvis hvl hvl' hvl'' hw =>
      exact hF.envWrite_cycleFree hC hl hw fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj hsrc hout hseq hw₁ hw₂ =>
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
      exact hF₁.envWrite_cycleFree hC₁ ((hw₁.read_disjoint hdisj).mpr hb) hw₂ fun _ _ _ hvcf =>
        absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry])
  | cyclicResBorrowMutReturn hl hrv hd hwv hseq₁ hsrc hout hseq₂ hβ hv hw =>
      exact hF.envWrite_cycleFree hC hl hw fun _ _ hold _ =>
        (frozen_not_dead hgroup (by simp [Value.initLfts]) hold hΞ hd).elim
  | cyclicResBorrowKeep hr hd hl hw =>
      exact hF.envWrite_cycleFree hC hr hw fun _ _ _ hvcf =>
        absurd (not_cycleEntry hvcf) (by simp [Value.isCycleEntry])
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
      subst hα hβ
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · have h₁ := @endLft_eq_some Ξ α x
        have h₂ := @endLft_eq_some Ξ β x
        simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold hvcf => ⟨fun x hx => hold ?_, ?_⟩
      · cases res with
        | false =>
            cases vis with
            | false => simpa [Value.toBC, Value.initLfts] using hx
            | true => simpa [Value.toBC, Value.initLfts] using hx
        | true =>
            simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
              at hx ⊢
            tauto
      · cases res with
        | false =>
            exact hvcf.of_visibleChildAt rfl fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => rfl
        | true =>
            exact hvcf.of_visibleChildAt rfl fun e => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
      subst hα hβ
      refine hF.envWrite_cycleFree hC hr hw fun _ _ hold _ => ⟨fun x hx => hold ?_, ?_⟩
      · have h₁ := @endLft_eq_some Ξ α x
        have h₂ := @endLft_eq_some Ξ β x
        simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto
      · exact .of_leaf rfl fun e => by
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | enlargeCyclicSets he =>
      have heq := EnlargeCyclicSets.cyclicSetsEq he
      exact ⟨Env.OuterFramesFrozen.of_cyclicSetsEq hF heq, hC.of_cyclicSetsEq heq⟩

/-- `Env.OuterFramesFrozen.reorgEnd_exit`, together with the absence of cycle entries at visible
    outer paths. -/
theorem Env.OuterFramesFrozen.reorgEnd_exit_cycleFree {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : Env.OuterFramesFrozen Γ Ω) (hclosed : Ω.ClosedCycles)
    (hsteps : ReorgEnd D Δ Ξ Ω Ω')
    (hΞ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Ξ a := by
      first
        | exact fun a h => (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl h)
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl h)) :
    Env.OuterFramesFrozen Γ Ω' ∧ Ω'.OuterCycleFree := by
  induction hsteps with
  | refl => exact ⟨h, hclosed.outerCycleFree⟩
  | tail _ hstep ih => exact hstep.outerFramesFrozen hgroup ih.1 ih.2 hΞ

/-- **The *outer frames are frozen* invariant at the exit of the runtime phase of
    `Reorg-EndLifetimes`.** It holds at phase entry together with `closed_cycles`; every runtime
    step keeps it, along with the absence of cycle entries at visible outer paths
    (`DirectReorgEnd.outerFramesFrozen`). In between it may not hold for the intermediate
    environments of a step; it holds between steps. -/
theorem Env.OuterFramesFrozen.reorgEnd_exit {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : Env.OuterFramesFrozen Γ Ω) (hclosed : Ω.ClosedCycles)
    (hsteps : ReorgEnd D Δ Ξ Ω Ω')
    (hΞ : ∀ a, BC.LftLive (Γ.kill Alpha) a → BC.LftLive Ξ a := by
      first
        | exact fun a h => (BC.LftCtx.extend_nil_live _ _ a).2 (Or.inl h)
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 (Or.inl h)) :
    Env.OuterFramesFrozen Γ Ω' :=
  (h.reorgEnd_exit_cycleFree hgroup hclosed hsteps hΞ).1

/-- The context whose live and frozen lifetimes are `F`, with no constraint: `outer_frozen`
    against a fixed frozen set is the stored form in it. -/
def Env.frozenCtx (F : Finset Lifetime) : BC.LftCtx :=
  ⟨F, F, ∅, fun _ h => h, by simp⟩

/-- `Env.frozenCtx F` outlives nothing it kills at `∅`. -/
theorem Env.frozenCtx_noOutlive (F : Finset Lifetime) : BC.NoOutliveFrozen (Env.frozenCtx F) ∅ := by
  intro a ha
  show a ∈ ((Env.frozenCtx F).kill ∅).live
  simpa [BC.LftCtx.kill, Env.frozenCtx, BC.LftFrozen] using ha

theorem Env.frozenCtx_killSet_live {F : Finset Lifetime} {a : Lifetime}
    (ha : BC.LftLive ((Env.frozenCtx F).kill ∅) a) : a ∈ F := by
  have h' : a ∈ ((Env.frozenCtx F).kill ∅).live := ha
  simpa [BC.LftCtx.kill, Env.frozenCtx] using h'

/-- **One runtime step keeps `outer_frozen` against any frozen set live in the step context**
    (the stored lemma at `Env.frozenCtx Γf.frozen`). -/
theorem DirectReorgEnd.outerFramesFrozen_of_live {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γf Ξ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Ξ Ω Ω')
    (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hlive : ∀ a ∈ Γf.frozen, BC.LftLive Ξ a) :
    Env.OuterFramesFrozen Γf Ω' ∧ Ω'.OuterCycleFree :=
  DirectReorgEnd.outerFramesFrozen (Γ := Env.frozenCtx Γf.frozen) (Alpha := ∅)
    (Env.frozenCtx_noOutlive _) h hF hC fun a ha => hlive a (Env.frozenCtx_killSet_live ha)

/-- **`outer_frozen` in `Γ^Ω` at the exit of the runtime phase of `Reorg-EndLifetimes`**, with the
    absence of cycle entries at visible outer paths (the `Γ^Ω` form of
    `Env.OuterFramesFrozen.reorgEnd_exit_cycleFree`). The frozen lifetimes of `Γ^Ω` are those of
    `Γ`, which survive the kill (`no_outlive_frozen`), and `frz(Γ, Ω)`, whose lifetimes are hidden:
    both stay live in the context of the steps, so no step ends them. The steps keep `Γ^Ω`
    (`ReorgEnd.hctx_eq`), hence its frozen set. Body-independent: `outer_frozen` reads `Γ^Ω`
    itself, not an alias. -/
theorem Env.OuterFrozen.reorgEnd_exit_cycleFree {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : Env.OuterFrozen Γ Ω) (hclosed : Ω.ClosedCycles)
    (hsteps : ReorgEnd D Δ Ξ Ω Ω')
    (hΞ : ∀ a, a ∈ (Γ.kill Alpha).live ∨ a ∈ Ω.hidden → BC.LftLive Ξ a := by
      first
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 h) :
    Env.OuterFrozen Γ Ω' ∧ Ω'.OuterCycleFree := by
  set F := (Env.hctx Γ Ω).frozen
  have hgroupF : BC.NoOutliveFrozen (Env.frozenCtx F) ∅ := Env.frozenCtx_noOutlive F
  have hΞF : ∀ a, BC.LftLive ((Env.frozenCtx F).kill ∅) a → BC.LftLive Ξ a := by
    intro a ha
    have haF : a ∈ F := Env.frozenCtx_killSet_live ha
    rcases Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from haF) with hf | hf
    · exact hΞ a (.inl (hgroup.frozen_live hf))
    · exact hΞ a (.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hf)))
  obtain ⟨hF', hC'⟩ := Env.OuterFramesFrozen.reorgEnd_exit_cycleFree (Γ := Env.frozenCtx F)
    hgroupF h hclosed hsteps hΞF
  refine ⟨fun x v hm => ?_, hC'⟩
  rw [ReorgEnd.hctx_eq hsteps]
  exact hF' x v hm

/-- `Env.OuterFrozen.reorgEnd_exit_cycleFree` without the cycle entries. -/
theorem Env.OuterFrozen.reorgEnd_exit {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : Env.OuterFrozen Γ Ω) (hclosed : Ω.ClosedCycles)
    (hsteps : ReorgEnd D Δ Ξ Ω Ω')
    (hΞ : ∀ a, a ∈ (Γ.kill Alpha).live ∨ a ∈ Ω.hidden → BC.LftLive Ξ a := by
      first
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 h) :
    Env.OuterFrozen Γ Ω' :=
  (h.reorgEnd_exit_cycleFree hgroup hclosed hsteps hΞ).1

end BorrowCheck.LLBCA

end
