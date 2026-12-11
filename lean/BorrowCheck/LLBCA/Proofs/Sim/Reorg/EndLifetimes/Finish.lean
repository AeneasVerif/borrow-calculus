module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.EndAnchors
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.Shape
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LCvClose
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnPtrEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.EndLifetimes.childAt
    {Ξ : BC.LftCtx} {v v' child : Value}
    {e : PathElem}
    (hend : v.EndLifetimes D Ξ v')
    (hchild : v.childAt e = some child) :
    ∃ child', v'.childAt e = some child' ∧
      child.EndLifetimes D Ξ child' := by
  cases hend with
  | ifThenElse hs ht hi ho =>
      subst_vars
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hi⟩
      | var | deref | loan | cycle | bot | field => cases hchild
  | resLoan hs ht hp hc hf hn hseq | cyclicResLoan hs ht hf hn hseq hc
  | activatedResLoan hs ht hp hct hf hc | activatedResBorrow hs ht hp hf hc =>
      subst_vars
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hc⟩
      | var | deref | cycle | bot | field | ifThenElse => cases hchild
  | resBorrow hs ht hp hn hseq hf₀ hf | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => cases hchild
  | var hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | lit hsource htarget =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | fnPtr hsource htarget _ hτ =>
      subst_vars
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hchild
  | tuple hsource htarget hlen hcomponents =>
      rename_i vs vs'
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field i =>
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hchild
          subst child
          have hiTarget : i < vs'.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hiTarget,
            hcomponents i hi⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | mutLoan hsource htarget hfuture hlen hcomponents =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | mutBorrow hsource htarget hpin hpromise hcurrent =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hcurrent⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | cyclicMutLoan hsource htarget hfuture hlen hcomponents =>
      subst_vars
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner =>
      subst_vars
      cases e with
      | ifThenElse => cases hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | field i => simp [Value.childAt] at hchild
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner =>
      subst_vars
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hchild
  | virtualMutLoan hsource htarget hinner hfuture hlen hcomponents =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | fakeMutLoan hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | shrLoan hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | shrBorrow hsource htarget hpromise hcurrent =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadShrBorrowNone hsource htarget htype₀ htype =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadShrBorrowSome hsource htarget htype₀ htype hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | box hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | botNone hsource htarget =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | botSome hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | @adt _ _ _ _ _ _ _ _ _ _ υs υs' _ _ _ _ hsource htarget hlenα hαs hlenτ' hτ' _ hlenυ hυ =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child
          have hfTarget : f < υs'.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfTarget, hυ f hf⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | @cons _ _ _ _ _ _ υs υs' hsource htarget hlenτ' hτ' hlenυ hυ =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child
          have hfTarget : f < υs'.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfTarget, hυ f hf⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | @variants _ _ _ _ _ _ υs υs' _ _ hsource htarget hlenυ hυ hbc =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child
          have hfTarget : f < υs'.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfTarget, hυ f hf⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild

private theorem Value.EndLifetimes.read
    {Ξ : BC.LftCtx}
    {v v' r : Value} {P : PathElems}
    (hend : v.EndLifetimes D Ξ v')
    (hread : Read v P r) :
    ∃ r', Read v' P r' ∧ r.EndLifetimes D Ξ r' := by
  induction P generalizing v v' r with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      subst r
      exact ⟨v', .base rfl rfl, hend⟩
  | cons e P ih =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      obtain ⟨child', hchild', hendChild⟩ :=
        hend.childAt hchild
      obtain ⟨r', hinner', hendResult⟩ :=
        ih hendChild hinner
      exact ⟨r', Read.cons_iff.mpr
        ⟨child', hchild', hinner'⟩, hendResult⟩

private theorem List.Forall₂.of_get
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), R xs[i] ys[i]) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons head tail => simp at hlen
  | cons head tail ih =>
      cases ys with
      | nil => simp at hlen
      | cons head' tail' =>
          apply List.Forall₂.cons
          · have hzero := h 0 (by simp)
            rw [List.getElem_cons_zero,
              List.getElem_cons_zero] at hzero
            exact hzero
          · apply ih (by simpa using hlen)
            intro i hi
            have hcomponent := h (i + 1) (by simpa using hi)
            rw [List.getElem_cons_succ,
              List.getElem_cons_succ] at hcomponent
            exact hcomponent

private theorem Env.EndLifetimes.read
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω')
    {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ v', EnvRead Ω' π v' ∧
      Value.EndLifetimes D (Env.hctx Ξ Ω) v v' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      cases hread with
      | base hlook hvalue =>
          obtain ⟨p, hp, hroot⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hroot
          obtain ⟨p', hp', hrel⟩ :=
            List.Forall₂.exists_of_getElem?_left (Env.EndLifetimes.iff_hctx.mp hend).2 hp
          obtain ⟨root', hread', hv⟩ :=
            hrel.2.read hvalue
          refine ⟨root', .base ?_ hread', hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p', hp', rfl⟩

theorem Value.EndLifetimes.childAt_right
    {Ξ : BC.LftCtx} {v v' child' : Value}
    {e : PathElem}
    (hend : v.EndLifetimes D Ξ v')
    (hchild : v'.childAt e = some child') :
    ∃ child, v.childAt e = some child ∧
      child.EndLifetimes D Ξ child' := by
  cases hend with
  | ifThenElse hs ht hi ho =>
      subst_vars
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hi⟩
      | var | deref | loan | cycle | bot | field => cases hchild
  | resLoan hs ht hp hc hf hn hseq | cyclicResLoan hs ht hf hn hseq hc
  | activatedResLoan hs ht hp hct hf hc | activatedResBorrow hs ht hp hf hc =>
      subst_vars
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hc⟩
      | var | deref | cycle | bot | field | ifThenElse => cases hchild
  | resBorrow hs ht hp hn hseq hf₀ hf | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => cases hchild
  | var hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | lit hsource htarget =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | fnPtr hsource htarget _ hτ =>
      subst_vars
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hchild
  | tuple hsource htarget hlen hcomponents =>
      rename_i vs vs'
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field i =>
          obtain ⟨hiTarget, hget⟩ :=
            List.getElem?_eq_some_iff.mp hchild
          subst child'
          have hiSource : i < vs.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hiSource,
            hcomponents i hiSource⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | mutLoan hsource htarget hfuture hlen hcomponents =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | mutBorrow hsource htarget hpin hpromise hcurrent =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hcurrent⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | cyclicMutLoan hsource htarget hfuture hlen hcomponents =>
      subst_vars
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner =>
      subst_vars
      cases e with
      | ifThenElse => cases hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | field i => simp [Value.childAt] at hchild
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner =>
      subst_vars
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hchild
  | virtualMutLoan hsource htarget hinner hfuture hlen hcomponents =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | fakeMutLoan hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | shrLoan hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | shrBorrow hsource htarget hpromise hcurrent =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadShrBorrowNone hsource htarget htype₀ htype =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | deadShrBorrowSome hsource htarget htype₀ htype hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | box hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | botNone hsource htarget =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | botSome hsource htarget hinner =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child'
          exact ⟨_, rfl, hinner⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
  | @adt _ _ _ _ _ _ _ _ _ _ υs υs' _ _ _ _ hsource htarget hlenα hαs hlenτ' hτ' _ hlenυ hυ =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child'
          have hfSource : f < υs.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfSource, hυ f hfSource⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | @cons _ _ _ _ _ _ υs υs' hsource htarget hlenτ' hτ' hlenυ hυ =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child'
          have hfSource : f < υs.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfSource, hυ f hfSource⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | @variants _ _ _ _ _ _ υs υs' _ _ hsource htarget hlenυ hυ hbc =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child'
          have hfSource : f < υs.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfSource, hυ f hfSource⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild

theorem Value.EndLifetimes.read_right
    {Ξ : BC.LftCtx} {v v' r' : Value}
    {P : PathElems}
    (hend : v.EndLifetimes D Ξ v')
    (hread : Read v' P r') :
    ∃ r, Read v P r ∧ r.EndLifetimes D Ξ r' := by
  induction P generalizing v v' r' with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      subst r'
      exact ⟨v, .base rfl rfl, hend⟩
  | cons e P ih =>
      rw [Read.cons_iff] at hread
      obtain ⟨child', hchild', hread'⟩ := hread
      obtain ⟨child, hchild, hendChild⟩ :=
        hend.childAt_right hchild'
      obtain ⟨r, hr, hendr⟩ :=
        ih hendChild hread'
      exact ⟨r, Read.cons_iff.mpr
        ⟨child, hchild, hr⟩, hendr⟩

theorem Env.EndLifetimes.read_right
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω')
    {π : Path} {v' : Value}
    (hread : EnvRead Ω' π v') :
    ∃ v, EnvRead Ω π v ∧
      Value.EndLifetimes D (Env.hctx Ξ Ω) v v' := by
  cases Ω with
  | mk bindings =>
    cases Ω' with
    | mk bindings' =>
      cases hread with
      | base hlook hvalue =>
          obtain ⟨p', hp', hroot⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hroot
          obtain ⟨p, hp, hrel⟩ :=
            List.Forall₂.exists_of_getElem?_right (Env.EndLifetimes.iff_hctx.mp hend).2 hp'
          obtain ⟨root, hread, hv⟩ :=
            hrel.2.read_right hvalue
          refine ⟨root, .base ?_ hread, hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p, hp, rfl⟩




private theorem BC.LftValid.endLft_of_map {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {α : Option Lifetime} (h : BC.LftValid Γ α) :
    BC.LftValid Γ' (Ξ.endLft α) := by
  unfold BorrowCheck.BC.LftCtx.endLft
  split
  · exact Or.inl rfl
  · rename_i hnd
    rcases α with _ | a
    · trivial
    · exact BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp h) (by
        by_contra hl
        exact hnd (.dead rfl hl)))

private theorem BC.LftValid.of_map_nonempty {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {α : Option Lifetime} (h : BC.LftValid Γ α) (hn : BC.LftLiveOpt Ξ α) :
    BC.LftValid Γ' α := by
  rcases α with _ | a
  · trivial
  · exact (BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp h) hn))

private theorem lvOfLift {Γ : BC.LftCtx} {α : Option Lifetime} (h : BC.LftValidV Γ ↑α) :
    BC.LftValid Γ α := by
  simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] using h

private theorem lvToLift {Γ : BC.LftCtx} {α : Option Lifetime} (h : BC.LftValid Γ α) :
    BC.LftValidV Γ ↑α := by
  simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] using h

private theorem bcValues_allValid_of_get {Γ : BC.LftCtx} {τs : List BC.Ty}
    (h : ∀ i (hi : i < τs.length), τs[i].ValidLifetimes Γ) :
    BC.Tys.ValidLifetimes Γ τs := by
  refine BC.Tys.allValid_iff.mpr fun τ hτ => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h i hi

private theorem BC.Ty.ValidLifetimes.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α) :
    ∀ {τ τ' : BC.Ty},
      τ.ValidLifetimes Γ →
      τ.EndLifetimes D Ξ τ' →
      τ'.ValidLifetimes Γ' := by
  intro τ τ' hall hend
  induction hend generalizing Γ Γ' with
  | symbolic hs ht =>
      subst_vars
      simp
  | ifThenElse hs ht hleft hright ihl ihr =>
      subst_vars
      rw [BC.Ty.ValidLifetimes_ifThenElse] at hall ⊢
      exact ⟨ihl hmap hall.1, ihr hmap hall.2⟩
  | resLoan hs ht ha hb hp hc hf ihp ihc ihf =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_resLoan.mp hall
      exact BC.Ty.ValidLifetimes_resLoan.mpr
        ⟨lvToLift (BC.LftValid.endLft_of_map hmap (lvOfLift hall.1)),
          lvToLift (BC.LftValid.endLft_of_map hmap (lvOfLift hall.2.1)),
          ihp hmap hall.2.2.1, ihc hmap hall.2.2.2.1, ihf hmap hall.2.2.2.2⟩
  | resBorrow hs ht ha hb hp hf ihp ihf =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_resBorrow.mp hall
      exact BC.Ty.ValidLifetimes_resBorrow.mpr
        ⟨lvToLift (BC.LftValid.endLft_of_map hmap (lvOfLift hall.1)),
          lvToLift (BC.LftValid.endLft_of_map hmap (lvOfLift hall.2.1)),
          ihp hmap hall.2.2.1, ihf hmap hall.2.2.2⟩
  | lit hsource htarget =>
      subst_vars
      simp
  | @fnPtr Ξ₀ Ξ' _ _ τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΞ' hlen hlen' _ hτs' _
      hτ'₀ hCl hC ihτs ihτ₀ =>
      subst hτ hτ' hΞ' hτ'₀ hC
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := BC.Ty.ValidLifetimes.fnPtr_at hall hCl
      have hmapβ : ∀ α, BC.LftLive (Γ.addLives βs) α → BC.LftLive (Ξ₀.addLives βs) α →
          BC.LftLive (Γ'.addLives βs) α := by
        intro α ha hb
        rcases BC.LftLive.addLives_iff.mp ha with ha | ha
        · rcases BC.LftLive.addLives_iff.mp hb with hb | hb
          · exact BC.LftLive.addLives_iff.mpr (Or.inl (hmap α ha hb))
          · exact BC.LftLive.addLives_iff.mpr (Or.inr hb)
        · exact BC.LftLive.addLives_iff.mpr (Or.inr ha)
      set X := BC.Ty.fnPtr n (BC.LftOptConstraint.close βs
          (BC.endConstraints (Ξ₀.addLives βs) (BC.LftVarConstraint.openFree (βs.map some) C)))
          τs' (τ''₀.close βs) with hX
      obtain ⟨δs, hδlen, hδnd, hδout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (Γ'.lifetimes ∪ X.lifetimes) n
      have hδ : BC.Fresh n δs (Γ'.lifetimes ∪ X.lifetimes) :=
        ⟨hδlen, hδnd, Finset.eq_empty_of_forall_notMem fun x hx => by
          obtain ⟨hxδ, hxX⟩ := Finset.mem_inter.mp hx
          exact hδout x (List.mem_toFinset.mp hxδ) hxX⟩
      have hβδ : βs.length = δs.length := by rw [hfr.1, hδlen]
      have hmapc : ∀ α, BC.LftLive (Γ'.addLives βs) α →
          BC.LftLive (Γ'.addLives δs) (BC.Lifetime.listMap βs δs α) := by
        intro α ha
        rcases hidx : βs.idxOf? α with _ | i
        · have hα : α ∉ βs := List.idxOf?_eq_none_iff.mp hidx
          rw [BC.Lifetime.listMap_of_not_mem hα]
          rcases BC.LftLive.addLives_iff.mp ha with ha | ha
          · exact BC.LftLive.addLives_iff.mpr (Or.inl ha)
          · exact absurd ha hα
        · have hi : i < δs.length := by
            rw [← hβδ]; exact (List.idxOf?_eq_some_iff.mp hidx).1
          have hl : BC.Lifetime.listMap βs δs α = δs[i] := by
            simp [BC.Lifetime.listMap, hidx, List.getElem?_eq_getElem hi]
          rw [hl]
          exact BC.LftLive.addLives_iff.mpr (Or.inr (List.getElem_mem hi))
      have hδlive : ∀ δ ∈ δs, BC.LftLive (Γ'.addLives δs) δ :=
        fun δ hδ => BC.LftLive.addLives_iff.mpr (Or.inr hδ)
      refine BC.Ty.ValidLifetimes.fnPtr_intro hδ ⟨?_, ?_, ?_⟩
      · refine BC.LftVarConstraint.AllValid.closeOpen hβδ hmapc 0 ?_
        refine BC.LftVarConstraint.allValid_map_toVar fun e he => ?_
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp he
        have hv := BC.LftVarConstraint.AllValid.openFree hC₁ c₀ hc₀
        exact ⟨BC.LftValid.endLft_of_map hmapβ hv.1, BC.LftValid.endLft_of_map hmapβ hv.2⟩
      · refine bcValues_allValid_of_get fun i hi => ?_
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        have hiS : i < τs.length := by omega
        rw [hτs' i hiS]
        have hget := BC.Tys.ValidLifetimes.get hτs₁ i (by simpa using hiS)
        simp only [List.getElem_map] at hget
        have hv := ihτs i hiS hmapβ hget
        exact BC.Ty.ValidLifetimes.closeOpen _ 0 hmapc hδlive hv
      · exact BC.Ty.ValidLifetimes.closeOpen _ 0 hmapc hδlive (ihτ₀ hmapβ hτ₁)
  | var hsource htarget =>
      subst_vars
      simp
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i τs τs'
      subst_vars
      rw [BC.Ty.ValidLifetimes_tuple] at hall ⊢
      exact bcValues_allValid_of_get (fun i hiTarget => by
        have hiSource : i < τs.length := by omega
        exact ih i hiSource hmap
          (BC.Tys.ValidLifetimes.get hall i hiSource))
  | mutBorrowDead hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_mutBorrow.mp hall
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr
        ⟨BC.LftValidV_none, ihp hmap hall.2.1, ihc hmap hall.2.2⟩
  | mutBorrowLive hsource htarget hnot hp hc ihp ihc =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_mutBorrow.mp hall
      exact BC.Ty.ValidLifetimes_mutBorrow.mpr
        ⟨lvToLift (BC.LftValid.of_map_nonempty hmap (lvOfLift hall.1) hnot),
          ihp hmap hall.2.1, ihc hmap hall.2.2⟩
  | shrBorrowDead hsource htarget hmem hinner ih =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_shrBorrow.mp hall
      exact BC.Ty.ValidLifetimes_shrBorrow.mpr ⟨BC.LftValidV_none, ih hmap hall.2⟩
  | shrBorrowLive hsource htarget hnot hinner ih =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_shrBorrow.mp hall
      exact BC.Ty.ValidLifetimes_shrBorrow.mpr
        ⟨lvToLift (BC.LftValid.of_map_nonempty hmap (lvOfLift hall.1) hnot), ih hmap hall.2⟩
  | mutLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_mutLoan.mp hall
      exact BC.Ty.ValidLifetimes_mutLoan.mpr ⟨BC.LftValidV_none, ih hmap hall.2⟩
  | mutLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_mutLoan.mp hall
      exact BC.Ty.ValidLifetimes_mutLoan.mpr
        ⟨lvToLift (BC.LftValid.of_map_nonempty hmap (lvOfLift hall.1) hnot), ih hmap hall.2⟩
  | shrLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_shrLoan.mp hall
      exact BC.Ty.ValidLifetimes_shrLoan.mpr ⟨BC.LftValidV_none, ih hmap hall.2⟩
  | shrLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      have hall := BC.Ty.ValidLifetimes_shrLoan.mp hall
      exact BC.Ty.ValidLifetimes_shrLoan.mpr
        ⟨lvToLift (BC.LftValid.of_map_nonempty hmap (lvOfLift hall.1) hnot), ih hmap hall.2⟩
  | box hsource htarget hinner ih =>
      subst_vars
      rw [BC.Ty.ValidLifetimes_box] at hall ⊢
      exact ih hmap hall
  | bot hsource htarget =>
      subst_vars
      simp
  | cons hsource htarget hlenτ hτ hlenυ hυ ihυ =>
      rename_i υs υs'
      subst_vars
      rw [BC.Ty.ValidLifetimes_cons] at hall ⊢
      refine bcValues_allValid_of_get (fun k hkTarget => ?_)
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource hmap (BC.Tys.ValidLifetimes.get hall k hkSource)
  | adt hsource htarget hlenα hαs hlen hargs ih =>
      rename_i T αs αs' τs τs'
      subst_vars
      rw [BC.Ty.ValidLifetimes_adt] at hall ⊢
      refine ⟨fun α hα => ?_, bcValues_allValid_of_get (fun j hjTarget => ?_)⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        rw [hαs i (by omega)]
        exact BC.LftValidV_ofOpt.mpr (BC.LftValid.endLft_of_map hmap
          (BC.LftValidV_ofOpt.mp (hall.1 _ (List.mem_map_of_mem (List.getElem_mem _)))))
      · have hjSource : j < τs.length := by omega
        exact ih j hjSource hmap (BC.Tys.ValidLifetimes.get hall.2 j hjSource)
  | variants hsource htarget hlenτ hτ hV hnone hlenυ hends ih =>
      rename_i T τs τs' V V'
      subst_vars
      rw [BC.Ty.ValidLifetimes_variants] at hall ⊢
      intro υs' hυs' υ' hυ'
      obtain ⟨m, hm'⟩ := BC.Variants.exists_lookup_of_mem hυs'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ'
      obtain ⟨υs, hm⟩ := Option.ne_none_iff_exists'.mp
        (fun h => by rw [(hnone m).mp h] at hm'; cases hm')
      have hl := hlenυ m υs υs' ⟨hm, hm'⟩
      exact ih m υs υs' ⟨hm, hm'⟩ k (by omega) hk hmap
        (hall υs (BC.Variants.lookup_mem hm) _ (List.getElem_mem _))

private theorem Values.AllValidLifetimes.of_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

private theorem Values.WellFormed.of_get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

private theorem Values.noLifetimeFor_get
    {Ξ : BC.LftCtx} {vs : List Value}
    (h : Values.noLifetimeFor Ξ vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].noLifetimeFor Ξ := by
  simp only [Values.noLifetimeFor] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem BC.Tys.ValidLifetimes.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {τs τs' : List BC.Ty}
    (hlen : τs.length = τs'.length)
    (hall : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (hend : ∀ i (hi : i < τs.length),
      BC.Ty.EndLifetimes D Ξ τs[i] τs'[i]) :
    ∀ τ' ∈ τs', τ'.ValidLifetimes Γ' := by
  induction τs generalizing τs' with
  | nil =>
      cases τs' with
      | nil =>
          intro τ' hτ'
          simp at hτ'
      | cons head tail =>
          simp at hlen
  | cons head tail ih =>
      cases τs' with
      | nil => simp at hlen
      | cons head' tail' =>
          intro τ' hτ'
          simp only [List.mem_cons] at hτ'
          rcases hτ' with rfl | htail
          · have hhead := hend 0 (by simp)
            simpa only [List.getElem_cons_zero] using
              BC.Ty.ValidLifetimes.endLifetimes hmap
                (hall head (by simp)) hhead
          · apply ih (by simpa using hlen)
              (fun τ hτ => hall τ (by simp [hτ]))
              (fun i hi => by
                have hcomponent :=
                  hend (i + 1) (by simpa using hi)
                rw [List.getElem_cons_succ,
                  List.getElem_cons_succ] at hcomponent
                exact hcomponent)
              τ' htail

private theorem BC.LftSet.validIn_allLive {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {Α : BC.LftSet} (h : ∀ γ ∈ Α, BC.LftValid Γ γ) :
    ∀ γ ∈ BC.LftSet.validIn Ξ Α, BC.LftValid Γ' γ := by
  intro γ hγ
  obtain ⟨hmem, hlive⟩ := BC.LftSet.mem_validIn.mp hγ
  cases γ with
  | none => exact Or.inl rfl
  | some a =>
      exact BC.LftValid_some.mpr
        (hmap a (BC.LftValid_some.mp (h _ hmem)) (BC.LftValid_some.mp hlive))

private theorem Value.AllValidLifetimes.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α) :
    ∀ {v v' : Value},
      v.AllValidLifetimes Γ →
      v.noLifetimeFor Ξ →
      v.EndLifetimes D Ξ v' →
      v'.AllValidLifetimes Γ' := by
  intro v v' hall hnone hend
  induction hend with
  | ifThenElse hs ht hi hi₀ ho ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ⟨ih hall.1 hnone, BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.1 hi₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2 ho⟩
  | resLoan hs ht hp hc hf hn hseq ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftValid Γ α → BC.LftValid Ξ α → BC.LftValid Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact (BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp ha) (BC.LftValid_some.mp hb)))
      exact ⟨hmap _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2.1,
        hmap _ hall.2.2.1 hnone.2.2.1, hopt _ hall.2.2.2.1 hnone.2.2.2.1,
        ih hall.2.2.2.2.1 hnone.2.2.2.2,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.2.1 hf,
        BC.Tys.ValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2.2.2 hseq⟩
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftValid Γ α → BC.LftValid Ξ α → BC.LftValid Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact (BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp ha) (BC.LftValid_some.mp hb)))
      exact ⟨hmap _ hall.1 hnone.1, hmap _ hall.2.1 hnone.2.1,
        hmap _ hall.2.2.1 hnone.2.2.1, hopt _ hall.2.2.2.1 hnone.2.2.2,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hf₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.2.1 hf,
        BC.Tys.ValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2.2.2 hseq⟩
  | cyclicResLoan hs ht hf hn hseq hc ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ⟨hmap _ hall.1 hnone.1, hmap _ hall.2.1 hnone.2.1,
        BC.LftSet.validIn_allLive hmap hall.2.2.1,
        ih hall.2.2.2.1 hnone.2.2,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hf,
        BC.Tys.ValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2 hseq⟩
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftValid Γ α → BC.LftValid Ξ α → BC.LftValid Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact (BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp ha) (BC.LftValid_some.mp hb)))
      exact ⟨hmap _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2,
        BC.LftSet.validIn_allLive hmap hall.2.2.1,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hf₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hf,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hp,
        BC.Tys.ValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2.2 hseq⟩
  | activatedResLoan hs ht hp hc hf hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftValid Γ α → BC.LftValid Ξ α → BC.LftValid Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact (BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp ha) (BC.LftValid_some.mp hb)))
      exact ⟨hopt _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2.1,
        ih hall.2.2.1 hnone.2.2,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hc,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.2 hf⟩
  | activatedResBorrow hs ht hp hf hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftValid Γ α → BC.LftValid Ξ α → BC.LftValid Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact (BC.LftValid_some.mpr (hmap a (BC.LftValid_some.mp ha) (BC.LftValid_some.mp hb)))
      exact ⟨hopt _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2.1,
        ih hall.2.2.1 hnone.2.2,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2 hf⟩
  | lit hsource htarget =>
      subst_vars
      trivial
  | fnPtr hsource htarget hlen hτs hτ hτ₀ =>
      rename_i τs τs' _ _ _ _
      subst_vars
      refine ⟨fun τ hτ' => ?_, BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.1 hτ,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2 hτ₀⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ'
      rw [hτs j (by omega)]
      exact BC.Ty.ValidLifetimes.endDead hmap (hall.1 _ (List.getElem_mem _))
  | var hsource htarget hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hall hnone
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i vs vs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact Values.AllValidLifetimes.of_get (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact ih i hiSource
          (Values.AllValidLifetimes.get hall i hiSource)
          (Values.noLifetimeFor_get hnone i hiSource))
  | mutLoan hsource htarget hf hlen hs =>
      rename_i ℓ α₀ α τ_f τ'_f τs τs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftLive Γ' α₀ := hmap _ hall.1 hnone.1
      have hα :
          BC.LftLive Γ' α := hmap _ hall.2.1 hnone.2
      exact ⟨hα₀, hα,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hf,
        BC.Tys.ValidLifetimes.endLifetimes hmap hlen hall.2.2.2 hs⟩
  | mutBorrow hsource htarget hpin hp hc ih =>
      rename_i current current' ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftLive Γ' α₀ := hmap _ hall.1 hnone.1
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => exact Or.inl rfl
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.2.1) (BC.LftValid_some.mp hnone.2.1)))
      exact ⟨hα₀, hα,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hpin,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        ih hall.2.2.2.2 hnone.2.2⟩
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone)))
      exact ⟨hα,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.1 hp₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hc₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2 hc⟩
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hcur ih =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => exact Or.inl rfl
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone.1)))
      exact ⟨hα,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.1 hp₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hc₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hc,
        ih hall.2.2.2.2.2 hnone.2⟩
  | cyclicMutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ Α_c α τ_f τ'_f τs τs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone)))
      exact ⟨hα, BC.LftSet.validIn_allLive hmap hall.2.1,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hf,
        BC.Tys.ValidLifetimes.endLifetimes hmap hlen hall.2.2.2 hs⟩
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent ih =>
      rename_i current current' ℓ Α_c β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hβ :
          BC.LftValid Γ' β := by
        cases β with
        | none => exact Or.inl rfl
        | some β =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone.1)))
      exact ⟨hβ, BC.LftSet.validIn_allLive hmap hall.2.1,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hp₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hc₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hc,
        ih hall.2.2.2.2.2.2 hnone.2⟩
  | pinnedMutBorrow hsource htarget hp₀ hp hc hcurrent ih =>
      rename_i current current' ℓ α₀ β τ_p_0 τ'_p_0 τ_p τ'_p τ_c τ'_c
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hβ :
          BC.LftValid Γ' β := by
        cases β with
        | none => exact Or.inl rfl
        | some β =>
            exact BC.LftValid_some.mpr
              (hmap _ (BC.LftValid_some.mp hall.2.1) (BC.LftValid_some.mp hnone.2.1))
      exact ⟨hmap _ hall.1 hnone.1, hβ,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hp₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hc,
        ih hall.2.2.2.2.2 hnone.2.2⟩
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      rename_i current current' α₀ α τ_f τ'_f τs τs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftValid Γ' α₀ := (BC.LftValid_some.mpr (hmap _ hall.1 hnone.1))
      have hα :
          BC.LftValid Γ' α := (BC.LftValid_some.mpr (hmap _ hall.2.1 hnone.2.1))
      exact ⟨(BC.LftValid_some.mp hα₀), (BC.LftValid_some.mp hα),
        ih hall.2.2.1 hnone.2.2,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2.1 hf,
        BC.Tys.ValidLifetimes.endLifetimes hmap hlen hall.2.2.2.2 hs⟩
  | fakeMutLoan hsource htarget hcurrent ih =>
      rename_i current current' α
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => exact Or.inl rfl
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone.1)))
      exact ⟨hα, ih hall.2 hnone.2⟩
  | shrLoan hsource htarget hcurrent ih =>
      rename_i current current' ℓ α
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => exact Or.inl rfl
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone.1)))
      exact ⟨hα, ih hall.2 hnone.2⟩
  | shrBorrow hsource htarget h₀ hτ =>
      rename_i ℓ α₀ α τ₀ τ'₀ τ τ'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftLive Γ' α₀ := hmap _ hall.1 hnone.1
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => exact Or.inl rfl
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.2.2.1) (BC.LftValid_some.mp hnone.2)))
      exact ⟨hα₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.1 h₀,
        hα, BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.2 hτ⟩
  | deadShrBorrowNone hsource htarget hτ₀ hτ =>
      rename_i α τ₀ τ'₀ τ τ'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone)))
      exact ⟨hα,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.1 hτ₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2 hτ⟩
  | deadShrBorrowSome hsource htarget hτ₀ hτ hcur ih =>
      rename_i α τ₀ τ'₀ τ τ'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftValid Γ' α := by
        cases α with
        | none => exact Or.inl rfl
        | some α =>
            exact (BC.LftValid_some.mpr (hmap _ (BC.LftValid_some.mp hall.1) (BC.LftValid_some.mp hnone.1)))
      exact ⟨hα,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.1 hτ₀,
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hτ,
        ih hall.2.2.2 hnone.2⟩
  | box hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hall hnone
  | botNone hsource htarget =>
      subst_vars
      trivial
  | botSome hsource htarget hcurrent hcompat ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hall hnone
  | adt hsource htarget hlenα hαs hlenτ' hτ' hθ hlenυ hυ hζ ihυ =>
      rename_i T n? βs βs' θ₀ θ'₀ τs' ρs' υs υs' ηs ζ ζ' φ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨fun α hα => ?_, ?_, BC.Ty.ValidLifetimes.endLifetimes hmap hall.2.2.1 hθ, ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
        rw [hαs i (by omega)]
        unfold BorrowCheck.BC.LftCtx.endLft
        split
        · exact Or.inl rfl
        · rename_i hd
          rcases hb : βs[i] with _ | b
          · exact Or.inl rfl
          · rw [hb] at hd
            have hβ := hall.1 _ (List.getElem_mem (l := βs) (n := i) (by omega))
            rw [hb] at hβ
            exact BC.LftValid_some.mpr (hmap b (BC.LftValid_some.mp hβ)
              (BC.LftLiveOpt.of_not_dead (α := some b) hd))
      · intro τ hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hjSource : j < τs'.length := by omega
        exact BC.Ty.ValidLifetimes.endLifetimes hmap
          (hall.2.1 _ (List.getElem_mem hjSource))
          (hτ' j hjSource)
      · unfold BorrowCheck.BC.LftCtx.endLft
        split
        · exact Or.inl rfl
        · rename_i hd
          rcases hb : ζ with _ | b
          · exact Or.inl rfl
          · rw [hb] at hd
            have hβ := hall.2.2.2.1
            rw [hb] at hβ
            exact BC.LftValid_some.mpr (hmap b (BC.LftValid_some.mp hβ)
              (BC.LftLiveOpt.of_not_dead (α := some b) hd))
      · refine Values.AllValidLifetimes.of_get (fun k hk => ?_)
        have hkSource : k < υs.length := by omega
        exact ihυ k hkSource
          (Values.AllValidLifetimes.get hall.2.2.2.2 k hkSource)
          (hnone _ (List.getElem_mem hkSource))
  | cons hsource htarget hlenτ hcompat hlenυ hυ ihυ =>
      rename_i υs υs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨Or.inl rfl, Values.AllValidLifetimes.of_get (fun k hk => ?_)⟩
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource (Values.AllValidLifetimes.get hall.2 k hkSource)
        (hnone _ (List.getElem_mem hkSource))
  | variants hsource htarget hlenυ hυ hbc ihυ =>
      rename_i υs υs' V V'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨Values.AllValidLifetimes.of_get (fun k hk => ?_),
        BC.Ty.ValidLifetimes.endLifetimes hmap hall.2 hbc⟩
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource (Values.AllValidLifetimes.get hall.1 k hkSource)
        (hnone _ (List.getElem_mem hkSource))

mutual
/-- Erasing hidden-loan lifetimes keeps every lifetime clear of the ending set. -/
private theorem Value.noLifetimeFor.eraseHidden {Ξ : BC.LftCtx} :
    ∀ {v : Value}, v.noLifetimeFor Ξ → v.eraseHiddenLoanLifetimes.noLifetimeFor Ξ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.noLifetimeFor.eraseHidden (v := c) h.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseHidden (v := c) h.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseHidden (v := c) h.2.2⟩
  | .var _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := w) h
  | .tuple vs, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseHidden (Ξ := Ξ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseHidden (v := c) h.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseHidden (v := w) h.2.2⟩
  | .virtualMutLoan _ _ w _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseHidden (v := w) h.2.2⟩
  | .fakeMutLoan _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .shrLoan false _ _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨Or.inl rfl, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some w), h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .box w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := w) h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseHidden (Ξ := Ξ) (vs := vs) h
  | .variants _ _ _ vs _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseHidden (Ξ := Ξ) (vs := vs) h
  | .bot none _, h => h
  | .bot (some w) _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := w) h
  | .ifThenElse _ _ w _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := w) h
private theorem Values.noLifetimeFor.eraseHidden {Ξ : BC.LftCtx} :
    ∀ {vs : List Value}, (∀ v ∈ vs, v.noLifetimeFor Ξ) →
      ∀ v ∈ Values.eraseHiddenLoanLifetimes vs, v.noLifetimeFor Ξ
  | [], _ => fun _ hv => absurd hv List.not_mem_nil
  | v :: vs, h => fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Value.noLifetimeFor.eraseHidden (v := v) (h v List.mem_cons_self)
      · exact Values.noLifetimeFor.eraseHidden (vs := vs)
          (fun u hu => h u (List.mem_cons_of_mem _ hu)) w hw
end

/-- Ending lifetimes commutes with erasing hidden-loan lifetimes: the
    shared-loan rule keeps the loan's lifetime unchanged. -/
private theorem Value.EndLifetimes.eraseHidden {Ξ : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') :
    v.eraseHiddenLoanLifetimes.EndLifetimes D Ξ v'.eraseHiddenLoanLifetimes := by
  induction hend with
  | lit hv hv' => subst hv hv'; exact .lit rfl rfl
  | fnPtr hv hv' hlen hτs hτ hτ₀ => subst hv hv'; exact .fnPtr rfl rfl hlen hτs hτ hτ₀
  | var hv hv' _ ih => subst hv hv'; exact .var rfl rfl ih
  | mutLoan hv hv' hf hlen hs => subst hv hv'; exact .mutLoan rfl rfl hf hlen hs
  | cyclicMutLoan hv hv' hf hlen hs => subst hv hv'; exact .cyclicMutLoan rfl rfl hf hlen hs
  | fakeMutLoan hv hv' _ ih => subst hv hv'; exact .fakeMutLoan rfl rfl ih
  | shrLoan hv hv' _ ih => subst hv hv'; exact .shrLoan rfl rfl ih
  | shrBorrow hv hv' h0 h1 => subst hv hv'; exact .shrBorrow rfl rfl h0 h1
  | deadShrBorrowNone hv hv' h₀ h => subst hv hv'; exact .deadShrBorrowNone rfl rfl h₀ h
  | deadShrBorrowSome hv hv' h₀ h _ ih => subst hv hv'; exact .deadShrBorrowSome rfl rfl h₀ h ih
  | resBorrow hv hv' hp hlen hs hf₀ hf => subst hv hv'; exact .resBorrow rfl rfl hp hlen hs hf₀ hf
  | activatedResBorrow hv hv' hp hf _ ih =>
      subst hv hv'; exact .activatedResBorrow rfl rfl hp hf ih
  | cyclicResBorrow hv hv' hp hlen hs hf₀ hf =>
      subst hv hv'; exact .cyclicResBorrow rfl rfl hp hlen hs hf₀ hf
  | resLoan hv hv' hp _ hf hlen hs ih =>
      subst hv hv'; exact .resLoan rfl rfl hp ih hf hlen hs
  | activatedResLoan hv hv' hp hc hf _ ih =>
      subst hv hv'; exact .activatedResLoan rfl rfl hp hc hf ih
  | cyclicResLoan hv hv' hf hlen hs _ ih =>
      subst hv hv'; exact .cyclicResLoan rfl rfl hf hlen hs ih
  | box hv hv' _ ih => subst hv hv'; exact .box rfl rfl ih
  | botNone hv hv' h => subst hv hv'; exact .botNone rfl rfl h
  | botSome hv hv' _ h ih => subst hv hv'; exact .botSome rfl rfl ih h
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      refine .tuple rfl rfl (by simp only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map, hlen]) (fun i hi => ?_)
      simp only [Values.eraseHiddenLoanLifetimes_eq_map, List.getElem_map]
      exact ih i (by simpa only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map] using hi)
  | mutBorrow hv hv' hpin hp _ ih => subst hv hv'; exact .mutBorrow rfl rfl hpin hp ih
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc =>
      subst hv hv'; exact .deadMutBorrowNone rfl rfl hp₀ hp hc₀ hc
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc _ ih =>
      subst hv hv'; exact .deadMutBorrowSome rfl rfl hp₀ hp hc₀ hc ih
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc _ ih =>
      subst hv hv'; exact .cyclicMutBorrow rfl rfl hp₀ hp hc₀ hc ih
  | pinnedMutBorrow hv hv' hp₀ hp hc _ ih =>
      subst hv hv'; exact .pinnedMutBorrow rfl rfl hp₀ hp hc ih
  | virtualMutLoan hv hv' _ hf hlen hs ih =>
      subst hv hv'; exact .virtualMutLoan rfl rfl ih hf hlen hs
  | adt hv hv' hlenα hα hlenτ hτ hθ hlenυ _ hζ ih =>
      subst hv hv'
      refine .adt rfl rfl hlenα hα hlenτ hτ hθ (by simp only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_) hζ
      simp only [Values.eraseHiddenLoanLifetimes_eq_map, List.getElem_map]
      exact ih k (by simpa only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map] using hk)
  | cons hv hv' hlenτ hτ hlenυ _ ih =>
      subst hv hv'
      refine .cons rfl rfl hlenτ hτ (by simp only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_)
      simp only [Values.eraseHiddenLoanLifetimes_eq_map, List.getElem_map]
      exact ih k (by simpa only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map] using hk)
  | variants hv hv' hlenυ _ hbc ih =>
      subst hv hv'
      refine .variants rfl rfl (by simp only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_) hbc
      simp only [Values.eraseHiddenLoanLifetimes_eq_map, List.getElem_map]
      exact ih k (by simpa only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map] using hk)
  | ifThenElse hs ht _ hτ₀ hτ ih => subst hs ht; exact .ifThenElse rfl rfl ih hτ₀ hτ

mutual
/-- Erasing stored cyclic sets keeps every lifetime clear of the ending set. -/
private theorem Value.noLifetimeFor.eraseCyclicSets {Ξ : BC.LftCtx} :
    ∀ {v : Value}, v.noLifetimeFor Ξ → v.eraseCyclicSets.noLifetimeFor Ξ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.noLifetimeFor.eraseCyclicSets (v := c) h.2.2.2.2⟩
  | .resBorrow .., h => h
  | .cyclicResBorrow .., h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact h
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseCyclicSets (v := c) h.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseCyclicSets (v := c) h.2.2⟩
  | .var _ w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := w) h
  | .tuple vs, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseCyclicSets (Ξ := Ξ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseCyclicSets (v := c) h.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => h
  | .deadMutBorrow _ _ _ _ _ (some w), h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact h
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2.2⟩
  | .virtualMutLoan _ _ w _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2.2⟩
  | .fakeMutLoan _ w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2⟩
  | .shrLoan _ _ _ w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _ none, h => h
  | .deadShrBorrow _ _ _ (some w), h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2⟩
  | .box w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := w) h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseCyclicSets (Ξ := Ξ) (vs := vs) h
  | .variants _ _ _ vs _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseCyclicSets (Ξ := Ξ) (vs := vs) h
  | .bot none _, h => h
  | .bot (some w) _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := w) h
  | .ifThenElse _ _ w _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := w) h
private theorem Values.noLifetimeFor.eraseCyclicSets {Ξ : BC.LftCtx} :
    ∀ {vs : List Value}, (∀ v ∈ vs, v.noLifetimeFor Ξ) →
      ∀ v ∈ Values.eraseCyclicSets vs, v.noLifetimeFor Ξ
  | [], _ => fun _ hv => absurd hv List.not_mem_nil
  | v :: vs, h => fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Value.noLifetimeFor.eraseCyclicSets (v := v) (h v List.mem_cons_self)
      · exact Values.noLifetimeFor.eraseCyclicSets (vs := vs)
          (fun u hu => h u (List.mem_cons_of_mem _ hu)) w hw
end

/-- Ending lifetimes commutes with erasing stored cyclic sets: the cyclic
    rules keep the stored set unchanged. -/
private theorem Value.EndLifetimes.eraseCyclicSets {Ξ : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') :
    v.eraseCyclicSets.EndLifetimes D Ξ v'.eraseCyclicSets := by
  induction hend with
  | lit hv hv' => subst hv hv'; exact .lit rfl rfl
  | fnPtr hv hv' hlen hτs hτ hτ₀ => subst hv hv'; exact .fnPtr rfl rfl hlen hτs hτ hτ₀
  | var hv hv' _ ih => subst hv hv'; exact .var rfl rfl ih
  | mutLoan hv hv' hf hlen hs => subst hv hv'; exact .mutLoan rfl rfl hf hlen hs
  | cyclicMutLoan hv hv' hf hlen hs => subst hv hv'; exact .cyclicMutLoan rfl rfl hf hlen hs
  | fakeMutLoan hv hv' _ ih => subst hv hv'; exact .fakeMutLoan rfl rfl ih
  | shrLoan hv hv' _ ih => subst hv hv'; exact .shrLoan rfl rfl ih
  | shrBorrow hv hv' h0 h1 => subst hv hv'; exact .shrBorrow rfl rfl h0 h1
  | deadShrBorrowNone hv hv' h₀ h => subst hv hv'; exact .deadShrBorrowNone rfl rfl h₀ h
  | deadShrBorrowSome hv hv' h₀ h _ ih => subst hv hv'; exact .deadShrBorrowSome rfl rfl h₀ h ih
  | resBorrow hv hv' hp hlen hs hf₀ hf => subst hv hv'; exact .resBorrow rfl rfl hp hlen hs hf₀ hf
  | activatedResBorrow hv hv' hp hf _ ih =>
      subst hv hv'; exact .activatedResBorrow rfl rfl hp hf ih
  | cyclicResBorrow hv hv' hp hlen hs hf₀ hf =>
      subst hv hv'; exact .cyclicResBorrow rfl rfl hp hlen hs hf₀ hf
  | resLoan hv hv' hp _ hf hlen hs ih =>
      subst hv hv'; exact .resLoan rfl rfl hp ih hf hlen hs
  | activatedResLoan hv hv' hp hc hf _ ih =>
      subst hv hv'; exact .activatedResLoan rfl rfl hp hc hf ih
  | cyclicResLoan hv hv' hf hlen hs _ ih =>
      subst hv hv'; exact .cyclicResLoan rfl rfl hf hlen hs ih
  | box hv hv' _ ih => subst hv hv'; exact .box rfl rfl ih
  | botNone hv hv' h => subst hv hv'; exact .botNone rfl rfl h
  | botSome hv hv' _ h ih => subst hv hv'; exact .botSome rfl rfl ih h
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      refine .tuple rfl rfl (by simp only [Values.eraseCyclicSets_eq_map,
        List.length_map, hlen]) (fun i hi => ?_)
      simp only [Values.eraseCyclicSets_eq_map, List.getElem_map]
      exact ih i (by simpa only [Values.eraseCyclicSets_eq_map,
        List.length_map] using hi)
  | mutBorrow hv hv' hpin hp _ ih => subst hv hv'; exact .mutBorrow rfl rfl hpin hp ih
  | deadMutBorrowNone hv hv' hp₀ hp hc₀ hc =>
      subst hv hv'; exact .deadMutBorrowNone rfl rfl hp₀ hp hc₀ hc
  | deadMutBorrowSome hv hv' hp₀ hp hc₀ hc _ ih =>
      subst hv hv'; exact .deadMutBorrowSome rfl rfl hp₀ hp hc₀ hc ih
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc _ ih =>
      subst hv hv'; exact .cyclicMutBorrow rfl rfl hp₀ hp hc₀ hc ih
  | pinnedMutBorrow hv hv' hp₀ hp hc _ ih =>
      subst hv hv'; exact .pinnedMutBorrow rfl rfl hp₀ hp hc ih
  | virtualMutLoan hv hv' _ hf hlen hs ih =>
      subst hv hv'; exact .virtualMutLoan rfl rfl ih hf hlen hs
  | adt hv hv' hlenα hα hlenτ hτ hθ hlenυ _ hζ ih =>
      subst hv hv'
      refine .adt rfl rfl hlenα hα hlenτ hτ hθ (by simp only [Values.eraseCyclicSets_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_) hζ
      simp only [Values.eraseCyclicSets_eq_map, List.getElem_map]
      exact ih k (by simpa only [Values.eraseCyclicSets_eq_map,
        List.length_map] using hk)
  | cons hv hv' hlenτ hτ hlenυ _ ih =>
      subst hv hv'
      refine .cons rfl rfl hlenτ hτ (by simp only [Values.eraseCyclicSets_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_)
      simp only [Values.eraseCyclicSets_eq_map, List.getElem_map]
      exact ih k (by simpa only [Values.eraseCyclicSets_eq_map,
        List.length_map] using hk)
  | variants hv hv' hlenυ _ hbc ih =>
      subst hv hv'
      refine .variants rfl rfl (by simp only [Values.eraseCyclicSets_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_) hbc
      simp only [Values.eraseCyclicSets_eq_map, List.getElem_map]
      exact ih k (by simpa only [Values.eraseCyclicSets_eq_map,
        List.length_map] using hk)
  | ifThenElse hs ht _ hτ₀ hτ ih => subst hs ht; exact .ifThenElse rfl rfl ih hτ₀ hτ

/-- Ending lifetimes transports the coverage conjunct of a cyclic clause: the
    stored set is cut down to its valid members, which are below a live member of
    the index; that member is fixed by the ending and stays live. -/
private theorem CyclicCover.endLifetimes {Ξ Γ' : BC.LftCtx}
    (hctx : BC.EndCtx Ξ Γ' Ξ)
    (hback : ∀ a : Option Lifetime, BC.LftDead Γ' a → BC.LftDead Ξ a)
    {Α Α' Α_c : BC.LftSet} {allowDead : Bool}
    (hfix : ∀ x ∈ Α, BC.LftCtx.endLft Ξ x = x)
    (hidx : ∀ x ∈ Α, ¬ BC.LftDead Ξ x → x ∈ Α')
    (hcov : CyclicCover Ξ Α Α_c allowDead) :
    CyclicCover Γ' Α' (BC.LftSet.validIn Ξ Α_c) allowDead := by
  intro γ hγ
  have hlive := BC.LftSet.liveOpt_of_mem_validIn hγ
  rcases hcov γ (BC.LftSet.validIn_subset hγ) with hdead | ⟨x, hx, hle, hnd⟩
  · exact absurd (BC.LftValid_some.mp hlive) hdead.2.not_live
  · have hl := hctx.lftLe hle
    rw [BC.LftCtx.endLft_eq_self hlive, hfix x hx] at hl
    exact Or.inr ⟨x, hidx x hx hnd, hl, fun hd => hnd (hback x hd)⟩

private theorem Value.EndLifetimes.toBC
    {Ξ : BC.LftCtx} :
    ∀ {v v' : Value}, v.EndLifetimes D Ξ v' →
      v.noLifetimeFor Ξ →
      BC.Ty.EndLifetimes D Ξ v.toBC v'.toBC := by
  intro v v' hend hnone
  exact hend.toBC_clean hnone

private theorem Env.AllValidLifetimes.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {Ω Ω' : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hnone : Ω.noLifetimeFor Ξ)
    (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Env.AllValidLifetimes Γ' Ω' := by
  have hh := hend.hidden_eq
  have hmap' : ∀ α, BC.LftLive (Γ.extend Ω.hidden []) α → BC.LftLive (Ξ.extend Ω.hidden []) α →
      BC.LftLive (Γ'.extend Ω.hidden []) α := by
    intro α h₁ h₂
    rcases (BC.LftCtx.extend_nil_live Γ _ α).1 h₁ with h₁ | h₁
    · rcases (BC.LftCtx.extend_nil_live Ξ _ α).1 h₂ with h₂ | h₂
      · exact (BC.LftCtx.extend_nil_live Γ' _ α).2 (Or.inl (hmap α h₁ h₂))
      · exact (BC.LftCtx.extend_nil_live Γ' _ α).2 (Or.inr h₂)
    · exact (BC.LftCtx.extend_nil_live Γ' _ α).2 (Or.inr h₁)
  unfold Env.AllValidLifetimes at hall ⊢
  simp only [Value.AllValidLifetimes.hctx_iff] at hall ⊢
  unfold Env.noLifetimeFor at hnone
  simp only [Value.noLifetimeFor.hctx_iff] at hnone
  replace hend := Env.EndLifetimes.iff_extend.mp hend
  rw [hh]
  obtain ⟨-, hend⟩ := hend
  generalize Ω.bindings = bindings at hall hnone hend
  generalize Ω'.bindings = bindings' at hend ⊢
  intro p' hp'
  induction hend with
  | nil =>
      simp at hp'
  | @cons p p' ps ps' hhead htail ih =>
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact Value.AllValidLifetimes.endLifetimes hmap'
          (hall p (by simp))
          (hnone p (by simp)) hhead.2
      · exact ih
          (fun q hq => hall q (by simp [hq]))
          (fun q hq => hnone q (by simp [hq]))
          hp'

/-- `BC.Subtype.endLifetimesCtx_alpha` from a well-formed layout source. -/
private theorem Subtype.endLifetimesCtx_alphaRecL {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty} (h : BC.Subtype D Δ Γ Α τ₀ τ₁)
    (hw : τ₀.WellFormedLayout D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.Subtype D Δ Γ' Α τ'₀ τ'₁ := by
  have hc₀ : τ₀.Closed := hw.closed _
  have h' := BC.Subtype.endLifetimesCtx_imageRec hD hctx h hw.toL h₀ h₁ (hw.closed _)
    (((h.toCompatRec hD hw.toL).closed_iff hD).mp (hw.closed _))
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

/-- `BC.Forgettable.endLifetimesCtx_alpha` from a well-formed layout source. -/
private theorem Forgettable.endLifetimesCtx_alphaRecL {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : BC.Ty}
    (h : BC.Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedLayout D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    BC.Forgettable D Δ Γ' Α inside τ' := by
  have hc₀ : τ.Closed := hw.closed _
  have h' := BC.Forgettable.endLifetimesCtx_imageRec hD hctx h hw.toL hend (hw.closed _)
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

/-- `Subtype.endLifetimesCtx_alphaRecL` from a well-formed source. -/
private theorem Subtype.endLifetimesCtx_alphaRec {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty} (h : BC.Subtype D Δ Γ Α τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.Subtype D Δ Γ' Α τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alphaRecL hD hctx hΑ h hw.toLayout h₀ h₁

/-- `Forgettable.endLifetimesCtx_alphaRecL` from a well-formed source. -/
private theorem Forgettable.endLifetimesCtx_alphaRec {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : BC.Ty}
    (h : BC.Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    BC.Forgettable D Δ Γ' Α inside τ' :=
  Forgettable.endLifetimesCtx_alphaRecL hD hctx hΑ h hw.toLayout hend

/-- `Forgettable.endLifetimesCtx_alphaRec` for the other variants of a set-of-variants value
    whose full set (the other variants plus the actual constructor `n`) is well formed. -/
private theorem Forgettable.endLifetimesCtx_alphaRec_phantom {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {inside : Bool} {T : String} {τs τs' : List BC.Ty} {V V' : List (Option (List BC.Ty))}
    {n : Nat} {x : Option (List BC.Ty)}
    (h : BC.Forgettable D Δ Γ Α inside (.variants T τs V))
    (hw : (BC.Ty.variants T τs (V.set n x)).WellFormed D Δ)
    (hnone : BC.Variants.lookup V n = none)
    (hend : (BC.Ty.variants T τs V).EndLifetimes D Ξ (.variants T τs' V')) :
    BC.Forgettable D Δ Γ' Α inside (.variants T τs' V') := by
  exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ h (hw.variants_phantom hnone) hend

/-- The BC view of a value with well-formed embedded BC types is a well-formed layout. -/
private theorem bcwf {Δ : TyVarCtx} {v : Value} (h : v.BCWellFormed D Δ) :
    v.toBC.WellFormedLayout D Δ.toBC :=
  BC.Ty.WellFormedL.toLayout h.toBC h.toBC_closed

private theorem wfLatest {Δ : BC.TyVarCtx} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture τ_f τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
  · rw [heq]; exact hf
  · exact hs _ hmem

/-- `BC.SharedSubtype.endLifetimesRec` from a well-formed source, whose
    closedness carries over to the target. -/
private theorem sharedEndWF {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty} (h : BC.SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  BC.SharedSubtype.endLifetimesRec hD hctx h hw.toL h₀ h₁ hw.closed
    ((h.closed_iff hD).mp hw.closed)

/-- `BC.Subtype.endLifetimesCtxRec` from a well-formed source. -/
private theorem subtypeEndWF {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty} (h : BC.Subtype D Δ Γ ∅ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  BC.Subtype.endLifetimesCtxRec hD hctx h hw.toL h₀ h₁ hw.closed
    (((h.toCompatRec hD hw.toL).closed_iff hD).mp hw.closed)

private theorem HasType.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {v v' : Value} {τ τ' : BC.Ty}
    (hty : HasType D Δ Γ Α v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hnone : v.noLifetimeFor Ξ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') :
    HasType D Δ Γ' Α v' τ' := by
  /- `End-Bottom` is not deterministic, so use the ending of v.toBC already
     produced by the LLBCα derivation, namely v'.toBC. -/
  exact Subtype.endLifetimesCtx_alphaRecL hD hctx hΑ hty
    (bcwf hwfv) (hendv.toBC hnone) hend


private theorem Values.Frozen.of_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].Frozen Γ) :
    Values.Frozen Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp),
        ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- A frozen-preserving lifetime map keeps the free view of a lifetime frozen. -/
private theorem frozenOpt_mapFree {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α))
    {x : Option BC.LftVar} (hx : BC.LftFrozenOpt Γ (BC.LftVar.toFree? x)) :
    BC.LftFrozenOpt Γ (BC.LftVar.toFree? (BC.LftVar.mapFree g x)) := by
  rcases x with _ | (a | b)
  · exact hx.elim
  · simp only [BC.LftVar.mapFree, BC.LftVar.toFree?_ofOpt]
    exact hg (some a) hx
  · exact hx.elim

private theorem BCValueAllFrozenDeep.mapOptNoLayout {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime} (hg0 : g none = none)
    (hg : ∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α)) :
    ∀ (τ : BC.Ty), BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.mapOptLifetimesNoLayout g) := by
  suffices H : ∀ (τ : BC.Ty) (Γ : BC.LftCtx) (g : Option Lifetime → Option Lifetime),
      g none = none → (∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α)) →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ (τ.mapOptLifetimesNoLayout g) from
    fun τ => H τ Γ g hg0 hg
  refine BC.Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout_variants, BCValueAllFrozenDeep] at h ⊢
    rw [BC.Variants.forall_mem_map_optMap]
    exact fun υs hυs υ hυ => ihV υs hυs υ hυ Γ g hg0 hg (h υs hυs υ hυ)
  case lit => intros; simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case var => intros; simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case bot => intros; simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
    exact ih σ hσ Γ g hg0 hg (h σ hσ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ihp Γ g hg0 hg h.2.1, ihc Γ g hg0 hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, frozenOpt_mapFree hg h.2.1, ihp Γ g hg0 hg h.2.2.1,
      ihc Γ g hg0 hg h.2.2.2.1, ihf Γ g hg0 hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, frozenOpt_mapFree hg h.2.1, ihp Γ g hg0 hg h.2.2.1,
      ihf Γ g hg0 hg h.2.2.2⟩
  case box =>
    intro τ ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ih Γ g hg0 hg h
  case adt =>
    intro T αs τs ih Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact frozenOpt_mapFree hg (h.1 β hβ)
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ Γ g hg0 hg (h.2 σ hσ)
  case cons =>
    intro T n τs υs _ ihυ Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    intro υ hυ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
    exact ihυ σ hσ Γ g hg0 hg (h σ hσ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ g hg0 hg h
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ Γ g hg0 hg h.1, ih₁ Γ g hg0 hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ g hg0 hg h
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Ty.fnPtr n C τs τ).lifetimes ∪
      ((BC.Ty.fnPtr n C τs τ).mapOptLifetimesNoLayout g).lifetimes) n
    obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono fun x hx => Finset.mem_union_left _ hx)
    have hfr' : BC.Fresh n βs (Γ.lifetimes ∪
        ((BC.Ty.fnPtr n C τs τ).mapOptLifetimesNoLayout g).lifetimes) :=
      hfr.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx
    obtain ⟨hlC, hlτs, hlτ⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (BC.Ty.fnPtr n C τs τ).lifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' : ∀ α : Option Lifetime, BC.LftFrozenOpt (Γ.addFrozen βs) α →
        BC.LftFrozenOpt (Γ.addFrozen βs) (BC.Lifetime.fixOn βs g α) := by
      intro α hα
      rcases α with _ | b
      · exact hα.elim
      · by_cases hb : b ∈ βs
        · simp only [BC.Lifetime.fixOn, hb, if_true]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr hb)
        · rw [BC.Lifetime.fixOn_of_not_mem g hb]
          have hbΓ : b ∈ Γ.frozen := by
            rcases Finset.mem_union.mp hα with h' | h'
            · exact h'
            · exact absurd (List.mem_toFinset.mp h') hb
          have := hg (some b) hbΓ
          rcases hgb : g (some b) with _ | c
          · rw [hgb] at this; exact this.elim
          · rw [hgb] at this; exact Finset.mem_union_left _ this
    have hg0' : BC.Lifetime.fixOn βs g none = none := hg0
    have hcomp : ∀ v : BC.Ty,
        (∀ x ∈ v.lifetimes, x ∈ (BC.Ty.fnPtr n C τs τ).lifetimes) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.open (βs.map some)).mapOptLifetimesNoLayout (BC.Lifetime.fixOn βs g)) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.mapOptLifetimesNoLayout g).open (βs.map some)) := by
      intro v hv hval
      have hfix := BC.Ty.mapOptLifetimesNoLayout_fixOn g (τ := v)
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix,
        ← BC.Ty.mapOptLifetimesNoLayout_openLft _ _ (BC.Lifetime.fixOn_map βs g)]
      exact hval
    have hCeq : BC.LftVarConstraint.open (βs.map some) 0 (BC.LftVarConstraint.mapFree g C) =
        BC.LftVarConstraint.mapFree (BC.Lifetime.fixOn βs g)
          (BC.LftVarConstraint.open (βs.map some) 0 C) := by
      rw [← BC.LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← BC.LftVarConstraint.mapFree_openBody _ (BC.Lifetime.fixOn_map βs g)]
    have hCl' : BC.LftVarConstraint.Closed
        (BC.LftVarConstraint.open (βs.map some) 0 (BC.LftVarConstraint.mapFree g C)) := by
      rw [hCeq]
      exact BC.LftVarConstraint.LC_mapFree hC
    simp only [BC.Ty.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
    refine ⟨βs, _, ?_, (BC.LftVarConstraint.map_toFree_toVar_of_closed hCl').symm, ?_, ?_, ?_⟩
    · simpa only [BC.Ty.mapOptLifetimesNoLayout] using hfr'
    · intro α hα
      rw [hCeq, BC.LftVarConstraint.mem_lifetimes_iff] at hα
      obtain ⟨c, hc, hα⟩ := hα
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hend : ∀ e : Option BC.LftVar,
          (∀ a ∈ BC.LftVar.freeLifetimes e, a ∈ BC.LftVarConstraint.lifetimes
            (BC.LftVarConstraint.open (βs.map some) 0 C)) →
          α ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree (BC.Lifetime.fixOn βs g) e) →
          α ∈ (Γ.addFrozen βs).frozen := by
        intro e he hαe
        rcases e with _ | (a | b)
        · exfalso
          simp only [BC.LftVar.mapFree] at hαe
          rw [hg0', BC.LftVar.ofOpt_none] at hαe
          simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hαe
        · have ha := hg' (some a) (hfz a (he a (by
            simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])))
          simp only [BC.LftVar.mapFree] at hαe
          rcases hfa : BC.Lifetime.fixOn βs g (some a) with _ | x
          · rw [hfa] at ha; exact ha.elim
          · rw [hfa] at ha hαe
            simp [BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?] at hαe
            exact hαe ▸ ha
        · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hαe
      rcases hα with hα | hα
      · exact hend _ (fun a ha => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl ha⟩) hα
      · exact hend _ (fun a ha => BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr ha⟩) hα
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact hcomp τ' (hlτs τ' hτ')
        ((ihop 0 (βs.map some)).1 τ' hτ' _ _ hg0' hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ hg0' hg' hτ)

private theorem LftFrozenOrBound.not_dead {Γ Ξ : BC.LftCtx}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α) {α : Option Lifetime}
    (hα : BC.LftFrozenOpt Γ α) : ¬ BC.LftDead Ξ α := by
  intro hmem
  rcases α with _ | a
  · exact hα
  · exact hmem.not_live (havoid a hα)

private theorem BCValueAllFrozenDeep.endLifetimes_core :
    ∀ {Ξ : BC.LftCtx} {τ τ' : BC.Ty}, BC.Ty.EndLifetimes D Ξ τ τ' →
      ∀ {Γ : BC.LftCtx}, (∀ α ∈ Γ.frozen, BC.LftLive Ξ α) →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ τ' := by
  intro Ξ τ τ' hend
  induction hend with
  | symbolic hs ht =>
      subst_vars
      intro Γ _ h
      exact h
  | ifThenElse hs ht hl hr ihl ihr =>
      subst_vars
      intro Γ havoid h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨ihl havoid h.1, ihr havoid h.2⟩
  | resLoan hs ht ha hb hp hc hf ihp ihc ihf =>
      subst_vars
      intro Γ havoid h
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at h ⊢
      rw [BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.1),
        BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.2.1)]
      exact ⟨h.1, h.2.1, ihp havoid h.2.2.1, ihc havoid h.2.2.2.1, ihf havoid h.2.2.2.2⟩
  | resBorrow hs ht ha hb hp hf ihp ihf =>
      subst_vars
      intro Γ havoid h
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at h ⊢
      rw [BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.1),
        BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.2.1)]
      exact ⟨h.1, h.2.1, ihp havoid h.2.2.1, ihf havoid h.2.2.2⟩
  | lit hsource htarget =>
      subst_vars
      intro _ _ _
      trivial
  | @fnPtr Ξ Ξ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΞ' hlen hlen' hends hcl hend₀
      hcl₀ hCcl hC' ihs ih₀ =>
      subst hτ hτ' hΞ' hcl₀ hC'
      intro Γ havoid h
      -- deep frozenness only depends on the frozen lifetimes: work in `Γ.frozenOnly`,
      -- whose lifetimes are frozen, hence live in `Ξ`
      have h₁ : BCValueAllFrozenDeep Γ.frozenOnly (.fnPtr n C τs τ₀) :=
        BCValueAllFrozenDeep.mono_core _ (Γ := Γ) (Γ' := Γ.frozenOnly) (fun x hx => hx) h
      refine BCValueAllFrozenDeep.mono_core _ (Γ := Γ.frozenOnly) (Γ' := Γ) (fun x hx => hx) ?_
      have hΓ₁ : ∀ x ∈ Γ.frozenOnly.lifetimes, x ∈ Ξ.lifetimes := by
        intro x hx
        have hxf : x ∈ Γ.frozen := (BC.LftCtx.mem_lifetimes_iff_live _).mp hx
        exact (BC.LftCtx.mem_lifetimes_iff_live _).mpr (havoid x hxf)
      have hfrβ : BC.Fresh n βs (Γ.frozenOnly.lifetimes ∪ (BC.Ty.fnPtr n C τs τ₀).lifetimes) :=
        hfr.mono fun x hx => by
          rcases Finset.mem_union.mp hx with hx | hx
          · exact Finset.mem_union_left _ (hΓ₁ x hx)
          · exact Finset.mem_union_right _ hx
      obtain ⟨-, hfz, hτsF, hτ₀F⟩ := h₁.fnPtr_forall hfrβ
      have havoid' : ∀ α ∈ (Γ.frozenOnly.addFrozen βs).frozen, BC.LftLive (Ξ.addLives βs) α := by
        intro α hα
        rcases Finset.mem_union.mp hα with hα | hα
        · exact BC.LftLive.addLives_iff.mpr (Or.inl (havoid α hα))
        · exact BC.LftLive.addLives_iff.mpr (Or.inr (List.mem_toFinset.mp hα))
      have hτs' : τs' = τs''.map (BC.Ty.close βs) := by
        apply List.ext_getElem (by simp; omega)
        intro k h₁ h₂
        simp only [List.getElem_map]
        exact hcl k (by omega)
      subst hτs'
      have hCl' : BC.LftVarConstraint.Closed (BC.LftVarConstraint.open (βs.map some) 0
          (BC.LftOptConstraint.close βs (BC.endConstraints (Ξ.addLives βs)
            (BC.LftVarConstraint.openFree (βs.map some) C)))) := by
        rw [BC.LftOptConstraint.openBody_closeBody]
        exact BC.LftVarConstraint.closed_map_toVar _
      simp only [BCValueAllFrozenDeep]
      refine ⟨βs, _, ?_, (BC.LftVarConstraint.map_toFree_toVar_of_closed hCl').symm, ?_, ?_, ?_⟩
      · refine BC.Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hx => ?_
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hfr.not_mem hβ (Finset.mem_union_left _ (hΓ₁ β hx))
        · exact BC.Ty.not_mem_lifetimes_fnPtr_closeBody hβ n _ τs'' τ''₀ hx
      · intro α hα
        rw [BC.LftOptConstraint.openBody_closeBody, BC.LftVarConstraint.mem_lifetimes_iff] at hα
        obtain ⟨c, hc, hα⟩ := hα
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        simp only [BC.endConstraints, List.mem_map] at he
        obtain ⟨c₀, hc₀, rfl⟩ := he
        simp only [BC.LftVarConstraint.openFree, List.mem_map] at hc₀
        obtain ⟨c₁, hc₁, rfl⟩ := hc₀
        have hend : ∀ o : Option BC.LftVar, o ∈ [c₁.shorter, c₁.longer] →
            α ∈ BC.LftVar.freeLifetimes
              (BC.LftVar.ofOpt ((Ξ.addLives βs).endLft (BC.LftVar.toFree? o))) →
            α ∈ (Γ.frozenOnly.addFrozen βs).frozen := by
          intro o ho hαo
          have heq : (Ξ.addLives βs).endLft (BC.LftVar.toFree? o) = some α := by
            rcases hx : (Ξ.addLives βs).endLft (BC.LftVar.toFree? o) with _ | y
            · rw [hx] at hαo; simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hαo
            · rw [hx] at hαo
              simp [BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?] at hαo
              rw [hαo]
          have ho' : BC.LftVar.toFree? o = some α := by
            unfold BC.LftCtx.endLft at heq
            split at heq
            · cases heq
            · exact heq
          refine hfz α (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₁, hc₁, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact Or.inl (by simp [BC.LftVar.freeLifetimes, ho'])
          · exact Or.inr (by simp [BC.LftVar.freeLifetimes, ho'])
        simp only [BC.LftOptConstraint.toVar, BC.LftVarConstraint.toFree] at hα
        rcases hα with hα | hα
        · exact hend _ (by simp) hα
        · exact hend _ (by simp) hα
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        simp only [List.getElem_map]
        exact BCValueAllFrozenDeep.openBody_closeBody βs
          (ihs k (by simp at hk; omega) havoid' (hτsF _ (List.getElem_mem (by simp at hk; omega))))
      · exact BCValueAllFrozenDeep.openBody_closeBody βs (ih₀ havoid' hτ₀F)
  | var hsource htarget =>
      subst_vars
      intro _ _ _
      trivial
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i τs τs'
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      intro σ hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact ih i (by omega) havoid (hfrozen _ (List.getElem_mem (by omega)))
  | adt hsource htarget hlenα hαs hlen hcomponents ih =>
      rename_i T αs αs' τs τs'
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      refine ⟨fun α hα => ?_, fun σ hσ => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        rw [BC.LftVar.toFree?_ofOpt, hαs i (by omega)]
        have hfz := hfrozen.1 _
          (List.mem_map_of_mem (List.getElem_mem (by omega : i < αs.length)))
        rw [BC.LftVar.toFree?_ofOpt] at hfz
        rw [BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid hfz)]
        exact hfz
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
        exact ih j (by omega) havoid (hfrozen.2 _ (List.getElem_mem (by omega)))
  | cons hsource htarget hlenτ hτ hlenυ hυ ihυ =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      intro σ hσ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hσ
      exact ihυ k (by omega) havoid (hfrozen _ (List.getElem_mem (by omega)))
  | variants hsource htarget hlenτ hτ hV hnone hlenυ hends ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      intro υs' hυs' υ' hυ'
      obtain ⟨m, hm'⟩ := BC.Variants.exists_lookup_of_mem hυs'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ'
      obtain ⟨υs, hm⟩ := Option.ne_none_iff_exists'.mp
        (fun h => by rw [(hnone m).mp h] at hm'; cases hm')
      have hl := hlenυ m υs υs' ⟨hm, hm'⟩
      exact ih m υs υs' ⟨hm, hm'⟩ k (by omega) hk havoid
        (hfrozen υs (BC.Variants.lookup_mem hm) _ (List.getElem_mem _))
  | mutBorrowDead hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | mutBorrowLive hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen ⊢
      exact ⟨hfrozen.1, ihp havoid hfrozen.2.1, ihc havoid hfrozen.2.2⟩
  | shrBorrowDead hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | mutLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | shrLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | shrBorrowLive hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen ⊢
      exact ⟨hfrozen.1, ih havoid hfrozen.2⟩
  | mutLoanLive hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen ⊢
      exact ⟨hfrozen.1, ih havoid hfrozen.2⟩
  | shrLoanLive hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] at hfrozen ⊢
      exact ⟨hfrozen.1, ih havoid hfrozen.2⟩
  | box hsource htarget hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      exact ih havoid hfrozen
  | bot hsource htarget hcompat =>
      subst_vars
      intro _ _ _
      simp only [BCValueAllFrozenDeep]

/-- Lifetime ending preserves frozenness of a BC type: frozen lifetimes
    survive in the target, so the rules that kill a dead lifetime cannot fire.
    `End-Bottom` may replace a bottom annotation by any compatible type, but
    bottom annotations are layout-only witnesses that `BCValueAllFrozenDeep`
    ignores. -/
private theorem BCValueAllFrozenDeep.endLifetimes
    {Γ Ξ : BC.LftCtx}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α) :
    ∀ {τ τ' : BC.Ty}, BC.Ty.EndLifetimes D Ξ τ τ' →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ τ' :=
  fun hend h => BCValueAllFrozenDeep.endLifetimes_core hend havoid h

/-- The LLBCα counterpart: lifetime ending preserves `frozen_value`. It is
    stated as a `Frozen`-preservation rather than a syntactic equality because
    `EndValue-Bottom-None` and `EndValue-Bottom-Some` let the bottom annotation
    be replaced by any compatible type. -/
private theorem Value.Frozen.endLifetimes
    {Γ Ξ : BC.LftCtx}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α) :
    ∀ {v v' : Value}, Value.EndLifetimes D Ξ v v' →
      v.Frozen Γ → v'.Frozen Γ := by
  intro v v' hend
  induction hend with
  | ifThenElse hs ht hi hi₀ ho ih =>
      subst_vars
      intro h
      exact ⟨ih h.1, BCValueAllFrozenDeep.endLifetimes havoid hi₀ h.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid ho h.2.2⟩
  | resLoan hs ht hp hc hf hn hseq ih =>
      subst_vars
      intro h
      simp only [Value.Frozen] at h ⊢
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp h.2.2.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.2.2.2.1, ?_⟩
      intro τ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact BCValueAllFrozenDeep.endLifetimes havoid (hseq i (by omega))
        (h.2.2.2.2.2.2.2 _ (List.getElem_mem (by omega)))
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      intro h
      simp only [Value.Frozen] at h ⊢
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp h.2.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf₀ h.2.2.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.2.2.2.1, ?_⟩
      intro τ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact BCValueAllFrozenDeep.endLifetimes havoid (hseq i (by omega))
        (h.2.2.2.2.2.2.2 _ (List.getElem_mem (by omega)))
  | cyclicResLoan hs ht hf hn hseq hc ih =>
      subst_vars
      intro h
      simp only [Value.Frozen] at h ⊢
      refine ⟨h.1, h.2.1, ih h.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.1, ?_⟩
      intro τ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact BCValueAllFrozenDeep.endLifetimes havoid (hseq i (by omega))
        (h.2.2.2.2 _ (List.getElem_mem (by omega)))
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      intro h
      simp only [Value.Frozen] at h ⊢
      refine ⟨h.1, h.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf₀ h.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp h.2.2.2.2.1, ?_⟩
      intro τ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact BCValueAllFrozenDeep.endLifetimes havoid (hseq i (by omega))
        (h.2.2.2.2.2 _ (List.getElem_mem (by omega)))
  | activatedResLoan hs ht hp hc hf hi ih =>
      subst_vars
      intro h
      simp only [Value.Frozen] at h ⊢
      exact ⟨h.1, h.2.1, ih h.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp h.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc h.2.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.2.2⟩
  | activatedResBorrow hs ht hp hf hi ih =>
      subst_vars
      intro h
      simp only [Value.Frozen] at h ⊢
      exact ⟨h.1, h.2.1, ih h.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp h.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.2⟩
  | lit hsource htarget =>
      subst_vars
      intro _
      trivial
  | fnPtr hsource htarget hlen hτs hτ hτ₀ =>
      rename_i τs τs' _ _ _ _
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      refine ⟨fun σ hσ => ?_,
        BCValueAllFrozenDeep.endLifetimes havoid hτ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hτ₀ hfrozen.2.2⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
      rw [hτs j (by omega)]
      refine BCValueAllFrozenDeep.mapOptNoLayout (g := fun α => if BC.LftDead Ξ α then none else α)
        (if_pos (BC.LftDead.emptyDead rfl)) (fun α hα => ?_) _
        (hfrozen.1 _ (List.getElem_mem (by omega)))
      have hnd : ¬ BC.LftDead Ξ α := LftFrozenOrBound.not_dead havoid hα
      simp only [hnd, if_false]
      exact hα
  | var hsource htarget hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ih hfrozen
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i vs vs'
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact Values.Frozen.of_get (fun i hi =>
        ih i (by omega)
          (Values.Frozen.get hfrozen i (by omega)))
  | mutLoan hsource htarget hfuture hlen hcomponents =>
      rename_i ℓ α₀ α τ_f τ'_f τs τs'
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      refine ⟨hfrozen.1, hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hfuture
          hfrozen.2.2.1, ?_⟩
      intro σ hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact BCValueAllFrozenDeep.endLifetimes havoid
        (hcomponents i (by omega))
        (hfrozen.2.2.2 _ (List.getElem_mem (by omega)))
  | mutBorrow hsource htarget hpin hpromise hcurrent ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1, hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hpin
          hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hpromise
          hfrozen.2.2.2.1,
        ih hfrozen.2.2.2.2⟩
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc₀ hfrozen.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc hfrozen.2.2.2.2⟩
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc₀ hfrozen.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc hfrozen.2.2.2.2.1,
        ih hfrozen.2.2.2.2.2⟩
  | cyclicMutLoan hsource htarget hfuture hlen hcomponents =>
      subst_vars
      intro hfrozen
      -- `Value.Frozen` of a cyclic mutable loan is `False`.
      simp only [Value.Frozen] at hfrozen
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc₀ hfrozen.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc hfrozen.2.2.2.2.1,
        ih hfrozen.2.2.2.2.2⟩
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner ih =>
      subst_vars
      intro hfrozen
      -- `Value.Frozen` of a pinned mutable borrow is `False`.
      exact hfrozen.1.elim
  | virtualMutLoan hsource htarget hinner hfuture hlen hcomponents ih =>
      rename_i v₀ v'₀ α₀ α τ_f τ'_f τs τs'
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      refine ⟨hfrozen.1, hfrozen.2.1, ih hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hfuture
          hfrozen.2.2.2.1, ?_⟩
      intro σ hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact BCValueAllFrozenDeep.endLifetimes havoid
        (hcomponents i (by omega))
        (hfrozen.2.2.2.2 _ (List.getElem_mem (by omega)))
  | fakeMutLoan hsource htarget hinner ih
  | shrLoan hsource htarget hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1, ih hfrozen.2⟩
  | shrBorrow hsource htarget hp hc =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp hfrozen.2.1,
        hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc hfrozen.2.2.2⟩
  | deadShrBorrowNone hsource htarget htype₀ htype =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype hfrozen.2.2⟩
  | deadShrBorrowSome hsource htarget htype₀ htype hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype hfrozen.2.2.1,
        ih hfrozen.2.2.2⟩
  | box hsource htarget hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ih hfrozen
  | botNone hsource htarget hcompat =>
      subst_vars
      intro _
      trivial
  | botSome hsource htarget hinner hcompat ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ih hfrozen
  | adt hsource htarget hlenα hαs hlenτ' hτ' hθ hlenυ hcomponents hζ ih =>
      rename_i βs βs' θ₀ θ'₀ τs' ρs' υs υs' ηs ζ ζ' φ
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      obtain ⟨lfts, θ, he, hlfts, hargs, hθfz⟩ := hfrozen.2 trivial
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨Values.Frozen.of_get (fun k hk =>
        ih k (by omega) (Values.Frozen.get hfrozen.1 k (by omega))), ?_⟩
      intro _
      have hfix : βs' = βs := by
        apply List.ext_getElem hlenα.symm
        intro i hi hi'
        rw [hαs i hi']
        have hfz := hlfts _ (List.getElem_mem hi')
        rcases hγ : βs[i] with _ | γ
        · rw [hγ] at hfz; exact hfz.elim
        · rw [hγ] at hfz
          unfold BorrowCheck.BC.LftCtx.endLft
          exact if_neg (fun hd => BC.LftDead.not_live (α := γ) hd (havoid γ hfz))
      refine ⟨βs', θ'₀, rfl, ?_, ?_, BCValueAllFrozenDeep.endLifetimes havoid hθ hθfz⟩
      · rw [hfix]
        exact hlfts
      · intro σ hσ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
        exact BCValueAllFrozenDeep.endLifetimes havoid
          (hτ' j (by omega))
          (hargs _ (List.getElem_mem (by omega)))
  | cons hsource htarget hlenτ hcompat hlenυ hcomponents ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      refine ⟨Values.Frozen.of_get (fun k hk =>
        ih k (by omega) (Values.Frozen.get hfrozen.1 k (by omega))), ?_⟩
      intro hfalse
      cases hfalse
  | variants hsource htarget hlenυ hcomponents hbc ih =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨Values.Frozen.of_get (fun k hk =>
        ih k (by omega) (Values.Frozen.get hfrozen.1 k (by omega))),
        BCValueAllFrozenDeep.endLifetimes havoid hbc hfrozen.2⟩


private theorem subtypeSequence.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) :
    ∀ {τ_f τ'_f : BC.Ty} {τs τs' : List BC.Ty},
      subtypeSequence D Δ Γ Α τ_f τs →
      BC.Ty.WellFormed D Δ.toBC τ_f →
      τ_f.EndLifetimes D Ξ τ'_f →
      List.Forall₂ (BC.Ty.EndLifetimes D Ξ) τs τs' →
      subtypeSequence D Δ Γ' Α τ'_f τs' := by
  intro τ_f τ'_f τs τs' hseq hwf hf hs
  induction hs generalizing τ_f τ'_f with
  | nil =>
      trivial
  | @cons τ τ' τs τs' hτ htail ih =>
      exact ⟨Subtype.endLifetimesCtx_alphaRec hD hctx hΑ hseq.1 hwf hf hτ,
        ih hseq.2 (hseq.1.wf_fwd hD hwf) hτ⟩

/-- Ending the lifetimes of a list of well-formed BC types yields well-formed
    BC types. -/
private theorem BCValues.wellFormed_endLifetimes {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Ξ : BC.LftCtx}
    {τs τs' : List BC.Ty}
    (hs : List.Forall₂ (BC.Ty.EndLifetimes D Ξ) τs τs')
    (hwf : ∀ τ ∈ τs, BC.Ty.WellFormed D Δ τ) :
    ∀ τ ∈ τs', BC.Ty.WellFormed D Δ τ := by
  induction hs with
  | nil => intro τ hτ; simp at hτ
  | @cons σ σ' σs σs' hσ _ ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hσ.wf_fwd hD (hwf σ (by simp))
      · exact ih (fun ρ hρ => hwf ρ (by simp [hρ])) τ hmem
private theorem BC.endLifetime_eq_self'
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    (hα : BC.LftValid Ξ α) :
    BC.LftCtx.endLft Ξ α = α :=
  BorrowCheck.BC.LftCtx.endLft_eq_self hα

private theorem SharedEndCtx.terminal
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hctx : BC.EndCtx (Γ.kill Alpha)
      (Γ.endLifetimes Alpha) (Γ.kill Alpha)) :
    SharedEndCtx (Γ.kill Alpha)
      (Γ.endLifetimes Alpha) (Γ.kill Alpha) where
  endCtx := hctx
  endedDead := by
    intro α hα
    exact hα

/-- The field values of a valid ADT value are valid. -/
private theorem Value.AllValidLifetimes.adt_vs {Γ : BC.LftCtx} {T : String} {n : Nat}
    {b : Bool} {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (h : (Value.adt T n b αs τs vs ηs ζ φ).AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h.2
  | some αs => exact h.2.2.2.2

set_option hygiene false in
/-- The weak well-formedness of a sub-value, read from the unfolded `hww`. -/
local macro "ww_close" : tactic => `(tactic| first
  | assumption
  | exact hww
  | exact hww.1
  | exact hww.2.1
  | exact hww.2.2.1
  | exact hww.2.2.2.1)

open Classical in
/-- `BC.LftCtx.extend_map` along a single map, for lifetimes `β⃗` already live on the target
    side: no freshness is needed. -/
private theorem LftCtx.extend_map_live {Γ_d Γ : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint} (s : Option Lifetime → Option Lifetime)
    (hle : ∀ {a b}, BC.LftLe Γ_d a b → BC.LftLe Γ (s a) (s b))
    (hdead : ∀ {a}, BC.LftDead Γ_d a → BC.LftDead Γ (s a))
    (hfree : ∀ x, s (some x) = none ∨ ∃ y, s (some x) = some y)
    (hβΓ : ∀ β ∈ βs, β ∈ Γ.live) :
    (∀ {a b}, BC.LftLe (Γ_d.extend βs C) a b →
      BC.LftLe (Γ.extend βs (C.map (fun c => ⟨s c.shorter, s c.longer⟩))) (s a) (s b)) ∧
    (∀ {a}, BC.LftDead (Γ_d.extend βs C) a →
      BC.LftDead (Γ.extend βs (C.map (fun c => ⟨s c.shorter, s c.longer⟩))) (s a)) := by
  set C' : List BC.LftOptConstraint := C.map (fun c => ⟨s c.shorter, s c.longer⟩) with hC'
  have hE := BC.LftCtx.extend_eq_killSet Γ βs C'
  have hEd := BC.LftCtx.extend_eq_killSet Γ_d βs C
  have hdR : ∀ {a}, BC.LftDead Γ a → BC.LftDead (Γ.extendPre βs C') a := by
    intro a hd
    cases hd with
    | @dead y hdeq hy =>
        cases hdeq
        exact .dead rfl (fun h => (BC.LftCtx.mem_extendPre_live.mp h).elim hy
          (fun hb => hy (hβΓ y hb)))
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  have hQd : ∀ {a}, BC.LftDead (Γ_d.extendPre βs C) a → BC.LftDead Γ_d a := by
    intro a hd
    cases hd with
    | @dead y hdeq hy => cases hdeq; exact .dead rfl (fun h => hy (BC.LftCtx.mem_extendPre_live.mpr (Or.inl h)))
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  have hdS : ∀ {a}, BC.LftDead (Γ_d.extendPre βs C) a →
      BC.LftDead (Γ.extendPre βs C') (s a) :=
    fun hd => hdR (hdead (hQd hd))
  have hii : ∀ {a}, BC.LftDead (Γ_d.extendPre βs C) a → BC.LftDead (Γ.extend βs C') (s a) := by
    intro a hd
    rw [hE]
    exact BC.LftDead.killSet_mono _ (hdS hd)
  have hcm : ∀ {c}, c ∈ C → (⟨s c.shorter, s c.longer⟩ : BC.LftOptConstraint) ∈ C' :=
    fun hc => List.mem_map.mpr ⟨_, hc, rfl⟩
  have hkill : ∀ {c}, c ∈ C → ∀ {u}, c.shorter = some u →
      BC.LftDead (Γ.extendPre βs C') (s c.longer) →
      BC.LftDead (Γ.extend βs C') (s (some u)) := by
    intro c hc u hcs hcl
    rcases hfree u with hu | ⟨y, hy⟩
    · rw [hu]; exact .emptyDead rfl
    · rw [hy, hE]
      by_cases hyl : y ∈ (Γ.extendPre βs C').live
      · exact BC.LftDead.killSet_mem _ (BC.LftCtx.mem_extendKilled.mpr
          ⟨hyl, _, hcm hc, by rw [hcs, hy], hcl⟩)
      · exact BC.LftDead.killSet_mono _ (.dead rfl hyl)
  have hiii : ∀ k ∈ Γ_d.extendKilled βs C, BC.LftDead (Γ.extend βs C') (s (some k)) := by
    intro k hk
    obtain ⟨_, c, hcC, hcs, hcl⟩ := BC.LftCtx.mem_extendKilled.mp hk
    exact hkill hcC hcs (hdS hcl)
  have hi : ∀ u v, (⟨u, v⟩ : BC.LftConstraint) ∈ (Γ_d.extendPre βs C).constraints →
      BC.LftLe (Γ.extend βs C') (s (some u)) (s (some v)) := by
    intro u v huv
    rcases BC.LftCtx.mem_extendPre_constraints huv with hΓ | ⟨⟨c, hcC, hcs, hcl⟩, _, _⟩
    · have hsub : Γ.constraints ⊆ (Γ.extendPre βs C').constraints :=
        fun _ h => Finset.mem_union_left _ h
      rcases BC.LftLe.dead_or_of_constraints_subset hsub (hle (.assum hΓ)) with hdu | hle'
      · refine .deadLe ?_
        rw [hE]
        exact BC.LftDead.killSet_mono _ (hdR hdu)
      · rw [hE]
        exact hle'.killSet_mono _
    · rcases hfree u with hu | ⟨y, hy⟩
      · rw [hu]; exact .deadLe (.emptyDead rfl)
      · by_cases hyl : y ∈ (Γ.extendPre βs C').live
        · rcases hfree v with hv | ⟨y', hy'⟩
          · refine .deadLe (hkill hcC hcs ?_)
            rw [hcl, hv]; exact .emptyDead rfl
          · by_cases hyl' : y' ∈ (Γ.extendPre βs C').live
            · rw [hy, hy', hE]
              exact (BC.LftLe.assum (BC.LftCtx.mem_extendPre_constraints_of (hcm hcC)
                (by rw [hcs, hy]) (by rw [hcl, hy']) hyl hyl')).killSet_mono _
            · refine .deadLe (hkill hcC hcs ?_)
              rw [hcl, hy']; exact .dead rfl hyl'
        · rw [hy, hE]
          exact .deadLe (BC.LftDead.killSet_mono _ (.dead rfl hyl))
  have hlift : ∀ {a b}, BC.LftLe (Γ_d.extendPre βs C) a b →
      BC.LftLe (Γ.extend βs C') (s a) (s b) := by
    intro a b h
    induction h with
    | refl heq => exact .reflOld (congrArg s heq)
    | assum hc => exact hi _ _ hc
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hii hd)
  have hD : ∀ {a}, BC.LftDead (Γ_d.extend βs C) a → BC.LftDead (Γ.extend βs C') (s a) := by
    intro a hd
    rw [hEd] at hd
    cases hd with
    | @dead x hdeq hx =>
        cases hdeq
        by_cases hxP : x ∈ (Γ_d.extendPre βs C).live
        · have hk : ∃ k ∈ Γ_d.extendKilled βs C,
              BC.LftLe (Γ_d.extendPre βs C) (some x) (some k) :=
            Classical.byContradiction fun hn => hx (Finset.mem_filter.mpr ⟨hxP, hn⟩)
          obtain ⟨k, hkK, hle'⟩ := hk
          exact BC.LftDead.leDead (hiii k hkK) (hlift hle')
        · exact hii (.dead rfl hxP)
    | emptyDead hdeq => cases hdeq; exact hii (.emptyDead rfl)
  refine ⟨fun {a b} h => ?_, hD⟩
  induction h with
  | refl heq => exact .reflOld (congrArg s heq)
  | assum hc => exact hlift (.assum (Finset.mem_filter.mp (hEd ▸ hc)).1)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hD hd)

open Classical in
/-- Opening lifetimes with constraints whose longer sides are among the opened ones kills
    nothing: every live lifetime and every opened one is live in the extension. -/
private theorem LftCtx.mem_extend_live_of_longer {Γ : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint} (hC : ∀ c ∈ C, ∃ β ∈ βs, c.longer = some β)
    {x : Lifetime} (hx : x ∈ Γ.live ∨ x ∈ βs) : x ∈ (Γ.extend βs C).live := by
  rw [BC.LftCtx.extend_eq_killSet]
  refine Finset.mem_filter.mpr ⟨BC.LftCtx.mem_extendPre_live.mpr hx, ?_⟩
  rintro ⟨k, hk, -⟩
  obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hk
  obtain ⟨β, hβ, hl⟩ := hC c hc
  rw [hl] at hd
  cases hd with
  | dead hdeq hn => cases hdeq; exact hn (BC.LftCtx.mem_extendPre_live.mpr (Or.inr hβ))
  | emptyDead hdeq => cases hdeq

open Classical in
/-- Constraints with an empty shorter side are ignored when opening lifetimes. -/
private theorem LftCtx.extend_none_shorter {Γ : BC.LftCtx} {βs : List Lifetime}
    {C : List BC.LftOptConstraint} (hC : ∀ c ∈ C, c.shorter = none) :
    Γ.extend βs C = Γ.extend βs [] := by
  have key : ∀ (f : BC.LftOptConstraint → Option BC.LftConstraint),
      (∀ c ∈ C, f c = none) → C.filterMap f = [] :=
    fun f hf => List.filterMap_eq_nil_iff.mpr hf
  unfold BC.LftCtx.extend
  simp (disch := first | exact fun c hc => (by rw [hC c hc] : _) | fail) only
    [key, List.filterMap_nil]
  congr 1
  ext γ
  simp only [Finset.mem_filter, List.not_mem_nil, false_and, exists_false, and_false,
    iff_false, not_and]
  rintro _ ⟨c, hc, hs, -⟩
  rw [hC c hc] at hs
  cases hs

/-- The ending relation extends to the field context `Γ ∪ {η⃗, ζ ≤ η⃗}` of a folded value
    whose hidden lifetimes stay live in the ending context and in the target context; the
    anchor is ended. -/
private theorem EndCtx.extendFolded {Γ₀ Γ₁ Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ₀ Γ₁ Ξ)
    {ηs : List Lifetime} (hηΞ : ∀ η ∈ ηs, η ∈ Ξ.live) (hηΓ : ∀ η ∈ ηs, η ∈ Γ₁.live)
    (ζ : Option Lifetime) :
    BC.EndCtx
      (Γ₀.extend ηs (List.flatMap (fun z =>
        List.map (fun η => ({ shorter := some z, longer := some η } : BC.LftOptConstraint)) ηs)
        ζ.toList))
      (Γ₁.extend ηs (List.flatMap (fun z =>
        List.map (fun η => ({ shorter := some z, longer := some η } : BC.LftOptConstraint)) ηs)
        (Ξ.endLft ζ).toList)) Ξ := by
  have hfree : ∀ x, Ξ.endLft (some x) = none ∨ ∃ y, Ξ.endLft (some x) = some y := by
    intro x
    rcases Ξ.endLft (some x) with _ | y
    · exact Or.inl rfl
    · exact Or.inr ⟨y, rfl⟩
  obtain ⟨hle, hdead⟩ := LftCtx.extend_map_live (Γ_d := Γ₀) (Γ := Γ₁) (βs := ηs)
    (C := List.flatMap (fun z =>
        List.map (fun η => ({ shorter := some z, longer := some η } : BC.LftOptConstraint)) ηs)
        ζ.toList) Ξ.endLft hctx.lftLe hctx.lftDead hfree hηΓ
  have hη : ∀ η ∈ ηs, Ξ.endLft (some η) = some η := by
    intro η hm
    have hnd : ¬ BC.LftDead Ξ (some η) := fun hd => by
      cases hd with
      | dead hdeq hn => cases hdeq; exact hn (hηΞ η hm)
      | emptyDead hdeq => cases hdeq
    simp only [BC.LftCtx.endLft, hnd, if_false]
  have heq : Γ₁.extend ηs ((List.flatMap (fun z =>
        List.map (fun η => ({ shorter := some z, longer := some η } : BC.LftOptConstraint)) ηs)
        ζ.toList).map (fun c => ⟨Ξ.endLft c.shorter, Ξ.endLft c.longer⟩)) =
      Γ₁.extend ηs (List.flatMap (fun z =>
        List.map (fun η => ({ shorter := some z, longer := some η } : BC.LftOptConstraint)) ηs)
        (Ξ.endLft ζ).toList) := by
    rcases ζ with _ | z
    · simp [BC.LftCtx.endLft, BC.LftDead.emptyDead rfl]
    · by_cases hd : BC.LftDead Ξ (some z)
      · have hz : Ξ.endLft (some z) = none := by simp [BC.LftCtx.endLft, hd]
        rw [hz]
        simp only [Option.toList_none, List.flatMap_nil]
        refine LftCtx.extend_none_shorter ?_
        intro c hc
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_map, List.mem_map, Function.comp_apply] at hc
        obtain ⟨η, -, rfl⟩ := hc
        exact hz
      · have hz : Ξ.endLft (some z) = some z := by simp [BC.LftCtx.endLft, hd]
        rw [hz]
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_map]
        congr 1
        refine List.map_congr_left fun η hm => ?_
        simp only [Function.comp_apply, hz, hη η hm]
  rw [← heq]
  exact ⟨hle, hdead⟩

/-- **Structural transport of LLBCα forgettability across a lifetime-ending
    step.**

    `Forgettable.endLifetimesTerminal` routes through `toBC` and therefore ends
    in `Forgettable.of_toBC`, which demands the *target* value's
    well-formedness **at the forgettability index**. That couples two indices
    which `Value.WellFormed`'s `.var` clause deliberately keeps apart: the
    clause states forgettability at the fixed index `∅` while the payload's
    well-formedness sits at the ambient `Α`. Decoupling the two indices inside
    `transportForgettableBackward` is unsound — `Subtype-SharedLoan-Subsumed`
    refutes it — so the transport has to be **structural**: this proof descends
    the value itself and never converts, so it needs no well-formedness of the
    target at all. -/
private theorem Forgettable.endLifetimesStructural {Δ : TyVarCtx}
    {Ξ Γv : BC.LftCtx}
    (hD : D.WellFormed) :
    ∀ {v v' : Value},
      v.EndLifetimes D Ξ v' →
      ∀ {Γ₀ Γ₁ : BC.LftCtx}, BC.EndCtx Γ₀ Γ₁ Ξ →
      (∀ η ∈ v.hidden, η ∈ Ξ.live ∧ η ∈ Γ₁.live) →
      ∀ {Α : BC.LftSet} {inside : Bool},
        Forgettable D Δ Γ₀ Α inside v →
        v.noLifetimeFor Ξ →
        v.BCWellFormed D Δ → v.WeakWellFormed D Δ → v.AllValidLifetimes Γv →
        (∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) →
        Forgettable D Δ Γ₁ Α inside v' := by
  intro v v' hend
  have hΑempty : ∀ β ∈ (∅ : BC.LftSet), BC.LftCtx.endLft Ξ β = β :=
    fun _ hβ => absurd hβ (by simp)
  induction hend with
  | ifThenElse hs ht hi hi₀ ho ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv hfi hfo =>
          cases hv
          exact .ifThenElse rfl (ih hctx hH hfi hnone hwf.1 (by ww_close) hvv.1 hΑ)
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hfo hwf.2.1 ho)
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | box hv | adt hv | bot hv | fnPtr hv | variants hv => cases hv
  | @resLoan source target current current' res vis ℓ α₀ β₀ α β p p' f f' ts ts'
      hs ht hp hc hf hn hseq ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | resLoan hv htype hfc hfl =>
          cases hv
          have hk := hctx.kill α
          rw [BC.endLifetime_eq_self' hnone.2.1] at hk
          have hlw := BC.Ty.WellFormedL.latestFuture hwf.2.2.2.2.2.1.toL (fun t ht => (hwf.2.2.2.2.2.2 t ht).toL)
          refine .resLoan rfl ?_ (ih hctx hH hfc.change_alpha_inside hnone.2.2.2.2 hwf.2.1 (by ww_close)
            hvv.2.2.2.2.1 hΑempty).change_alpha_inside ?_
          · exact Subtype.endLifetimesCtx_alphaRecL hD hk hΑempty htype (bcwf hwf.2.1)
              (hc.toBC hnone.2.2.2.2) hp
          · exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hfl
              (BC.Ty.WellFormed.mutLoan_iff.mpr
                ⟨wfLatest hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2, BC.LftVar.closedIn_bind_free _ _⟩)
              (.mutLoan_valid hnone.2.2.2.1 (latestFuture.endLifetimes hf hn hseq))
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
          | fnPtr hv | variants hv => cases hv
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | resBorrow hv hbc =>
          cases hv
          have hlw := BC.Ty.WellFormedL.latestFuture hwf.2.1.toL (fun t ht => (hwf.2.2.2 t ht).toL)
          have hwhole := hwf.1.toL
          have hcomp : BC.Compat D f (latestFuture p ts) := by
            cases res with
            | false =>
                simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff] at hwhole
                exact hwhole.1
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.resBorrow_iff] at hwhole
                exact hwhole.1.symm
          refine .resBorrow rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
            (.mutBorrow_valid hnone.2.2.2 hf (latestFuture.endLifetimes hp hn hseq)))
          exact BC.Ty.WellFormed.mutBorrow_iff.mpr
            ⟨hcomp, hwf.2.2.1, wfLatest hwf.2.1 hwf.2.2.2, BC.LftVar.closedIn_bind_free _ _⟩
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
          | fnPtr hv | variants hv => cases hv
  | cyclicResLoan hs ht hf hn hseq hc ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | cyclicResLoan hv hbc =>
          cases hv
          have hlw := BC.Ty.WellFormedL.latestFuture hwf.2.2.1.toL (fun t ht => (hwf.2.2.2 t ht).toL)
          exact .cyclicResLoan rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (BC.Ty.WellFormed.mutLoan_iff.mpr
              ⟨wfLatest hwf.2.2.1 hwf.2.2.2, by simp [BC.LftVar.ClosedIn]⟩)
            (.mutLoan_valid (α := some _) (BC.LftValid_some.mpr hnone.2.1) (latestFuture.endLifetimes hf hn hseq)))
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv
          | variants hv => cases hv
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | cyclicResBorrow hv hbc =>
          cases hv
          exact .cyclicResBorrow rfl (Forgettable.endLifetimesCtx_alphaRecL hD hctx hΑ hbc
            (by simpa only [Value.toBC] using hwf.1)
            (.mutBorrow_valid hnone.2 hf (latestFuture.endLifetimes hp hn hseq)))
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | box hv | adt hv | bot hv | fnPtr hv
          | variants hv => cases hv
  | activatedResLoan hs ht hp hc hf hi ih =>
      rename_i v_l v'_l α β τ_p τ'_p τ_c τ'_c τ_f τ'_f
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | activatedResLoan hv hsub hfi =>
          cases hv
          refine .activatedResLoan rfl ?_ (ih hctx hH hfi hnone.2.2 hwf.2 (by ww_close) hvv.2.2.1 hΑ)
          have hkill := hctx.kill α
          rw [BC.endLifetime_eq_self' hnone.1] at hkill
          exact Subtype.endLifetimesCtx_alphaRecL hD hkill hΑempty hsub
            (BC.Ty.WellFormedLayout.resLoan_iff.mp
              (by simpa only [Value.toBC] using hwf.1)).2.2.2.1 hc hp
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv
          | fnPtr hv | variants hv => cases hv
  | activatedResBorrow hs ht hp hf hi ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv hbc hfi =>
          cases hv
          refine .activatedResBorrow rfl ?_ (ih hctx hH hfi hnone.2.2 hwf.2 (by ww_close) hvv.2.2.1 hΑ)
          exact Forgettable.endLifetimesCtx_alphaRecL hD hctx hΑ hbc
            (by simpa only [Value.toBC] using hwf.1)
            (.resBorrow rfl rfl (BC.endLifetime_eq_self' hnone.1).symm
              (BC.endLifetime_eq_self' hnone.2.1).symm hp hf)
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv
          | variants hv => cases hv
  | lit hsource htarget =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .lit rfl
  | fnPtr hsource htarget _ hτ =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .fnPtr rfl
  | var hsource htarget hinner ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      cases hforget with
      | var hv hty =>
          cases hv
          exact .var rfl hty
      | _ => simp only [reduceCtorEq] at *
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i vs vs'
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      cases hforget with
      | tuple hv hcomp =>
          cases hv
          refine .tuple rfl (fun i hi => ?_)
          have hiSource : i < vs.length := by omega
          exact ih i hiSource hctx (fun η hη => hH η (Values.mem_hidden_of_getElem hiSource hη))
            (hcomp i hiSource)
            (hnone _ (List.getElem_mem hiSource))
            (Values.BCWellFormed.get hwf i hiSource)
            (Values.WeakWellFormed.get hww (List.getElem?_eq_getElem hiSource)) (Values.AllValidLifetimes.get hvv i hiSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | mutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ α₀ α τ_f τ'_f τs τs'
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | mutLoan hv hbc =>
          cases hv
          have hlatestWf :
              BC.Ty.WellFormed D Δ.toBC (latestFuture τ_f τs) := wfLatest hwf.1 hwf.2
          refine .mutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Ty.EndLifetimes.mutLoan_valid (α := some α) (BC.LftValid_some.mpr hnone.2)
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hlatestWf, by simp [BC.LftVar.ClosedIn]⟩
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hsource htarget hpin hp hcurrent ih =>
      rename_i current current' ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | mutBorrow hv hsub hinner =>
          cases hv
          have hαSelf : BC.LftCtx.endLft Ξ α = α :=
            BC.endLifetime_eq_self' hnone.2.1
          have hkill := hctx.kill α
          rw [hαSelf] at hkill
          have hwfτc : BC.Ty.WellFormedLayout D Δ.toBC current.toBC :=
            bcwf hwf.2.2
          have hendc :
              BC.Ty.EndLifetimes D Ξ current.toBC current'.toBC :=
            hcurrent.toBC hnone.2.2
          exact .mutBorrow rfl
            (Subtype.endLifetimesCtx_alphaRecL hD hkill hΑempty hsub
              hwfτc hendc hp)
            (ih hctx hH hinner.change_alpha_inside hnone.2.2 hwf.2.2 (by ww_close) hvv.2.2.2.2
              hΑempty).change_alpha_inside
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | deadMutBorrow hv hsub =>
          cases hv
          have hkill := hctx.kill α
          rw [BC.endLifetime_eq_self' hnone] at hkill
          exact .deadMutBorrow rfl
            (Subtype.endLifetimesCtx_alphaRec hD hkill hΑempty hsub hwf.2.2.1 hc hp)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner ih =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | deadMutBorrow hv hsub =>
          cases hv
          have hkill := hctx.kill α
          rw [BC.endLifetime_eq_self' hnone.1] at hkill
          exact .deadMutBorrow rfl
            (Subtype.endLifetimesCtx_alphaRec hD hkill hΑempty hsub hwf.2.2.1 hc hp)
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ α τ_f τ'_f τs τs'
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | cyclicMutLoan hv hbc =>
          cases hv
          have hlatestWf :
              BC.Ty.WellFormed D Δ.toBC (latestFuture τ_f τs) := wfLatest hwf.1 hwf.2
          refine .cyclicMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Ty.EndLifetimes.mutLoan_valid hnone
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hlatestWf, BC.LftVar.closedIn_bind_free _ _⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent ih =>
      rename_i current current' ℓ β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | cyclicMutBorrow hv hsub hinner =>
          cases hv
          exact .cyclicMutBorrow rfl
            (Subtype.endLifetimesCtx_alphaRec hD hctx hΑempty hsub
              hwf.2.2.1 hc hp)
            (ih hctx hH hinner.change_alpha_inside hnone.2 hwf.2.2.2.1 (by ww_close)
              hvv.2.2.2.2.2.2 hΑempty).change_alpha_inside
      | _ => simp only [reduceCtorEq] at *
  | pinnedMutBorrow hsource htarget hp₀ hp hc hcurrent ih =>
      rename_i current current' ℓ α₀ β τ_p_0 τ'_p_0 τ_p τ'_p τ_c τ'_c
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | pinnedMutBorrow hv hsub hinner =>
          cases hv
          have hkill := hctx.kill β
          rw [BC.endLifetime_eq_self' hnone.2.1] at hkill
          exact .pinnedMutBorrow rfl
            (Subtype.endLifetimesCtx_alphaRec hD hkill hΑempty hsub
              hwf.2.2.1 hc hp)
            (ih hctx hH hinner.change_alpha_inside hnone.2.2 hwf.2.2.2 (by ww_close)
              hvv.2.2.2.2.2 hΑempty).change_alpha_inside
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      rename_i current current' α₀ α τ_f τ'_f τs τs'
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | virtualMutLoan hv hbc hinner =>
          cases hv
          have hlatestWf :
              BC.Ty.WellFormed D Δ.toBC (latestFuture τ_f τs) := wfLatest hwf.2.1 hwf.2.2
          refine .virtualMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Ty.EndLifetimes.mutLoan_valid (α := some α) (BC.LftValid_some.mpr hnone.2.1)
                (latestFuture.endLifetimes hf hlen hs)))
            (ih hctx hH hinner hnone.2.2 hwf.1 (by ww_close) hvv.2.2.1 hΑ)
          exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hlatestWf, by simp [BC.LftVar.ClosedIn]⟩
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hsource htarget hinner ih =>
      rename_i current current' α
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | fakeMutLoan hv hguard hinner' =>
          cases hv
          refine .fakeMutLoan rfl ?_ (ih hctx hH hinner' hnone.2 hwf (by ww_close) hvv.2 hΑ)
          rcases hguard with hin | hdead
          · exact Or.inl hin
          · refine Or.inr ?_
            have hd := hctx.lftDead hdead
            rwa [BC.endLifetime_eq_self' hnone.1] at hd
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hsource htarget hinner ih =>
      rename_i current current' vis ℓ α
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | shrLoan hv hguard hinner' =>
          cases hv
          have hΑ' : ∀ b ∈ (if vis = true then insert α Α else Α),
              BC.LftCtx.endLft Ξ b = b := by
            intro b hb
            by_cases hvt : vis = true
            case pos =>
              rw [if_pos hvt] at hb
              rcases Finset.mem_insert.mp hb with rfl | hb
              case inl => exact BC.endLifetime_eq_self' hnone.1
              case inr => exact hΑ b hb
            case neg =>
              rw [if_neg hvt] at hb
              exact hΑ b hb
          refine .shrLoan rfl (fun hvis => ?_) (ih hctx hH hinner' hnone.2 hwf (by ww_close) hvv.2 hΑ')
          rcases hguard hvis with hin | hdead | ⟨γ, hγ, hle⟩
          · exact Or.inl hin
          · refine Or.inr (Or.inl ?_)
            have hd := hctx.lftDead hdead
            rwa [BC.endLifetime_eq_self' hnone.1] at hd
          · refine Or.inr (Or.inr ⟨γ, hγ, ?_⟩)
            have hl := hctx.lftLe hle
            rwa [BC.endLifetime_eq_self' hnone.1, hΑ γ hγ] at hl
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow hsource htarget h₀ hτ =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .shrBorrow rfl
  | deadShrBorrowNone hsource htarget hτ₀ hτ =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .deadShrBorrow rfl
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .deadShrBorrow rfl
  | box hsource htarget hinner ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | box hv hinner' =>
          cases hv
          exact .box rfl (ih hctx hH hinner' hnone hwf (by ww_close) hvv hΑ)
      | _ => simp only [reduceCtorEq] at *
  | adt hsource htarget hlenα hαs hlenτ hτ hθ hlenυ hυ hζ ih =>
      rename_i T n αs αs' θ₀ θ'₀ τs ρs υs υs' ηs ζ ζ' φ
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | adt hv hd hshape hlenτ' hm hlenvs hcons hΓh hfields =>
          cases hv
          subst hΓh
          refine .adt rfl hd (by simp) (hlenτ'.trans hlenτ) hm ?_ ?_ rfl ?_
          · rw [← hlenυ]; exact hlenvs
          · intro hc
            obtain ⟨lfts, θ, he, hα, hbc⟩ := hcons ⟨rfl, hc.2⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            have hwfHeader :
                BC.Ty.WellFormedLayout D Δ.toBC (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
              obtain ⟨Td, hd', _, hα', ht, _⟩ := hwf.1
              exact BC.Ty.WellFormedLayout.adt_iff.mpr
                ⟨⟨Td, hd', by simpa using (hα' αs θ₀ rfl).1.symm, ht.symm⟩,
                  fun t ht => (hwf.2.1 t ht).toLayout, fun a ha => by
                    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
                    exact BC.LftVar.closed_ofOpt b⟩
            refine ⟨αs', θ'₀, rfl, by rw [← hlenα]; exact hα, ?_⟩
            refine Forgettable.endLifetimesCtx_alphaRecL hD hctx hΑ hbc hwfHeader
              (BC.Ty.EndLifetimes.adt rfl rfl (by simpa using hlenα) ?_ hlenτ hτ)
            exact hαs
          · intro k hk
            have hkSource : k < υs.length := by omega
            by_cases hfold : ηs = [] ∧ ζ = none
            · obtain ⟨rfl, rfl⟩ := hfold
              have hf := hfields k hkSource
              simp only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil] at hf
              simp only [BC.LftCtx.endLft, BC.LftDead.emptyDead rfl, if_true, Option.toList_none,
                List.flatMap_nil, BC.LftCtx.extend_nil_nil]
              exact ih k hkSource hctx
                (fun η hη => hH η (List.mem_append_right _
                  (Values.mem_hidden_of_getElem hkSource hη))) hf
                (hnone _ (List.getElem_mem hkSource))
                (Values.BCWellFormed.get hwf.2.2 k hkSource)
                (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hkSource))
                (Values.AllValidLifetimes.get hvv.adt_vs k hkSource) hΑ
            · have hηH : ∀ η ∈ ηs, η ∈ Ξ.live ∧ η ∈ Γ₁.live :=
                fun η hη => hH η (List.mem_append_left _ hη)
              have hsub : ∀ η ∈ υs[k].hidden, η ∈ Ξ.live ∧ η ∈ Γ₁.live :=
                fun η hη => hH η (List.mem_append_right _
                  (Values.mem_hidden_of_getElem hkSource hη))
              have hlonger : ∀ c ∈ List.flatMap (fun z => List.map (fun η =>
                  ({ shorter := some z, longer := some η } : BC.LftOptConstraint)) ηs)
                  (Ξ.endLft ζ).toList, ∃ β ∈ ηs, c.longer = some β := by
                intro c hc
                simp only [List.mem_flatMap, List.mem_map] at hc
                obtain ⟨-, -, η, hη, rfl⟩ := hc
                exact ⟨η, hη, rfl⟩
              exact ih k hkSource
                (EndCtx.extendFolded hctx (fun η hη => (hηH η hη).1)
                  (fun η hη => (hηH η hη).2) ζ)
                (fun η hη => ⟨(hsub η hη).1,
                  LftCtx.mem_extend_live_of_longer hlonger (Or.inl (hsub η hη).2)⟩)
                (hfields k hkSource)
                (hnone _ (List.getElem_mem hkSource))
                (Values.BCWellFormed.get hwf.2.2 k hkSource)
                (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hkSource))
                (Values.AllValidLifetimes.get hvv.adt_vs k hkSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | cons hsource htarget hlenτ hcompat hlenυ hυ ih =>
      rename_i υs υs'
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | adt hv hd hshape hlenArgs hm hlenvs hfolded hΓh hfields =>
          cases hv
          subst hΓh
          refine .adt rfl hd (by simp) (hlenArgs.trans hlenτ) hm ?_ ?_ rfl ?_
          · rw [← hlenυ]; exact hlenvs
          · intro hfalse
            cases hfalse.1
          · intro k hk
            have hkSource : k < υs.length := by omega
            have hf := hfields k hkSource
            simp only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil] at hf ⊢
            exact ih k hkSource hctx
              (fun η hη => hH η (List.mem_append_right _
                (Values.mem_hidden_of_getElem hkSource hη))) hf
              (hnone _ (List.getElem_mem hkSource))
              (Values.BCWellFormed.get hwf.2.2 k hkSource)
              (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hkSource)) (Values.AllValidLifetimes.get hvv.adt_vs k hkSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | botNone hsource htarget hcompat =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .bot rfl
  | variants hsource htarget hlenυ hυ hbc ih =>
      rename_i υs υs' V V'
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | variants hv hfields hbcF =>
          cases hv
          refine .variants rfl (fun k hk => ?_)
            (by
              obtain ⟨T_dF, -, -, hbcW, -⟩ := hwf.2.1
              exact Forgettable.endLifetimesCtx_alphaRec_phantom hD hctx hΑ hbcF hbcW hwf.1 hbc)
          have hkSource : k < υs.length := by omega
          exact ih k hkSource hctx
            (fun η hη => hH η (Values.mem_hidden_of_getElem hkSource hη))
            (hfields k hkSource) (hnone _ (List.getElem_mem hkSource))
            (Values.BCWellFormed.get hwf.2.2 k hkSource)
            (Values.WeakWellFormed.get hww.2.2 (List.getElem?_eq_getElem hkSource))
            (Values.AllValidLifetimes.get hvv.1 k hkSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | botSome hsource htarget hinner hcompat ih =>
      intro Γ₀ Γ₁ hctx hH Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .bot rfl

private theorem Forgettable.endLifetimesTerminal {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    {inside : Bool}
    {v v' : Value}
    {Α : BC.LftSet}
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft (Γ.kill Alpha) β = β)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hnone : v.noLifetimeFor (Γ.kill Alpha))
    (hforget : Forgettable D Δ (Γ.kill Alpha) Α
      inside v)
    (hend : v.EndLifetimes D (Γ.kill Alpha) v') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv)
    (hH : ∀ η ∈ v.hidden, η ∈ (Γ.kill Alpha).live) :
    Forgettable D Δ (Γ.endLifetimes Alpha) Α
      inside v' :=
  Forgettable.endLifetimesStructural hD hend
    (LftCtxWellFormed.endLifetimesCtx (Γ := Γ) (Alpha := Alpha))
    (fun η hη => ⟨hH η hη, hH η hη⟩) hforget hnone hwfv hwwv hvv hΑ

/-- Final metadata normalization keeps the already killed context exactly. -/
private theorem BC.Ctx.Le.endLifetimes_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} :
    BC.Ctx.Le (Γ.endLifetimes Alpha) (Γ.kill Alpha) :=
  BC.Ctx.Le.refl (Γ.kill Alpha)

/-- Ending lifetimes preserves the well-formedness of a function pointer: the
    context is unchanged (`Γ.endLifetimes Alpha` is `Γ.killSet Alpha`), and the
    clause is transported by `Value.WellFormed.fnPtr_endDead` (`FnPtrEnd.lean`). -/
private theorem Value.WellFormed.fnPtr_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Ty}
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ (Γ.kill Alpha) Α allowDead)
    (hτ : BC.Ty.EndLifetimes D (Γ.kill Alpha) τ_fn τ'_fn)
    (hτ₀ : BC.Ty.EndLifetimes D (Γ.kill Alpha) τ_fn_0 τ'_fn_0) :
    (Value.fnPtr f (τs.map (BC.Ty.endDeadLifetimes (Γ.kill Alpha))) τ'_fn
      τ'_fn_0).WellFormed D Δ (Γ.endLifetimes Alpha) Α allowDead :=
  Value.WellFormed.fnPtr_endDead hD hwf hτ hτ₀

/-- The lifetimes (outside the layout annotations) of an all-frozen type are frozen. -/
private theorem BC.endLifetime_free_eq_self
    {Ξ : BC.LftCtx} {a : Lifetime} (h : BC.LftLive Ξ a) :
    BC.LftCtx.endLft Ξ (some a) = some a :=
  BorrowCheck.BC.LftCtx.endLft_eq_self (BC.LftValid_some.mpr h)

private theorem BC.endLifetime_ofOpt_eq_self
    {Ξ : BC.LftCtx} {α : Option Lifetime} (h : BC.LftValid Ξ α) :
    BC.LftCtx.endLft Ξ α = α :=
  BorrowCheck.BC.LftCtx.endLft_eq_self h

private theorem BC.LftSet.dead_or_le_validIn' (Γ : BC.LftCtx) {Α : BC.LftSet} :
    ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ BC.LftSet.validIn Γ Α, BC.LftLe Γ β γ := by
  intro β hβ
  by_cases hl : BC.LftValid Γ β
  case pos => exact .inr ⟨β, BC.LftSet.mem_validIn.mpr ⟨hβ, hl⟩, BC.LftLe.refl⟩
  case neg =>
    rcases β with _ | b
    · exact absurd (Or.inl rfl) hl
    · exact .inl (.dead rfl fun h => hl (BC.LftValid_some.mpr h))

private theorem Value.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    (htyFrozen : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ →
      τ.AllFrozen (Γ.kill Alpha)) :
    ∀ {v v' : Value} {Α : BC.LftSet} {allowDead : Bool},
      (∀ η ∈ v.hidden, η ∈ (Γ.kill Alpha).live) →
      (∀ β ∈ Α, BC.LftCtx.endLft (Γ.kill Alpha) β = β) →
      v.WellFormed D Δ (Γ.kill Alpha) Α allowDead →
      v.noLifetimeFor (Γ.kill Alpha) →
      v.AllValidLifetimes Γ₀ →
      v.EndLifetimes D (Γ.kill Alpha) v' →
      v'.WellFormed D Δ (Γ.endLifetimes Alpha) Α allowDead := by
  intro v v' Α allowDead hH hΑ hwf hnone hvalid hend
  have hctx := LftCtxWellFormed.endLifetimesCtx (Γ := Γ) (Alpha := Alpha)
  have hΑempty :
      ∀ β ∈ (∅ : BC.LftSet), BC.LftCtx.endLft (Γ.kill Alpha) β = β :=
    fun _ hβ => absurd hβ (by simp)
  have hΑfilter : ∀ (μ : Option Lifetime) (Α' : BC.LftSet),
      ∀ β ∈ BC.LftSet.filterLe (Γ.kill Alpha) μ Α', BC.LftCtx.endLft (Γ.kill Alpha) β = β :=
    fun _ _ _ hβ => BorrowCheck.BC.LftCtx.endLft_eq_self (BC.LftSet.mem_filterLe.mp hβ).1.valid
  have hΑvalid : ∀ (Α' : BC.LftSet),
      ∀ β ∈ BC.LftSet.validIn (Γ.kill Alpha) Α', BC.LftCtx.endLft (Γ.kill Alpha) β = β :=
    fun _ _ hβ => BorrowCheck.BC.LftCtx.endLft_eq_self (BC.LftSet.liveOpt_of_mem_validIn hβ)
  have htoValid : ∀ {w : Value} {Α' : BC.LftSet} {ad : Bool},
      (∀ γ ∈ Α', BC.LftValid Γ₀ γ) →
      w.WellFormed D Δ (Γ.kill Alpha) Α' ad →
      w.HiddenLive (Γ.kill Alpha) →
      w.WellFormed D Δ (Γ.kill Alpha) (BC.LftSet.validIn (Γ.kill Alpha) Α') ad :=
    fun _ h hHL => h.change_alpha (BC.LftSet.dead_or_le_validIn' _) hHL
  induction hend generalizing Α allowDead with
    | ifThenElse hs ht hi hi₀ ho ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ⟨ih hH hΑ hwf.1 hnone hvalid.1, ho.wf_fwd hD hwf.2.1,
          hwf.2.2.1.endLifetimes hD (hwf.1.weak hD).toBCWF hi ho,
          sharedEndWF hD hctx hwf.2.2.2.1 hwf.2.2.2.2 hi₀ ho,
          hi₀.wf_fwd hD hwf.2.2.2.2⟩
    | resLoan hs ht hp hc hf hn hseq ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨ha, hb, hab, hcWf, hcomp, hpf, hfuture, hhidden, hvis, hpWf, hfWf, hseqWf⟩ := hwf
        have ha' := hctx.lftLe ha
        have hb' := hctx.lftLe hb
        have hab' := hctx.lftLe hab
        rw [BC.endLifetime_eq_self' hnone.2.1, BC.endLifetime_free_eq_self hnone.1] at ha'
        rw [BC.endLifetime_free_eq_self hnone.2.2.1,
          BC.endLifetime_eq_self' hnone.2.2.2.1] at hb'
        rw [BC.endLifetime_free_eq_self hnone.1,
          BC.endLifetime_free_eq_self hnone.2.2.1] at hab'
        refine ⟨ha', hb', hab', ih hH (hΑfilter _ _) hcWf hnone.2.2.2.2 hvalid.2.2.2.2.1,
          hcomp.endLifetimes hD (hcWf.weak hD).toBCWF hc hp,
          hpf.endLifetimesRec hD hpWf.toL hp hf,
          subtypeSequence.endLifetimesCtx hD hctx hΑ hfuture hfWf hf (List.Forall₂.of_get hn hseq),
          ?_, ?_, hp.wf_fwd hD hpWf, hf.wf_fwd hD hfWf,
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hn hseq) hseqWf⟩
        · intro hres
          obtain ⟨hd, htype, hforget⟩ := hhidden hres
          have hd' := hctx.lftDead hd
          rw [BC.endLifetime_eq_self' hnone.2.1] at hd'
          exact ⟨hd',
            HasType.endLifetimesCtx hD hctx hΑempty htype hcWf.bcWellFormed hnone.2.2.2.2 hc hp,
            Forgettable.endLifetimesStructural hD hc hctx (fun η hη => ⟨hH η hη, hH η hη⟩) hforget
              hnone.2.2.2.2 hcWf.bcWellFormed ((hcWf).weak hD)
              hvalid.2.2.2.2.1 hΑempty⟩
        · intro hv
          have hd := hctx.lftDead (hvis hv)
          rwa [BC.endLifetime_eq_self' hnone.2.2.2.1] at hd
    | resBorrow hs ht hp hn hseq hf₀ hf =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨ha, hb, hab, hres, hpromise, hcomp, hpin, hpWf, hfWf, hseqWf⟩ := hwf
        have ha' := hctx.lftLe ha
        have hb' := hctx.lftLe hb
        have hab' := hctx.lftLe hab
        rw [BC.endLifetime_free_eq_self hnone.1,
          BC.endLifetime_free_eq_self hnone.2.1] at ha'
        rw [BC.endLifetime_eq_self' hnone.2.2.2,
          BC.endLifetime_free_eq_self hnone.2.2.1] at hb'
        rw [BC.endLifetime_free_eq_self hnone.1,
          BC.endLifetime_free_eq_self hnone.2.2.1] at hab'
        have hlw := BC.Ty.WellFormedL.latestFuture hpWf.toL (fun t h => (hseqWf t h).toL)
        refine ⟨ha', hb', hab', ?_,
          subtypeSequence.endLifetimesCtx hD hctx (hΑfilter _ _) hpromise hpWf hp (List.Forall₂.of_get hn hseq),
          hcomp.endLifetimesRec hD hlw (latestFuture.endLifetimes hp hn hseq) hf,
          subtypeEndWF hD hctx hpin hfWf hf hf₀,
          hp.wf_fwd hD hpWf, hf.wf_fwd hD hfWf,
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hn hseq) hseqWf⟩
        intro hr
        have hd := hctx.lftDead (hres hr)
        rwa [BC.endLifetime_free_eq_self hnone.2.1] at hd
    | cyclicResLoan hs ht hf hn hseq hc ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hb, hh, hfuture, hcWf, hforget, hfWf, hseqWf⟩ := hwf
        have hb' := hctx.lftLe hb
        rw [BC.endLifetime_free_eq_self hnone.1,
          BC.endLifetime_free_eq_self hnone.2.1] at hb'
        refine ⟨hb', ?_,
          subtypeSequence.endLifetimesCtx hD hctx hΑ hfuture hfWf hf (List.Forall₂.of_get hn hseq),
          ih hH (hΑvalid _) (htoValid hvalid.2.2.1 hcWf hH) hnone.2.2 hvalid.2.2.2.1,
          Forgettable.endLifetimesTerminal hD hΑempty hcWf.bcWellFormed ((hcWf).weak hD) hnone.2.2 hforget hc
            hvalid.2.2.2.1 hH,
          hf.wf_fwd hD hfWf,
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hn hseq) hseqWf⟩
        intro hv
        have hd := hctx.lftDead (hh hv)
        rwa [BC.endLifetime_free_eq_self hnone.2.1] at hd
    | @cyclicResBorrow _ _ _ _ β₀ _ _ _ _ _ _ _ _ _ hs ht hp hn hseq hf₀ hf =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hb, hcov, hcomp, hpin, hpromise, hfWf, hpWf, hseqWf⟩ := hwf
        have hb' := hctx.lftLe hb
        rw [BC.endLifetime_eq_self' hnone.2,
          BC.endLifetime_free_eq_self hnone.1] at hb'
        have hAimg : Α.image (BC.LftCtx.endLft (Γ.kill Alpha)) = Α := by
          rw [Finset.image_congr (g := id) (fun b hb => hΑ b hb), Finset.image_id]
        have hidx : ∀ x ∈ BC.LftSet.filterLe (Γ.kill Alpha) (some β₀) Α,
            ¬ BC.LftDead (Γ.kill Alpha) x →
            x ∈ BC.LftSet.filterLe (Γ.endLifetimes Alpha) (some β₀) Α := by
          intro x hx hnd
          have himg : x ∈ (BC.LftSet.filterLe (Γ.kill Alpha) (some β₀) Α).image
              (BC.LftCtx.endLft (Γ.kill Alpha)) :=
            Finset.mem_image.mpr ⟨x, hx, hΑfilter _ _ x hx⟩
          rcases hctx.filterLe x himg with hmem | hdead
          · rwa [BC.endLifetime_free_eq_self hnone.1, hAimg] at hmem
          · exact absurd (BC.Ctx.Le.lftDead BC.Ctx.Le.endLifetimes_killSet hdead) hnd
        exact ⟨hb', CyclicCover.endLifetimes hctx
            (fun _ hd => BC.Ctx.Le.lftDead BC.Ctx.Le.endLifetimes_killSet hd)
            (hΑfilter _ _) hidx hcov,
          hcomp.endLifetimesRec hD hfWf.toL hf (latestFuture.endLifetimes hp hn hseq),
          subtypeEndWF hD hctx hpin hfWf hf hf₀,
          subtypeSequence.endLifetimesCtx hD hctx (hΑfilter _ _) hpromise hpWf hp (List.Forall₂.of_get hn hseq),
          hf.wf_fwd hD hfWf, hp.wf_fwd hD hpWf,
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hn hseq) hseqWf⟩
    | activatedResLoan hs ht hp hc hf hi ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hd, hm, hw, htype⟩ := hwf
        have hd' := hctx.lftDead hd
        rw [BC.endLifetime_eq_self' hnone.1] at hd'
        have hmend := BC.Ty.EndLifetimes.resLoan rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hc hf
        exact ⟨hd', hmend.wf_fwd hD hm, ih hH hΑ hw hnone.2.2 hvalid.2.2.1,
          HasType.endLifetimesCtx hD hctx hΑ htype hw.bcWellFormed hnone.2.2 hi
            (.mutLoan_valid hnone.2.1 hf)⟩
    | activatedResBorrow hs ht hp hf hi ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hm, hw, htype⟩ := hwf
        have hmend := BC.Ty.EndLifetimes.resBorrow rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hf
        exact ⟨hmend.wf_fwd hD hm, ih hH hΑ hw hnone.2.2 hvalid.2.2.1,
          HasType.endLifetimesCtx hD hctx hΑ htype hw.bcWellFormed hnone.2.2 hi
            (.mutBorrow_valid hnone.2.1 hf hp)⟩
    | lit hsource htarget =>
        subst_vars
        trivial
    | @fnPtr v₀ v₁ f τs τs' τ_fn τ'_fn τ_fn_0 τ'_fn_0 hsource htarget hlen hτs hτ hτ₀ =>
        subst_vars
        have hτs' : τs' = τs.map (BC.Ty.endDeadLifetimes (Γ.kill Alpha)) := by
          apply List.ext_getElem (by simp [hlen])
          intro j h₁ h₂
          simp only [List.getElem_map]
          exact hτs j (by omega)
        subst hτs'
        exact Value.WellFormed.fnPtr_endLifetimes hD hwf hτ hτ₀
    | var hsource htarget hinner ih =>
        rename_i source target vInner vInner' name
        subst_vars
        obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget, hcopy⟩ := hwf
        have hfrozen' : vInner'.Frozen (Γ.kill Alpha) :=
          Value.Frozen.endLifetimes
            (fun _ hmem => (Γ.kill Alpha).frozenLive hmem)
            hinner hfrozen
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hwfInner' :=
          ih hH hΑ hwfInner hnone hvalid
        have htype' : HasType D Δ (Γ.endLifetimes Alpha) Α vInner' τ := by
          /- The type of a type variable has frozen, hence live, lifetimes, so it is its
             own ending. -/
          have hnoneτ : τ.NoLifetimeFor (Γ.kill Alpha) :=
            BC.Ty.ValidLifetimes.noLifetimeFor_of_closed τ
              (BC.Ty.allLive_of_lifetimes τ (fun α hα =>
                (Γ.kill Alpha).frozenLive
                  (BC.Ty.AllFrozen.lifetimes_frozen (htyFrozen hlookup) α hα)))
              (BC.Ty.WellFormed.closed τ hwfτ)
          exact HasType.endLifetimesCtx hD hctx hΑ htype hwfInner.bcWellFormed hnone hinner
            (BC.Ty.EndLifetimes.refl_of_noLifetime hD hnoneτ hwfτ)
        exact ⟨τ, hlookup, hwfInner', htype',
          hfrozen'.mono (fun α hmem => by
            change α ∈ (Γ.kill Alpha).frozen at hmem
            change α ∈ (Γ.kill Alpha).frozen
            exact hmem), hwfτ,
          /- The clause's forgettability index is the fixed `∅`, while the
             ambient well-formedness index is `Α`; the structural transport is
             what keeps the two apart. -/
          fun hconstraint =>
            Forgettable.endLifetimesStructural hD hinner hctx
              (fun η hη => ⟨hH η hη, hH η hη⟩) (hforget hconstraint) hnone hwfInner.bcWellFormed ((hwfInner).weak hD) hvalid hΑempty,
          hcopy⟩
    | tuple hsource htarget hlen hcomponents ih =>
        rename_i vs vs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact Values.WellFormed.of_get (fun i hiTarget => by
          have hiSource : i < vs.length := by omega
          exact ih i hiSource
            (fun η hη => hH η (Values.mem_hidden_of_getElem hiSource hη)) hΑ
            (Values.WellFormed.get hwf i hiSource)
            (Values.noLifetimeFor_get hnone i hiSource)
            (Values.AllValidLifetimes.get hvalid i hiSource))
    | mutLoan hsource htarget hf hlen hs =>
        rename_i vis ℓ α₀ α τ_f τ'_f τs τs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hle :=
          hctx.lftLe hwf.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              (some α₀) (some α) := by
          simpa [BC.endLifetime_free_eq_self hnone.1,
            BC.endLifetime_free_eq_self hnone.2] using hle
        have hαLive : BC.LftValid (Γ.kill Alpha) (some α) := (BC.LftValid_some.mpr hnone.2)
        /- The loan's runtime fields are already target-valid, so a hidden loan's dead
           current lifetime is carried over unchanged by the ending step. -/
        have hhidden : vis = false →
            BC.LftDead (Γ.endLifetimes Alpha) (some α) := by
          intro hvis
          have hdead := hctx.lftDead (hwf.2.1 hvis)
          rwa [BorrowCheck.BC.LftCtx.endLft_eq_self hαLive] at hdead
        exact ⟨hle', hhidden,
          subtypeSequence.endLifetimesCtx hD
            hctx hΑ hwf.2.2.1 hwf.2.2.2.1 hf
            (List.Forall₂.of_get hlen hs),
          hf.wf_fwd hD hwf.2.2.2.1,
          BCValues.wellFormed_endLifetimes hD
            (List.Forall₂.of_get hlen hs) hwf.2.2.2.2⟩
    | mutBorrow hsource htarget hpin hp hcurrent ih =>
        rename_i current current' ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hle :=
          hctx.lftLe hwf.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              α (some α₀) := by
          have hα₀ : BC.LftValid (Γ.kill Alpha) (some α₀) := (BC.LftValid_some.mpr hnone.1)
          rw [BC.endLifetime_eq_self' hnone.2.1,
            BorrowCheck.BC.LftCtx.endLft_eq_self hα₀] at hle
          exact hle
        have hcurrentWf :=
          ih hH (hΑfilter _ _) hwf.2.2.2.1 hnone.2.2 hvalid.2.2.2.2
        exact ⟨hle',
          hwf.2.1.endLifetimes hD (hwf.2.2.2.1.weak hD).toBCWF hcurrent hp,
          subtypeEndWF hD hctx hwf.2.2.1 hwf.2.2.2.2 hp hpin,
          hcurrentWf,
          hp.wf_fwd hD hwf.2.2.2.2⟩
    | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc =>
            rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.2.1
            have hdead' :
                BC.LftDead (Γ.endLifetimes Alpha) α := by
              simpa [BC.endLifetime_ofOpt_eq_self hnone] using hdead
            exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.1.toL hp hc, hdead',
              hp.wf_fwd hD hwf.2.2.1,
              hc.wf_fwd hD hwf.2.2.2.1,
              subtypeEndWF hD hctx hwf.2.2.2.2.1 hwf.2.2.1 hp hp₀,
              sharedEndWF hD hctx hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2.1 hc₀ hc,
              hc₀.wf_fwd hD hwf.2.2.2.2.2.2.1, trivial⟩
    | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hcurrent ih =>
            rename_i current current' α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hwi⟩ := hwf
            have hdead := hctx.lftDead h₂
            have hdead' :
                BC.LftDead (Γ.endLifetimes Alpha) α := by
              simpa [BC.endLifetime_ofOpt_eq_self hnone.1] using hdead
            have hcpc' := h₁.endLifetimesRec hD h₃.toL hp hc
            have hwp' := hp.wf_fwd hD h₃
            have hwc' := hc.wf_fwd hD h₄
            have hcurrentWf := ih hH hΑ hwi hnone.2 hvalid.2.2.2.2.2
            have hforget :=
              Forgettable.endLifetimesTerminal hD
                (v := current) (v' := current')
                hΑ hwi.bcWellFormed (hwi.weak hD) hnone.2
                hf hcurrent hvalid.2.2.2.2.2 hH
            have hwmb :
                BC.Ty.WellFormed D Δ.toBC (BC.Ty.mutBorrow α τ'_p τ'_c) :=
              BC.Ty.WellFormed.mutBorrow_iff.mpr
                ⟨hcpc', hwp', hwc', BC.LftVar.closedIn_bind_free _ _⟩
            have hshape :
                current'.toBC.shape = (BC.Ty.mutBorrow α τ'_p τ'_c).shape :=
              (hcurrent.toBC hnone.2).shape.trans
                ((CompatType.toBC_shape hct).trans
                  (BC.Ty.EndLifetimes.mutBorrow_valid hnone.1 hp hc).shape.symm)
            have hcompat : CompatType D current' (BC.Ty.mutBorrow α τ'_p τ'_c) :=
              BC.Compat.ofShapeRec hcurrentWf.toBC hwmb.toL (hcurrentWf.weak hD).toBC_closed
                hwmb.closed hshape
            exact ⟨hcpc', hdead', hwp', hwc',
              subtypeEndWF hD hctx h₅ h₃ hp hp₀,
              sharedEndWF hD hctx h₆ h₇ hc₀ hc,
              hc₀.wf_fwd hD h₇, hforget, hcompat, hcurrentWf⟩
    | cyclicMutLoan hsource htarget hf hlen hs =>
        rename_i vis ℓ Α_c α τ_f τ'_f τs τs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        /- A cyclic loan has no initial lifetime; only the hidden-loan side
           condition on its (optional) current lifetime has to be carried. -/
        have hhidden : vis = false →
            BC.LftDead (Γ.endLifetimes Alpha) α := by
          intro hvis
          have hdead := hctx.lftDead (hwf.1 hvis)
          rwa [BC.endLifetime_eq_self' hnone] at hdead
        exact ⟨hhidden,
          CyclicCover.endLifetimes hctx
            (fun _ hd => BC.Ctx.Le.lftDead BC.Ctx.Le.endLifetimes_killSet hd)
            hΑ (fun x hx _ => hx) hwf.2.1,
          subtypeSequence.endLifetimesCtx hD
            hctx hΑ hwf.2.2.1 hwf.2.2.2.1 hf
            (List.Forall₂.of_get hlen hs),
          hf.wf_fwd hD hwf.2.2.2.1,
          BCValues.wellFormed_endLifetimes hD
            (List.Forall₂.of_get hlen hs) hwf.2.2.2.2⟩
    | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent ih =>
        rename_i current current' ℓ Α_c β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hdead :=
          hctx.lftDead hwf.2.1
        have hdead' :
            BC.LftDead (Γ.endLifetimes Alpha) β := by
          simpa [BC.endLifetime_ofOpt_eq_self hnone.1] using hdead
        have hcurrentWf :=
          ih hH (hΑvalid _) (htoValid hvalid.2.1 hwf.2.2.2.1 hH) hnone.2 hvalid.2.2.2.2.2.2
        /- A cyclic mutable borrow is a dead borrow whose retained value is
           typed at `τ_c`, so the typing is transported along `hc`. -/
        have htype :=
          HasType.endLifetimesCtx hD hctx hΑempty hwf.2.2.1
            hwf.2.2.2.1.bcWellFormed hnone.2 hcurrent hc
        exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.2.2.1.toL hp hc, hdead',
          htype, hcurrentWf,
          hp.wf_fwd hD hwf.2.2.2.2.1,
          hc.wf_fwd hD hwf.2.2.2.2.2.1,
          subtypeEndWF hD hctx hwf.2.2.2.2.2.2.1 hwf.2.2.2.2.1 hp hp₀,
          sharedEndWF hD hctx hwf.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2 hc₀ hc,
          hc₀.wf_fwd hD hwf.2.2.2.2.2.2.2.2⟩
    | pinnedMutBorrow hsource htarget hp₀ hp hc hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hcurrentWf := ih hH (hΑfilter _ _) hwf.2.2.2.1 hnone.2.2 hvalid.2.2.2.2.2
        have htype :=
          HasType.endLifetimesCtx hD hctx hΑempty hwf.2.2.1
            hwf.2.2.2.1.bcWellFormed hnone.2.2 hcurrent hc
        exact ⟨subtypeEndWF hD hctx hwf.1 hwf.2.2.2.2.1 hp hp₀,
          hwf.2.1.endLifetimesRec hD hwf.2.2.2.2.1.toL hp hc,
          htype, hcurrentWf,
          hp.wf_fwd hD hwf.2.2.2.2.1,
          hc.wf_fwd hD hwf.2.2.2.2.2.1,
          by simpa [BC.endLifetime_ofOpt_eq_self hnone.2.1] using hctx.lftDead hwf.2.2.2.2.2.2⟩
    | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
        rename_i current current' α₀ α τ_f τ'_f τs τs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hcurrentWf :=
          ih hH hΑ hwf.1 hnone.2.2 hvalid.2.2.1
        have hle :=
          hctx.lftLe hwf.2.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              (some α₀) (some α) := by
          simpa [BC.endLifetime_free_eq_self hnone.1,
            BC.endLifetime_free_eq_self hnone.2.1] using hle
        have htype :=
          hwf.2.2.1.endLifetimesCtx hD
            (hctx.kill (some α₀)) hΑ
            hwf.1.bcWellFormed
            hnone.2.2 hcurrent hf
        have htype' :
            HasType D Δ ((Γ.endLifetimes Alpha).killOpt (some α₀)) Α
              current' τ'_f := by
          simpa [BC.endLifetime_free_eq_self hnone.1] using htype
        have hforget :=
          Forgettable.endLifetimesTerminal hD
            hΑ
            hwf.1.bcWellFormed ((hwf.1).weak hD) hnone.2.2
            (hwf.2.2.2.2.1.change_alpha_inside) hcurrent hvalid.2.2.1 hH
        exact ⟨hcurrentWf, hle', htype',
          subtypeSequence.endLifetimesCtx hD
            hctx hΑ hwf.2.2.2.1 hwf.2.2.2.2.2.1 hf (List.Forall₂.of_get hlen hs),
          hforget.change_alpha_inside,
          hf.wf_fwd hD hwf.2.2.2.2.2.1,
          BCValues.wellFormed_endLifetimes hD
            (List.Forall₂.of_get hlen hs) hwf.2.2.2.2.2.2⟩
    | fakeMutLoan hsource htarget hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hH hΑ hwf hnone.2 hvalid.2
    | shrLoan hsource htarget hcurrent ih =>
        rename_i v₀ v'₀ vis ℓ α
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        /- The only rule that *moves* the well-formedness index: a visible
           shared loan grows it by the loan's own lifetime, which the ending map
           fixes because the runtime lifetime is already target-valid. -/
        have hαSelf : BC.LftCtx.endLft (Γ.kill Alpha) α = α :=
          BC.endLifetime_ofOpt_eq_self hnone.1
        have hαSelf' := BC.endLifetime_eq_self' hnone.1
        cases vis with
        | true =>
            refine ⟨fun hvis => absurd hvis (by simp), ?_⟩
            have hΑ' : ∀ β ∈ insert α Α,
                BC.LftCtx.endLft (Γ.kill Alpha) β = β := by
              intro β hβ
              rcases Finset.mem_insert.mp hβ with rfl | hβ
              · exact hαSelf
              · exact hΑ β hβ
            exact ih hH hΑ' hwf.2 hnone.2 hvalid.2
        | false =>
            refine ⟨fun _ => ?_, ?_⟩
            · rcases hwf.1 rfl with ⟨hallow, hdead⟩ | ⟨γ, hγ, hle, hlive⟩
              · refine Or.inl ⟨hallow, ?_⟩
                have hd := hctx.lftDead hdead
                rwa [hαSelf'] at hd
              · refine Or.inr ⟨γ, hγ, ?_, ?_⟩
                · have hl := hctx.lftLe hle
                  rwa [hαSelf', hΑ γ hγ] at hl
                · exact fun hdead' =>
                    hlive (BC.Ctx.Le.lftDead
                      BC.Ctx.Le.endLifetimes_killSet hdead')
            · exact ih hH hΑ hwf.2 hnone.2 hvalid.2
    | shrBorrow hsource htarget h₀ hτ =>
        rename_i ℓ α₀ α τ₀ τ'₀ τ τ'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hle :=
          hctx.lftLe hwf.1
        have hle' :
            BC.LftLe (Γ.endLifetimes Alpha)
              α (some α₀) := by
          have hα₀ : BC.LftValid (Γ.kill Alpha) (some α₀) := (BC.LftValid_some.mpr hnone.1)
          rw [BC.endLifetime_eq_self' hnone.2,
            BorrowCheck.BC.LftCtx.endLft_eq_self hα₀] at hle
          exact hle
        exact ⟨hle',
          sharedEndWF hD hctx hwf.2.1 hwf.2.2.1 h₀ hτ,
          h₀.wf_fwd hD hwf.2.2.1,
          hτ.wf_fwd hD hwf.2.2.2⟩
    | deadShrBorrowNone hsource htarget hτ₀ hτ =>
            rename_i α τ₀ τ'₀ τ τ'
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.1
            refine ⟨?_, hτ.wf_fwd hD hwf.2.1,
              sharedEndWF hD hctx hwf.2.2.1 hwf.2.2.2.1 hτ₀ hτ,
              hτ₀.wf_fwd hD hwf.2.2.2.1, trivial⟩
            simpa [BC.endLifetime_ofOpt_eq_self hnone] using hdead
    | deadShrBorrowSome hsource htarget hτ₀ hτ hcurrent ih =>
            rename_i current current' α τ₀ τ'₀ τ τ'
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hwi⟩ := hwf
            have hdead := hctx.lftDead h₁
            have hdead' :
                BC.LftDead (Γ.endLifetimes Alpha) α := by
              simpa [BC.endLifetime_ofOpt_eq_self hnone.1] using hdead
            have hwτ' := hτ.wf_fwd hD h₂
            have hcurrentWf := ih hH hΑ hwi hnone.2 hvalid.2.2.2
            have hforget :=
              Forgettable.endLifetimesTerminal hD
                (v := current) (v' := current')
                hΑ hwi.bcWellFormed (hwi.weak hD) hnone.2
                hf hcurrent hvalid.2.2.2 hH
            have hwsb :
                BC.Ty.WellFormed D Δ.toBC (BC.Ty.shrBorrow α τ') :=
              BC.Ty.WellFormed.shrBorrow_iff.mpr
                ⟨hwτ', BC.LftVar.closedIn_bind_free _ _⟩
            have hshape :
                current'.toBC.shape = (BC.Ty.shrBorrow α τ').shape :=
              (hcurrent.toBC hnone.2).shape.trans
                ((CompatType.toBC_shape hct).trans
                  (BC.Ty.EndLifetimes.shrBorrow_valid hnone.1 hτ).shape.symm)
            have hcompat : CompatType D current' (BC.Ty.shrBorrow α τ') :=
              BC.Compat.ofShapeRec hcurrentWf.toBC hwsb.toL (hcurrentWf.weak hD).toBC_closed
                hwsb.closed hshape
            exact ⟨hdead', hwτ', sharedEndWF hD hctx h₃ h₄ hτ₀ hτ,
              hτ₀.wf_fwd hD h₄, hforget, hcompat, hcurrentWf⟩
    | box hsource htarget hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hH hΑ hwf hnone hvalid
    | botNone hsource htarget hcompatτ =>
        subst_vars
        exact hcompatτ.wf_fwd hD hwf
    | botSome hsource htarget hcurrent hcompatτ ih =>
        rename_i current current' τ τ'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hcurrentWf :=
          ih hH hΑ hwf.2.2.1 hnone hvalid
        have hforget :=
          Forgettable.endLifetimesTerminal hD
            (v := current) (v' := current')
            hΑ hwf.2.2.1.bcWellFormed ((hwf.2.2.1).weak hD) hnone
            hwf.1 hcurrent hvalid hH
        have hshape :
            current'.toBC.shape = τ'.shape := by
          have hsourceShape :=
            CompatType.toBC_shape hwf.2.1
          have hendBC := hcurrent.toBC hnone
          exact hendBC.shape.trans
            (hsourceShape.trans hcompatτ.toShape)
        have hwfτ' : BC.Ty.WellFormed D Δ.toBC τ' := hcompatτ.wf_fwd hD hwf.2.2.2
        have hcompat : CompatType D current' τ' :=
          BC.Compat.ofShapeRec hcurrentWf.toBC hwfτ'.toL (hcurrentWf.weak hD).toBC_closed
            hwfτ'.closed hshape
        exact ⟨hforget, hcompat, hcurrentWf, hwfτ'⟩

    | @adt v v' T nn αs αs' θ₀ θ'₀ τs ρs υs υs' ηs ζ ζ' φ
        hsource htarget hlenα hαs hlenτ hends hθ hlenυ hendυ hζ ih =>
        /- `End-Adt` preserves arities and transports declared field types:
           instantiating the declared fields commutes with ending. -/
        subst_vars
        obtain ⟨T_d, hd, hshape, hα, hlenτs, hnnlt, -, hnc, hclause⟩ := hwf
        simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hclause
        have hhdr : BC.Ty.EndLifetimes D (Γ.kill Alpha) (.adt T (αs.map BC.LftVar.ofOpt) τs)
            (.adt T (αs'.map BC.LftVar.ofOpt) ρs) :=
          BC.Ty.EndLifetimes.adt rfl rfl hlenα hαs hlenτ hends
        obtain ⟨hlenυf, hcompat, hhas, hwfυs, hwfArgs⟩ := hclause
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hαs' : αs' = BC.endLftArgs (Γ.kill Alpha) αs := by
          rw [BC.endLftArgs_eq_map]
          apply List.ext_getElem (by simp [hlenα])
          intro i h₁ h₂
          simp only [List.getElem_map]
          exact hαs i (by simpa using h₂)
        subst hαs'
        have hargsρ : ∀ σ ∈ ρs, BC.Ty.WellFormed D Δ.toBC σ :=
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hlenτ hends) hwfArgs
        -- the pinned initial header is ended with the current one (EndValue-Adt)
        have hθEnd : ∀ lfts θ, some (BC.endLftArgs (Γ.kill Alpha) αs, θ'₀) = some (lfts, θ) →
            lfts.length = T_d.lifetimes.length ∧
            (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
              θ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
              αs₀.length = T_d.lifetimes.length ∧ τs₀.length = T_d.typeVars.length) ∧
            θ.WellFormed D Δ.toBC ∧
            BC.SharedSubtype D Δ.toBC (Γ.endLifetimes Alpha) θ (.adt T (lfts.map BC.LftVar.ofOpt) ρs) := by
          intro lfts θ he
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hl, ⟨a₀, t₀, rfl, hla, hlt⟩, hwθ, hsub⟩ := hα αs _ rfl
          obtain ⟨te, rfl, hlente, -⟩ := BC.Ty.EndLifetimes.adt_inv hθ
          have hwfh := adtHeader_wellFormed hd hl hlenτs hwfArgs
          refine ⟨by simpa only [BC.endLftArgs_eq_map, List.length_map] using hl,
            ⟨BC.endLftArgs (Γ.kill Alpha) a₀, te, rfl,
              by simpa only [BC.endLftArgs_eq_map, List.length_map] using hla, by omega⟩,
            hθ.wf_fwd hD hwθ, ?_⟩
          exact hsub.endLifetimesSan hD hctx hwθ.toL
            (by rw [BC.Ty.sanitize_of_LC _ [] hwθ.closed]; exact hθ)
            (by rw [BC.Ty.sanitize_of_LC _ [] hwfh.closed]; exact hhdr) hwθ.closed hwfh.closed
        have hfieldsWf :
            Values.WellFormed D Δ (Γ.endLifetimes Alpha) Α υs' allowDead :=
          Values.WellFormed.of_get fun k hk => by
            have hk' : k < υs.length := by omega
            exact ih k hk'
              (fun η hη => hH η (List.mem_append_right _
                (Values.mem_hidden_of_getElem hk' hη))) hΑ (Values.WellFormed.get hwfυs k hk')
              (hnone υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.2.2.2.2 k hk')
        by_cases hfold : ηs = [] ∧ ζ = none
        · obtain ⟨rfl, rfl⟩ := hfold
          have hζ' : (Γ.kill Alpha).endLft none = none := by
            simp [BC.LftCtx.endLft]
          rw [hζ']
          simp only [List.map_nil, BC.LftCtx.killOpt] at hlenυf hcompat hhas
          refine ⟨T_d, hd, by simp, hθEnd, by omega, hnnlt, by simp, fun _ => hnc rfl, ?_⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
              List.map_nil, BC.LftCtx.killOpt]
            have hok : BC.SubstWfOk D T_d Δ.toBC τs ρs :=
              { decls := hD
                len := hlenτs.symm
                len' := by omega
                args := fun t h => (hwfArgs t h).toL
                args' := fun t h => (hargsρ t h).toL
                shape := by
                  refine List.ext_getElem (by simpa using hlenτ) ?_
                  intro j hj hj'
                  simpa using (hends j (by simpa using hj)).shape.symm
                closed := fun t h => (hwfArgs t h).closed
                closed' := fun t h => (hargsρ t h).closed }
            obtain ⟨hlenf, hendf⟩ :=
              BC.TypeDecl.fieldTypes_endLifetimes (D := D) (T_d := T_d)
                (n := nn) (αs := αs) (Γ := Γ.kill Alpha)
                (hD.wellFormedCtors hd) hok
                (BC.AnnOk.of_ends hD hlenτs.symm hlenτ
                  (fun j hj => hwfArgs _ (List.getElem_mem hj)) hends)
                hlenτ hends rfl
            have e₀ := BC.TypeDecl.fieldTypesExists_replicate_none T_d nn αs τs 0
            have e₁ := BC.TypeDecl.fieldTypesExists_replicate_none T_d nn
              (BC.endLftArgs (Γ.kill Alpha) αs) ρs 0
            simp only [List.replicate_zero] at e₀ e₁
            simp only [e₀] at hlenυf hcompat hhas
            simp only [e₁]
            refine ⟨by omega, fun k hk hk' => ?_, fun hcons k hk hk' => ?_, hfieldsWf, hargsρ⟩
            · exact CompatType.endLifetimes hD
                (hcompat k (by omega) (by omega))
                ((Values.WellFormed.get hwfυs k (by omega)).weak hD).toBCWF
                (hendυ k (by omega)) (hendf k (by omega))
            · exact HasType.endLifetimesCtx hD hctx hΑ
                (hhas hcons k (by omega) (by omega))
                (Values.WellFormed.get hwfυs k (by omega)).bcWellFormed
                (hnone υs[k] (List.getElem_mem (by omega)))
                (hendυ k (by omega)) (hendf k (by omega))
        · have hηs : BC.endLftArgs (Γ.kill Alpha) (ηs.map some) = ηs.map some := by
            rw [BC.endLftArgs_eq_map, List.map_map]
            refine List.map_congr_left fun η hη => ?_
            have hl := hH η (List.mem_append_left _ hη)
            have hnd : ¬ BC.LftDead (Γ.kill Alpha) (some η) := fun hd => by
              cases hd with
              | dead hdeq hn => cases hdeq; exact hn hl
              | emptyDead hdeq => cases hdeq
            simp only [Function.comp_apply, BC.LftCtx.endLft, hnd, if_false]
          obtain ⟨hlenη, hnodup, hζη⟩ := hnc rfl
          refine ⟨T_d, hd, by simp, ?_, by omega, hnnlt, by simp,
            fun _ => ⟨hlenη, hnodup, fun hz => hζη fun h0 => hz (by
              rw [h0]; simp [BC.LftCtx.endLft, BC.LftDead.emptyDead rfl])⟩, ?_⟩
          · exact hθEnd
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
            have hok : BC.SubstWfOk D T_d Δ.toBC τs ρs :=
              { decls := hD
                len := hlenτs.symm
                len' := by omega
                args := fun t h => (hwfArgs t h).toL
                args' := fun t h => (hargsρ t h).toL
                shape := by
                  refine List.ext_getElem (by simpa using hlenτ) ?_
                  intro j hj hj'
                  simpa using (hends j (by simpa using hj)).shape.symm
                closed := fun t h => (hwfArgs t h).closed
                closed' := fun t h => (hargsρ t h).closed }
            obtain ⟨hlenf, hendf⟩ :=
              BC.TypeDecl.fieldTypesExists_endLifetimes (D := D) (T_d := T_d)
                (n := nn) (αs := αs) (Γ := Γ.kill Alpha) (γs := ηs.map some)
                (hD.wellFormedCtors hd) hok
                (BC.AnnOk.of_ends hD hlenτs.symm hlenτ
                  (fun j hj => hwfArgs _ (List.getElem_mem hj)) hends)
                hlenτ hends rfl
            rw [hηs] at hlenf
            simp only [hηs] at hendf
            refine ⟨by omega, fun k hk hk' => ?_, fun hcons k hk hk' => ?_, hfieldsWf, hargsρ⟩
            · exact CompatType.endLifetimes hD
                (hcompat k (by omega) (by omega))
                ((Values.WellFormed.get hwfυs k (by omega)).weak hD).toBCWF
                (hendυ k (by omega)) (hendf k (by omega))
            · exact HasType.endLifetimesCtx hD (hctx.kill ζ) hΑ
                (hhas hcons k (by omega) (by omega))
                (Values.WellFormed.get hwfυs k (by omega)).bcWellFormed
                (hnone υs[k] (List.getElem_mem (by omega)))
                (hendυ k (by omega)) (hendf k (by omega))
    | @cons v v' T nn τs ρs υs υs'
        hsource htarget hlenτ hcompatτ hlenυ hendυ ih =>
        subst_vars
        obtain ⟨T_d, hd, hshape, hα, hlenArgs, hnnlt, -, -, hclause⟩ := hwf
        simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none] at hclause
        obtain ⟨hlenf, hcompat, -, hwfυs, hwfArgs⟩ := hclause
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hargsρ : ∀ σ ∈ ρs, BC.Ty.WellFormed D Δ.toBC σ := by
          intro σ hσ
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
          have hjSource : j < τs.length := by omega
          exact (hcompatτ j hjSource).wf_fwd hD (hwfArgs _ (List.getElem_mem hjSource))
        have hfieldsWf :
            Values.WellFormed D Δ (Γ.endLifetimes Alpha) Α υs' allowDead :=
          Values.WellFormed.of_get fun k hk => by
            have hk' : k < υs.length := by omega
            exact ih k hk'
              (fun η hη => hH η (List.mem_append_right _
                (Values.mem_hidden_of_getElem hk' hη))) hΑ (Values.WellFormed.get hwfυs k hk')
              (hnone υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.2 k hk')
        have hargsShape : τs.map BC.Ty.shape = ρs.map BC.Ty.shape := by
          refine List.ext_getElem (by simpa using hlenτ) ?_
          intro j hj hj'
          simpa only [List.getElem_map] using
            (hcompatτ j (by simpa using hj)).toShape
        have hwfHeader : BC.Ty.WellFormedL D Δ.toBC
            (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs) :=
          BC.Ty.WellFormedL.adt_iff.mpr
            ⟨⟨T_d, hd, by simp, hlenArgs.symm⟩, (fun x h => (hwfArgs x h).toL)⟩
        have hwfHeader' : BC.Ty.WellFormedL D Δ.toBC
            (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) ρs) :=
          BC.Ty.WellFormedL.adt_iff.mpr
            ⟨⟨T_d, hd, by simp, by omega⟩, fun t h => (hargsρ t h).toL⟩
        refine ⟨T_d, hd, by simp, ?_, by omega, hnnlt, fun _ => ⟨rfl, rfl, rfl⟩,
          fun h => absurd h (by simp), ?_⟩
        · intro lfts θ he
          cases he
        · simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none]
          have hlenFields :
              (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs).length =
              (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) ρs).length := by
            simp only [BC.TypeDecl.fieldTypes, List.length_map]
          refine ⟨by omega, ?_, fun hfalse => absurd hfalse (by simp), hfieldsWf, hargsρ⟩
          · intro k hk hk'
            have hkSource : k < υs.length := by omega
            have hkField :
                k < (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs).length := by
              omega
            have hfieldCompat :=
              BC.TypeDecl.fieldTypes_compatRec hD hd hwfHeader hwfHeader'
                hargsShape (fun t h => (hwfArgs t h).closed) (fun t h => (hargsρ t h).closed)
                k hkField hk'
            have hvalueShape :=
              ((hendυ k hkSource).toBC (hnone _ (List.getElem_mem hkSource))).shape
            exact BC.Compat.ofShapeRec
              (Values.WellFormed.get hfieldsWf k hk).toBC
              (BC.TypeDecl.fieldTypes_wellFormedL hD hd hwfHeader' k hk')
              ((Values.WellFormed.get hfieldsWf k hk).weak hD).toBC_closed
              (BC.TypeDecl.fieldTypes_closed hD hd (fun t h => (hargsρ t h).closed) _
                (List.getElem_mem hk'))
              (hvalueShape.trans ((hcompat k hkSource hkField).toShape.trans hfieldCompat.toShape))
    | @variants v v' T nn τs ρs υs υs' V V' hsource htarget hlenυ hendυ hbc ih =>
        /- `End-Variants` keeps the actual constructor absent from the other variants and the
           arities; the full set is well formed by ending the other variants and re-adding the
           actual constructor at its declared fields; the fields keep their layout. -/
        subst_vars
        obtain ⟨hnoneV, ⟨T_d, hd, hn, hw, hfld⟩, hwfυs⟩ := hwf
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨τs₁, V₁, heq, hlenτ, hτ, -, hnoneIff, -⟩ := BC.Ty.EndLifetimes.variants_inv hbc
        injection heq with _ hρ hV
        subst hρ hV
        have hwT := BC.Ty.WellFormed.variants_set_decl hD
          (hbc.wf_fwd hD (hw.variants_phantom hnoneV)) hd hn
        obtain ⟨hargs, -⟩ := hw.variants_inv
        obtain ⟨hargsρ, -⟩ := hwT.variants_inv
        obtain ⟨-, ⟨T_d', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
        obtain rfl := hd.unique hd'
        have hfieldsWf :
            Values.WellFormed D Δ (Γ.endLifetimes Alpha) Α υs' allowDead :=
          Values.WellFormed.of_get fun k hk => by
            have hk' : k < υs.length := by omega
            exact ih k hk'
              (fun η hη => hH η (Values.mem_hidden_of_getElem hk' hη)) hΑ
              (Values.WellFormed.get hwfυs k hk')
              (hnone υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.1 k hk')
        obtain ⟨hlenf, hcompat⟩ := hfld _ rfl
        refine ⟨(hnoneIff nn).mp hnoneV, ⟨T_d, hd, hn, hwT, fun τf hτf => ?_⟩, hfieldsWf⟩
        subst hτf
        refine ⟨by rw [BC.TypeDecl.length_fieldTypes] at hlenf ⊢; omega, fun k hk hk' => ?_⟩
        have hkSource : k < υs.length := by omega
        have hkField : k < (T_d.fieldTypes nn T_d.emptyLftArgs τs).length := by
          rw [BC.TypeDecl.length_fieldTypes] at hk' ⊢
          exact hk'
        have hfieldCompat := BC.TypeDecl.fieldTypes_compat_of_args hD hd hτlen hlenτ
          (fun t h => (hargs t h).toLayout) (fun t h => (hargsρ t h).toLayout)
          (fun j hj => hτ j hj (by omega)) k hkField hk'
        have hvalueShape :=
          ((hendυ k hkSource).toBC (hnone _ (List.getElem_mem hkSource))).shape
        have hρwf := BC.TypeDecl.fieldTypes_wellFormed_of_args (n := nn)
          (αs := T_d.emptyLftArgs) hD hd (by omega) hargsρ k hk'
        exact BC.Compat.ofShapeRec
          (Values.WellFormed.get hfieldsWf k hk).toBC hρwf.toL
          ((Values.WellFormed.get hfieldsWf k hk).weak hD).toBC_closed hρwf.closed
          (hvalueShape.trans ((hcompat k hkSource hkField).toShape.trans hfieldCompat.toShape))

private theorem Value.EndLifetimes.mutLoan_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.EndLifetimes D Ξ
      (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ σ_f σs,
      v = .mutLoan vis ℓ α₀ α σ_f σs ∧
      σ_f.EndLifetimes D Ξ τ_f ∧
      List.Forall₂ (BC.Ty.EndLifetimes D Ξ)
        σs τs := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht => cases ht
  | var hsource htarget hinner => cases htarget
  | mutLoan hsource htarget hf hlen hs =>
      injection htarget
      subst_vars
      exact ⟨_, _, rfl,
        hf, List.Forall₂.of_get hlen hs⟩
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutBorrow hsource htarget hpin hp hc => cases htarget
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc => cases htarget
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrowNone hsource htarget hτ₀ hτ => cases htarget
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | variants | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resLoan_right_inv {Ξ : BC.LftCtx} {v current : Value}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty}
    (h : v.EndLifetimes D Ξ (.resLoan res ℓ a₀ α p current vis b₀ β f ts)) :
    ∃ p₀ f₀ ts₀ c₀, v = .resLoan res ℓ a₀ α p₀ c₀ vis b₀ β f₀ ts₀ ∧
      p₀.EndLifetimes D Ξ p ∧ f₀.EndLifetimes D Ξ f ∧
      List.Forall₂ (BC.Ty.EndLifetimes D Ξ) ts₀ ts ∧ c₀.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hs ht hp hc hf hn hseq =>
      cases ht
      exact ⟨_, _, _, _, hs, hp, hf, List.Forall₂.of_get hn hseq, hc⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht | pinnedMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht
      | variants hs ht => cases ht

private theorem Value.EndLifetimes.resBorrow_right_inv {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p g f : BC.Ty} {ts : List BC.Ty}
    (h : v.EndLifetimes D Ξ (.resBorrow res_b ℓ a₀ α p ts b₀ β g f)) :
    ∃ p₀ g₀ f₀ ts₀, v = .resBorrow res_b ℓ a₀ α p₀ ts₀ b₀ β g₀ f₀ ∧
      p₀.EndLifetimes D Ξ p ∧ g₀.EndLifetimes D Ξ g ∧ f₀.EndLifetimes D Ξ f ∧
      List.Forall₂ (BC.Ty.EndLifetimes D Ξ) ts₀ ts := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      cases ht
      exact ⟨_, _, _, _, hs, hp, hf₀, hf, List.Forall₂.of_get hn hseq⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht | pinnedMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | resLoan hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht
      | variants hs ht => cases ht

private theorem Value.EndLifetimes.cyclicResLoan_right_inv {Ξ : BC.LftCtx} {v current : Value}
    {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime} {f : BC.Ty} {ts : List BC.Ty}
    (h : v.EndLifetimes D Ξ (.cyclicResLoan vis ℓ Α_c b₀ β f ts current)) :
    ∃ A₀ f₀ ts₀ c₀, v = .cyclicResLoan vis ℓ A₀ b₀ β f₀ ts₀ c₀ ∧
      Α_c = BC.LftSet.validIn Ξ A₀ ∧ f₀.EndLifetimes D Ξ f ∧ List.Forall₂ (BC.Ty.EndLifetimes D
          Ξ) ts₀ ts ∧
      c₀.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | cyclicResLoan hs ht hf hn hseq hc =>
      cases ht
      exact ⟨_, _, _, _, hs, rfl, hf, List.Forall₂.of_get hn hseq, hc⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht | pinnedMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht
      | variants hs ht => cases ht

private theorem Value.EndLifetimes.cyclicResBorrow_right_inv {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {p g f : BC.Ty}
    {ts : List BC.Ty}
    (h : v.EndLifetimes D Ξ (.cyclicResBorrow ℓ Α_c b₀ β g f p ts)) :
    ∃ A₀ p₀ g₀ f₀ ts₀, v = .cyclicResBorrow ℓ A₀ b₀ β g₀ f₀ p₀ ts₀ ∧
      Α_c = BC.LftSet.validIn Ξ A₀ ∧ p₀.EndLifetimes D Ξ p ∧ g₀.EndLifetimes D Ξ g ∧
      f₀.EndLifetimes D Ξ f ∧ List.Forall₂ (BC.Ty.EndLifetimes D Ξ) ts₀ ts := by
  cases h with
  | ifThenElse hs ht => cases ht
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      cases ht
      exact ⟨_, _, _, _, _, hs, rfl, hp, hf₀, hf, List.Forall₂.of_get hn hseq⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht | pinnedMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht
      | variants hs ht => cases ht

theorem Value.EndLifetimes.mutBorrow_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {current : Value}
    (h : v.EndLifetimes D Ξ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)) :
    ∃ σ_p_0 σ_p source,
      v = .mutBorrow ℓ α₀ α σ_p_0 σ_p source ∧
      σ_p_0.EndLifetimes D Ξ τ_p_0 ∧
      σ_p.EndLifetimes D Ξ τ_p ∧
      source.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht => cases ht
  | var hsource htarget hinner => cases htarget
  | mutBorrow hsource htarget hpin hp hc =>
      injection htarget
      subst_vars
      exact ⟨_, _, _, rfl, hpin, hp, hc⟩
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutLoan hsource htarget hf hlen hs => cases htarget
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc => cases htarget
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrowNone hsource htarget hτ₀ hτ => cases htarget
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | variants | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.pinnedMutBorrow_right_inv
    {Ξ : BC.LftCtx} {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {current : Value}
    (h : v.EndLifetimes D Ξ (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current)) :
    ∃ σ_p_0 σ_p σ_c source,
      v = .pinnedMutBorrow ℓ α₀ β_c σ_p_0 σ_p σ_c source ∧
      source.EndLifetimes D Ξ current ∧ σ_p.EndLifetimes D Ξ τ_p := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht => cases ht
  | var hsource htarget hinner => cases htarget
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner =>
      injection htarget
      subst_vars
      exact ⟨_, _, _, _, rfl, hinner, hp⟩
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutLoan hsource htarget hf hlen hs => cases htarget
  | mutBorrow hsource htarget hpin hp hc => cases htarget
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc => cases htarget
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrowNone hsource htarget hτ₀ hτ => cases htarget
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | cons | variants => simp only [reduceCtorEq] at *

/-- A mutable loan ends into a mutable loan with the same fields but its future types. -/
private theorem Value.EndLifetimes.mutLoan_left_inv
    {Ξ : BC.LftCtx} {v' : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : (Value.mutLoan vis ℓ α₀ α τ_f τs).EndLifetimes D Ξ v') :
    ∃ τ'_f τs', v' = .mutLoan vis ℓ α₀ α τ'_f τs' ∧ τ_f.EndLifetimes D Ξ τ'_f := by
  cases h with
  | mutLoan hsource htarget hf =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf⟩
  | _ => simp_all

private theorem Value.EndLifetimes.shrLoan_right_inv
    {Ξ : BC.LftCtx} {v : Value} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {current : Value}
    (h : v.EndLifetimes D Ξ (.shrLoan vis ℓ α current)) :
    ∃ source,
      v = .shrLoan vis ℓ α source ∧
      source.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht => cases ht
  | var hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner =>
      injection htarget
      subst_vars
      exact ⟨_, rfl, hinner⟩
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutLoan hsource htarget hf hlen hs => cases htarget
  | mutBorrow hsource htarget hpin hp hc => cases htarget
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc => cases htarget
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrowNone hsource htarget hτ₀ hτ => cases htarget
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | variants | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.shrBorrow_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (h : v.EndLifetimes D Ξ
      (.shrBorrow ℓ α₀ τ₀ α τ)) :
    ∃ σ₀ σ,
      v = .shrBorrow ℓ α₀ σ₀ α σ ∧
      σ₀.EndLifetimes D Ξ τ₀ ∧
      σ.EndLifetimes D Ξ τ := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht => cases ht
  | var hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ =>
      injection htarget
      subst_vars
      exact ⟨_, _, rfl, h₀, hτ⟩
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutLoan hsource htarget hf hlen hs => cases htarget
  | mutBorrow hsource htarget hpin hp hc => cases htarget
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc => cases htarget
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | deadShrBorrowNone hsource htarget hτ₀ hτ => cases htarget
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | variants | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.EndLifetimes D Ξ
      (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ A₀ σ_f σs,
      v = .cyclicMutLoan vis ℓ A₀ α σ_f σs ∧ Α_c = BC.LftSet.validIn Ξ A₀ ∧
      σ_f.EndLifetimes D Ξ τ_f ∧
      List.Forall₂ (BC.Ty.EndLifetimes D Ξ)
        σs τs := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht => cases ht
  | var hsource htarget hinner => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs =>
      injection htarget
      subst_vars
      exact ⟨_, _, _, rfl, rfl, hf, List.Forall₂.of_get hlen hs⟩
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutLoan hsource htarget hf hlen hs => cases htarget
  | mutBorrow hsource htarget hpin hp hc => cases htarget
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc => cases htarget
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | pinnedMutBorrow hsource htarget hp₀ hp hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrowNone hsource htarget hτ₀ hτ => cases htarget
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | variants | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {current : Value}
    (h : v.EndLifetimes D Ξ
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current)) :
    ∃ A₀ σ_p_0 σ_p σ_c_0 σ_c source,
      v = .cyclicMutBorrow ℓ A₀ β σ_p_0 σ_p σ_c_0 σ_c source ∧ Α_c = BC.LftSet.validIn Ξ A₀ ∧
      σ_p_0.EndLifetimes D Ξ τ_p_0 ∧
      σ_p.EndLifetimes D Ξ τ_p ∧
      σ_c_0.EndLifetimes D Ξ τ_c_0 ∧
      σ_c.EndLifetimes D Ξ τ_c ∧
      source.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht => cases ht
  | var hsource htarget hinner => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner =>
      injection htarget
      subst_vars
      exact ⟨_, _, _, _, _, _, rfl, rfl, hp₀, hp, hc₀, hc, hinner⟩
  | pinnedMutBorrow hsource htarget => cases htarget
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutLoan hsource htarget hf hlen hs => cases htarget
  | mutBorrow hsource htarget hpin hp hc => cases htarget
  | deadMutBorrowNone hsource htarget hp₀ hp hc₀ hc => cases htarget
  | deadMutBorrowSome hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrowNone hsource htarget hτ₀ hτ => cases htarget
  | deadShrBorrowSome hsource htarget hτ₀ hτ hinner => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | variants | cons =>
      simp only [reduceCtorEq] at *

/-- Ending lifetimes preserves the head constructor of a value, hence its loan
    identifier. -/
private theorem Value.EndLifetimes.loanId_eq
    {Ξ : BC.LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Ξ v') :
    v.loanId = v'.loanId := by
  cases h with
  | ifThenElse hs ht => subst hs; subst ht; rfl
  | resLoan hs ht | resBorrow hs ht | activatedResLoan hs ht | activatedResBorrow hs ht
  | cyclicResLoan hs ht | cyclicResBorrow hs ht | fnPtr hs ht => subst hs; subst ht; rfl
  | lit => subst_vars; rfl
  | var => subst_vars; rfl
  | tuple => subst_vars; rfl
  | adt | variants => subst_vars; rfl
  | cons => subst_vars; rfl
  | mutLoan => subst_vars; rfl
  | mutBorrow => subst_vars; rfl
  | deadMutBorrowNone => subst_vars; rfl
  | deadMutBorrowSome => subst_vars; rfl
  | cyclicMutLoan => subst_vars; rfl
  | cyclicMutBorrow => subst_vars; rfl
  | pinnedMutBorrow => subst_vars; rfl
  | virtualMutLoan => subst_vars; rfl
  | fakeMutLoan => subst_vars; rfl
  | shrLoan => subst_vars; rfl
  | shrBorrow => subst_vars; rfl
  | deadShrBorrowNone => subst_vars; rfl
  | deadShrBorrowSome => subst_vars; rfl
  | box => subst_vars; rfl
  | botNone => subst_vars; rfl
  | botSome => subst_vars; rfl

/-- Ending lifetimes preserves the head constructor of a value, hence its
    mutable-borrow identifier. -/
private theorem Value.EndLifetimes.mutBorrowId_eq
    {Ξ : BC.LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Ξ v') :
    v.mutBorrowId = v'.mutBorrowId := by
  cases h with
  | ifThenElse hs ht => subst hs; subst ht; rfl
  | resLoan hs ht | resBorrow hs ht | activatedResLoan hs ht | activatedResBorrow hs ht
  | cyclicResLoan hs ht | cyclicResBorrow hs ht | fnPtr hs ht => subst hs; subst ht; rfl
  | lit => subst_vars; rfl
  | var => subst_vars; rfl
  | tuple => subst_vars; rfl
  | adt | variants => subst_vars; rfl
  | cons => subst_vars; rfl
  | mutLoan => subst_vars; rfl
  | mutBorrow => subst_vars; rfl
  | deadMutBorrowNone => subst_vars; rfl
  | deadMutBorrowSome => subst_vars; rfl
  | cyclicMutLoan => subst_vars; rfl
  | cyclicMutBorrow => subst_vars; rfl
  | pinnedMutBorrow => subst_vars; rfl
  | virtualMutLoan => subst_vars; rfl
  | fakeMutLoan => subst_vars; rfl
  | shrLoan => subst_vars; rfl
  | shrBorrow => subst_vars; rfl
  | deadShrBorrowNone => subst_vars; rfl
  | deadShrBorrowSome => subst_vars; rfl
  | box => subst_vars; rfl
  | botNone => subst_vars; rfl
  | botSome => subst_vars; rfl

private theorem Value.noLifetimeFor_read
    {Ξ : BC.LftCtx} {v r : Value}
    {P : PathElems}
    (hnone : v.noLifetimeFor Ξ)
    (hread : Read v P r) :
    r.noLifetimeFor Ξ := by
  induction hread with
  | ifThenElse hv hp hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
  | resLoan hv hp hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2.2.2
  | cyclicResLoan hv hp hi ih | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | base hP hv =>
      subst_vars
      exact hnone
  | var hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
  | derefBox hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
  | derefMutBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | pinnedMutBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | cyclicMutBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | virtualMutLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2.2
  | fakeMutLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | bot hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
  | deadMutBorrow hv hP hinner ih | deadShrBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | shrLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone.2
  | @fieldTuple _ _ component values index _ Q
      hv hlookup hP hinner ih =>
      subst hv
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.noLifetimeFor] at hnone
      have hcomponent :=
        Values.noLifetimeFor_get hnone index hi
      rw [hget] at hcomponent
      exact ih hcomponent
  | @fieldAdt _ _ component T n? cons αs τs values _ _ _ index _ Q
      hv hlookup hP hinner ih =>
      subst hv
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.noLifetimeFor] at hnone
      have hcomponent :=
        Values.noLifetimeFor_get hnone index hi
      rw [hget] at hcomponent
      exact ih hcomponent
  | @fieldVariants _ _ component T n? τs values V index _ Q
      hv hlookup hP hinner ih =>
      subst hv
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.noLifetimeFor] at hnone
      have hcomponent :=
        Values.noLifetimeFor_get hnone index hi
      rw [hget] at hcomponent
      exact ih hcomponent

private theorem Env.noLifetimeFor_read
    {Ξ : BC.LftCtx} {Ω : Env}
    (hnone : Ω.noLifetimeFor Ξ)
    {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.noLifetimeFor (Env.hctx Ξ Ω) := by
  cases hread with
  | base hlook hvalue =>
      obtain ⟨p, hp, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      exact Value.noLifetimeFor_read
        (Value.noLifetimeFor.hctx_iff_hctx.mp (hnone p (List.mem_of_getElem? hp))) hvalue

private theorem Env.EndLifetimes.bindingsWf {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω allowDead)
    (hnone : Ω.noLifetimeFor (Γ.kill Alpha))
    (hvalid : Env.AllValidLifetimes Γ₀ Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω')
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hfro : BC.NoOutliveFrozen Γ Alpha) :
    ∀ p ∈ Ω'.bindings,
      p.2.WellFormed D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω') ∅ allowDead := by
  /- The environment is ended in `Env.hctx (kill(Γ, Α)) Ω`, which is `kill(Env.hctx Γ Ω, Α')`
     for the lifetimes `Α'` of `Α` that are not hidden; the value-level transport runs there. -/
  have hkill : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) =
      Env.hctx (Γ.kill Alpha) Ω := Env.hctx_killSet_filter hX hfro
  rw [show Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω from
      id hend.hctx_eq,
    show Env.hctx (Γ.kill Alpha) Ω =
      (Env.hctx Γ Ω).endLifetimes (Alpha.filter (· ∉ Ω.hidden)) from hkill.symm]
  have hDwf := hwf.declsWf
  have hwfb := hwf.bindingsWf
  have htyFrozen : ∀ {name : String} {τ : BC.Ty},
      Δ.types name = some τ →
      τ.AllFrozen ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) := by
    intro name τ hτ
    rw [hkill]
    exact BC.Ty.AllFrozen.mono (Env.frozen_subset_hctx _ _) (hwf.tyVarsWf.frozen hτ)
  simp only [← hkill] at hwfb
  clear hwf
  unfold Env.noLifetimeFor at hnone
  simp only [← hkill] at hnone
  unfold Env.AllValidLifetimes at hvalid
  simp only [Value.AllValidLifetimes.hctx_iff] at hvalid
  replace hend := Env.EndLifetimes.iff_hctx.mp hend
  obtain ⟨-, hend⟩ := hend
  simp only [← hkill] at hend
  have hhidB : ∀ p ∈ Ω.bindings, ∀ η ∈ p.2.hidden,
      η ∈ ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))).live := by
    intro p hp η hη
    rw [hkill]
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hη⟩))
  generalize Ω.bindings = bindings at hwfb hnone hvalid hend hhidB
  generalize Ω'.bindings = bindings' at hend ⊢
  intro p' hp'
  induction hend with
  | nil =>
      simp at hp'
  | @cons p p' ps ps' hhead htail ih =>
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact Value.WellFormed.endLifetimes hDwf
          htyFrozen
          (hhidB p (by simp))
          (fun _ hβ => absurd hβ (by simp))
          (hwfb p (by simp))
          (hnone p (by simp)) (hvalid p (by simp)) hhead.2
      · exact ih
          (fun q hq => hwfb q (by simp [hq]))
          (fun q hq => hnone q (by simp [hq]))
          (fun q hq => hvalid q (by simp [hq]))
          (fun q hq => hhidB q (by simp [hq]))
          hp'

def Capa.NoLifetimeFor
    (Ξ : BC.LftCtx) : Capa → Prop
  | .deref α => BC.LftLive Ξ α
  | _ => True


private theorem BC.Ty.AllFrozen.endLifetimesCtx
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Ty}
    (h : τ.AllFrozen (Γ.kill Alpha)) :
    τ.AllFrozen (Γ.endLifetimes Alpha) := h

private theorem Value.EndLifetimes.symbolic_right_inv
    {Ξ : BC.LftCtx} {v : Value} {s : SymbolicId} {transparent : Bool} {lv : Literal}
    (h : v.EndLifetimes D Ξ (.lit (some (s, transparent)) lv)) :
    v = .lit (some (s, transparent)) lv := by
  cases h with
  | lit hs ht => cases ht; exact hs
  | ifThenElse hs ht | var hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht | pinnedMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht
      | variants hs ht => cases ht

private theorem Value.EndLifetimes.conditional_right_inv
    {Ξ : BC.LftCtx} {v child : Value} {s : SymbolicId} {b : Bool} {pin other : BC.Ty}
    (h : v.EndLifetimes D Ξ (.ifThenElse s b child pin other)) :
    ∃ child₀ pin₀ other₀, v = .ifThenElse s b child₀ pin₀ other₀ ∧
      child₀.EndLifetimes D Ξ child ∧ pin₀.EndLifetimes D Ξ pin ∧
      other₀.EndLifetimes D Ξ other := by
  cases h with
  | ifThenElse hs ht hi hi₀ ho => cases ht; exact ⟨_, _, _, hs, hi, hi₀, ho⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht | pinnedMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht
      | variants hs ht => cases ht


private theorem Env.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω allowDead)
    (hnone : Ω.noLifetimeFor (Γ.kill Alpha))
    (hvalid : Env.AllValidLifetimes Γ₀ Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω')
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hfro : BC.NoOutliveFrozen Γ Alpha) :
    Env.WellFormed D Δ (Γ.endLifetimes Alpha) Ω' allowDead := by
  have hD : D.WellFormed := hwf.declsWf
  have hctxEq : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id hend.hctx_eq
  have hctx := BorrowCheck.BC.EndCtx.refl (Env.hctx (Γ.kill Alpha) Ω)
  have hshared : SharedEndCtx (Env.hctx (Γ.kill Alpha) Ω)
      (Env.hctx (Γ.kill Alpha) Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    ⟨hctx, fun h => h⟩
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hend.bindingsWf hwf hnone hvalid hX hfro
    symbolicAgreement := fun hr hr' => by
      obtain ⟨v₀, hs, hv⟩ := hend.read_right hr
      obtain ⟨v₁, hs', hv'⟩ := hend.read_right hr'
      rw [hv.symbolic_right_inv] at hs
      rw [hv'.symbolic_right_inv] at hs'
      exact hwf.symbolicAgreement hs hs'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨v₀, hs, hv⟩ := hend.read_right hr
      obtain ⟨v₁, hs', hv'⟩ := hend.read_right hr'
      rw [hv.symbolic_right_inv] at hs
      obtain ⟨_, _, _, he, -, -, -⟩ := hv'.conditional_right_inv
      rw [he] at hs'
      exact hwf.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨v₀, hs, hv⟩ := hend.read_right hr
      obtain ⟨v₁, hs', hv'⟩ := hend.read_right hr'
      obtain ⟨_, _, _, he, -, -, -⟩ := hv.conditional_right_inv
      obtain ⟨_, _, _, he', -, -, -⟩ := hv'.conditional_right_inv
      rw [he] at hs
      rw [he'] at hs'
      exact hwf.conditionalAgreement hs hs'
    rlToRbH := by
      simp only [hctxEq]
      intro π res vis ℓ a₀ b₀ b α p f ts current hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨p₀, f₀, ts₀, c₀, rfl, hp, hf, hts, hc⟩ := hm.resLoan_right_inv
      obtain ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hpb, hfb⟩ := hwf.rlToRbH hr₀
      obtain ⟨borrow', hb', hm_b⟩ := hend.read hb
      cases hm_b with
      | ifThenElse hs => cases hs
      | resBorrow hs ht hp_b hn hts_b hf₀ hf_b =>
          cases hs
          subst borrow'
          have hlw := Env.wellFormed_read_at hwf.bindingsWf hr₀
          have hlwv := hvalid.read hr₀
          have hbw := Env.wellFormed_read_at hwf.bindingsWf hb
          have hbwv := hvalid.read hb
          exact ⟨π_b, res_b, a_b, b_b, _, _, _, _, hb',
            subtypeEndWF hwf.declsWf hctx hpb hlw.2.2.2.2.2.2.2.2.2.1 hp hp_b,
            subtypeEndWF hwf.declsWf hctx hfb hbw.2.2.2.2.2.2.2.2.1 hf_b hf⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrowNone hs | deadMutBorrowSome hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | pinnedMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs
      | resLoan hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs
          | variants hs => cases hs
    rbToRlH := by
      simp only [hctxEq]
      intro π res_b ℓ a₀ α b₀ β p g f ts hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨p₀, g₀, f₀, ts₀, rfl, hp, -, hf, hts⟩ := hm.resBorrow_right_inv
      obtain ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hpl, hfl⟩ := hwf.rbToRlH hr₀
      obtain ⟨loan', hl', hm_l⟩ := hend.read hl
      cases hm_l with
      | ifThenElse hs => cases hs
      | resLoan hs ht hp_l hc_l hf_l hn hts_l =>
          cases hs
          subst loan'
          have hlw := Env.wellFormed_read_at hwf.bindingsWf hl
          have hlwv := hvalid.read hl
          have hbw := Env.wellFormed_read_at hwf.bindingsWf hr₀
          have hbwv := hvalid.read hr₀
          exact ⟨π_l, res, vis, a_l, b_l, _, _, _, _, hl',
            subtypeEndWF hwf.declsWf hctx hpl hlw.2.2.2.2.2.2.2.2.2.1 hp_l hp,
            subtypeEndWF hwf.declsWf hctx hfl hbw.2.2.2.2.2.2.2.2.1 hf hf_l⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrowNone hs | deadMutBorrowSome hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | pinnedMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs
      | resBorrow hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs
          | variants hs => cases hs
    crlToCrbH := by
      simp only [hctxEq]
      intro π vis ℓ A b₀ β f ts current hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨A₀, f₀, ts₀, c₀, rfl, rfl, hf, hts, hc⟩ := hm.cyclicResLoan_right_inv
      obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, htype, hfb⟩ := hwf.crlToCrbH hr₀
      obtain ⟨borrow', hb', hm_b⟩ := hend.read hb
      cases hm_b with
      | ifThenElse hs => cases hs
      | cyclicResBorrow hs ht hp hn hts_b hf₀ hf_b =>
          cases hs
          subst borrow'
          have hlw := Env.wellFormed_read_at hwf.bindingsWf hr₀
          have hlwv := hvalid.read hr₀
          have hbw := Env.wellFormed_read_at hwf.bindingsWf hb
          have hbwv := hvalid.read hb
          have hnl := Env.noLifetimeFor_read hnone hr₀
          simp only [Value.noLifetimeFor] at hnl
          exact ⟨π_b, b_b, _, _, _, _, hb',
            htype.endLifetimesCtx hwf.declsWf hctx (fun _ h => by cases h)
              hlw.2.2.2.1.bcWellFormed hnl.2.2 hc hp,
            subtypeEndWF hwf.declsWf hctx hfb hbw.2.2.2.2.2.1 hf_b hf⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrowNone hs | deadMutBorrowSome hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | pinnedMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResLoan hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs
          | variants hs => cases hs
    crbToCrlH := by
      simp only [hctxEq]
      intro π ℓ A b₀ β g f p ts hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨A₀, p₀, g₀, f₀, ts₀, rfl, rfl, hp, -, hf, hts⟩ := hm.cyclicResBorrow_right_inv
      obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, htype, hfl⟩ := hwf.crbToCrlH hr₀
      obtain ⟨loan', hl', hm_l⟩ := hend.read hl
      cases hm_l with
      | ifThenElse hs => cases hs
      | cyclicResLoan hs ht hf_l hn hts_l hc =>
          cases hs
          subst loan'
          have hlw := Env.wellFormed_read_at hwf.bindingsWf hl
          have hlwv := hvalid.read hl
          have hbw := Env.wellFormed_read_at hwf.bindingsWf hr₀
          have hbwv := hvalid.read hr₀
          have hnl := Env.noLifetimeFor_read hnone hl
          simp only [Value.noLifetimeFor] at hnl
          exact ⟨π_l, vis, b_l, _, _, _, hl',
            htype.endLifetimesCtx hwf.declsWf hctx (fun _ h => by cases h)
              hlw.2.2.2.1.bcWellFormed hnl.2.2 hc hp,
            subtypeEndWF hwf.declsWf hctx hfl hbw.2.2.2.2.2.1 hf hf_l⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrowNone hs | deadMutBorrowSome hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | pinnedMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs
          | variants hs => cases hs
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
  }
  · simp only [hctxEq]
    intro π_l vis ℓ α₀ α τ_f τs hloan'
    obtain ⟨loan, hloan, hendLoan⟩ :=
      hend.read_right hloan'
    obtain ⟨σ_f, σs, rfl, hf, hs⟩ :=
      hendLoan.mutLoan_right_inv
    obtain ⟨π_b, β₀, β, σ_p_0, σ_p, current,
        hborrow, hrelated⟩ :=
      hwf.mlToMbH hloan
    rcases hborrow with hborrow | ⟨τ_c, hborrow⟩
    · obtain ⟨borrow', hborrow', hendBorrow⟩ :=
        hend.read hborrow
      cases hendBorrow with
      | mutBorrow hsource htarget hpin hp hcurrent =>
          cases hsource
          subst_vars
          exact ⟨π_b, β₀, β, _, _, _,
            .inl hborrow',
            ⟨hrelated.1,
              subtypeEndWF hwf.declsWf hctx hrelated.2
                (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2 hp hf⟩⟩
      | _ => simp only [reduceCtorEq] at *
    · obtain ⟨borrow', hborrow', hendBorrow⟩ :=
        hend.read hborrow
      cases hendBorrow with
      | pinnedMutBorrow hsource htarget hp₀ hp hc hcurrent =>
          cases hsource
          subst_vars
          exact ⟨π_b, β₀, _, _, _, _,
            .inr ⟨_, hborrow'⟩,
            ⟨hrelated.1,
              subtypeEndWF hwf.declsWf hctx hrelated.2
                (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2.1 hp hf⟩⟩
      | _ => simp only [reduceCtorEq] at *
  · simp only [hctxEq]
    intro π_b ℓ α₀ α τ_p_0 τ_p current hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨σ_p_0, σ_p, source, rfl, -, hp, hcurrent⟩ :=
      hendBorrow.mutBorrow_right_inv
    obtain ⟨π_l, vis, β₀, β, σ_f, σs,
        hloan, hrelated⟩ :=
      hwf.mbToMlH hborrow
    obtain ⟨loan', hloan', hendLoan⟩ :=
      hend.read hloan
    cases hendLoan with
    | mutLoan hsource htarget hf hlen hs =>
        cases hsource
        subst_vars
        have hlv := hvalid.read hloan
        have hbv := hvalid.read hborrow
        exact ⟨π_l, vis, β₀, β, _, _,
          hloan',
          ⟨hrelated.1,
            subtypeEndWF hwf.declsWf hctx hrelated.2
              (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2 hp hf⟩⟩
    | _ => simp only [reduceCtorEq] at *
  · simp only [hctxEq]
    intro π_l vis ℓ A α τ_f τs hloan'
    obtain ⟨loan, hloan, hendLoan⟩ :=
      hend.read_right hloan'
    obtain ⟨A₀, σ_f, σs, rfl, rfl, hf, hs⟩ :=
      hendLoan.cyclicMutLoan_right_inv
    obtain ⟨π_b, β, σ_p_0, σ_p, σ_c_0, σ_c, v_c, hborrow, htype⟩ :=
      hwf.cmlToCmbH hloan
    obtain ⟨borrow', hborrow', hendBorrow⟩ :=
      hend.read hborrow
    cases hendBorrow with
    | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent =>
        cases hsource
        subst_vars
        have hborrowNone :=
          Env.noLifetimeFor_read hnone hborrow
        simp only [Value.noLifetimeFor] at hborrowNone
        refine ⟨π_b, β, _, _, _, _, _, hborrow', ?_⟩
        have hlv := hvalid.read hloan
        exact htype.endLifetimesCtx hwf.declsWf hctx
          (fun _ hβ => absurd hβ (by simp))
          (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.1.bcWellFormed
          hborrowNone.2 hcurrent hf
    | _ => simp only [reduceCtorEq] at *
  · simp only [hctxEq]
    intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c current hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨A₀, σ_p_0, σ_p, σ_c_0, σ_c, source, rfl, rfl, hp₀, hp, hc₀, hc, hcurrent⟩ :=
      hendBorrow.cyclicMutBorrow_right_inv
    obtain ⟨π_l, vis, α, σ_f, σs, hloan, htype⟩ :=
      hwf.cmbToCmlH hborrow
    obtain ⟨loan', hloan', hendLoan⟩ :=
      hend.read hloan
    cases hendLoan with
    | cyclicMutLoan hsource htarget hf hlen hs =>
        cases hsource
        subst_vars
        have hborrowNone :=
          Env.noLifetimeFor_read hnone hborrow
        simp only [Value.noLifetimeFor] at hborrowNone
        refine ⟨π_l, vis, α, _, _, hloan', ?_⟩
        have hlv := hvalid.read hloan
        exact htype.endLifetimesCtx hwf.declsWf hctx
          (fun _ hβ => absurd hβ (by simp))
          (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.1.bcWellFormed
          hborrowNone.2 hcurrent hf
    | _ => simp only [reduceCtorEq] at *
  · intro π π' ℓ v v' hread hread' hloanId hloanId'
    obtain ⟨source, hsource, hendSource⟩ :=
      hend.read_right hread
    obtain ⟨source', hsource', hendSource'⟩ :=
      hend.read_right hread'
    exact hwf.loanUnique hsource hsource'
      (hendSource.loanId_eq.trans hloanId)
      (hendSource'.loanId_eq.trans hloanId')
  · intro π π' ℓ v v' hread hread' hborrowId hborrowId'
    obtain ⟨source, hsource, hendSource⟩ :=
      hend.read_right hread
    obtain ⟨source', hsource', hendSource'⟩ :=
      hend.read_right hread'
    exact hwf.borrowUnique hsource hsource'
      (hendSource.mutBorrowId_eq.trans hborrowId)
      (hendSource'.mutBorrowId_eq.trans hborrowId')
  · simp only [hctxEq]
    intro π_b ℓ α₀ τ₀ α τ hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨σ₀, σ, rfl, h₀, hτ⟩ :=
      hendBorrow.shrBorrow_right_inv
    obtain ⟨π_l, vis_l, β, v_l, hloan, hle, hsub⟩ :=
      hwf.sbToSlH hborrow
    obtain ⟨loan', hloan', hendLoan⟩ :=
      hend.read hloan
    cases hendLoan with
    | shrLoan hsource htarget hv_l =>
        cases hsource
        subst_vars
        have hborrowNone :=
          Env.noLifetimeFor_read hnone hborrow
        have hloanNone :=
          Env.noLifetimeFor_read hnone hloan
        simp only [Value.noLifetimeFor] at hborrowNone hloanNone
        have hle' := hctx.lftLe hle
        have hα₀ : BC.LftValid (Env.hctx (Γ.kill Alpha) Ω) (some α₀) := (BC.LftValid_some.mpr hborrowNone.1)
        rw [BorrowCheck.BC.LftCtx.endLft_eq_self hα₀,
          BC.endLifetime_eq_self' hloanNone.1] at hle'
        have hrootLoan := hloan.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hsub' :=
          hsub.endLifetimesCtxRec hwf.declsWf hshared
            (Env.wellFormed_read_at hwf.bindingsWf hrootLoan).bcWellFormed
            ((Env.wellFormed_read_at hwf.bindingsWf hrootLoan).weak hwf.declsWf)
            (fun η hη => (Env.hctx_live_mem_iff _ _ η).2
              (Or.inr (hrootLoan.hidden_subset η hη)))
            (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.1 hv_l h₀
            (hvalid.read hrootLoan)
            ((Env.wellFormed_read_at hwf.bindingsWf hrootLoan).foldsHidden hwf.declsWf)
        exact ⟨π_l, vis_l, β, _, hloan', hle', hsub'⟩
    | _ => simp only [reduceCtorEq] at *

private theorem Env.AnonDroppable.endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hdrop : Env.AnonDroppable D Δ
      (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hnone : Ω.noLifetimeFor (Γ.kill Alpha))
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω allowDead)
    (hwf' : Env.WellFormed D Δ
      (Γ.endLifetimes Alpha) Ω' allowDead) {Γv : BC.LftCtx}
    (hvalid : Env.AllValidLifetimes Γv Ω) :
    Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω') Ω' := by
  rw [show Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω from
    id hend.hctx_eq]
  have hDwf := hwf'.declsWf
  have hwfb' := hwf'.bindingsWf
  have hwfb : ∀ p ∈ Ω.bindings, p.2.BCWellFormed D Δ ∧ p.2.WeakWellFormed D Δ :=
    fun p hp => ⟨(hwf.bindingsWf p hp).bcWellFormed, (hwf.bindingsWf p hp).weak hDwf⟩
  clear hwf
  clear hwf'
  unfold Env.AnonDroppable at hdrop
  unfold Env.noLifetimeFor at hnone
  replace hend := Env.EndLifetimes.iff_hctx.mp hend
  unfold Env.AllValidLifetimes at hvalid
  simp only [Value.AllValidLifetimes.hctx_iff] at hvalid
  obtain ⟨-, hend⟩ := hend
  intro b' v' hmem hb'
  have hhidB : ∀ p ∈ Ω.bindings, ∀ η ∈ p.2.hidden,
      η ∈ (Env.hctx (Γ.kill Alpha) Ω).live := fun p hp η hη =>
    (Env.hctx_live_mem_iff _ Ω η).mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hη⟩))
  generalize Ω.bindings = bindings at hdrop hnone hwfb hend hvalid hhidB
  generalize Ω'.bindings = bindings' at hend hwfb' hmem
  induction hend with
  | nil =>
      simp at hmem
  | @cons p p' ps ps' hhead htail ih =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b_t, v_t⟩ := p'
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | hmem
      · cases hEq
        have hpAnon : b = .anon := hhead.1.trans hb'
        have hsourceForget :=
          hdrop (b := b) (v := v) (by simp) hpAnon
        have hsourceNone :=
          hnone (b, v) (by simp)
        have htargetWf :=
          hwfb' (b', v') (by simp)
        have hsourceBCWf :=
          hwfb (b, v) (by simp)
        exact Forgettable.endLifetimesStructural hDwf hhead.2
          (BorrowCheck.BC.EndCtx.refl (Env.hctx (Γ.kill Alpha) Ω))
          (fun η hη => ⟨hhidB (b, v) (by simp) η hη, hhidB (b, v) (by simp) η hη⟩)
          hsourceForget hsourceNone hsourceBCWf.1 hsourceBCWf.2
          (hvalid (b, v) (by simp)) (fun _ hβ => absurd hβ (by simp))
      · exact ih
          (fun {b} {v} hmem hb =>
            hdrop (b := b) (v := v)
              (by simp [hmem]) hb)
          (fun q hq => hnone q (by simp [hq]))
          (fun q hq => hwfb q (by simp [hq]))
          (fun q hq => hvalid q (by simp [hq]))
          (fun q hq => hhidB q (by simp [hq]))
          (fun q hq => hwfb' q (by simp [hq]))
          hmem

/-- WF-CYCLE transports across a lifetime-ending step: `Value.EndLifetimes`
    preserves every value's head constructor, so reads of cyclic loans and
    borrows correspond one-for-one at the very same paths. -/
private theorem Env.ClosedCycles.endLifetimes
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Ω'.ClosedCycles := by
  constructor
  · intro π_l vis ℓ A α τ_f τs hloan'
    obtain ⟨loan, hloan, hendLoan⟩ := hend.read_right hloan'
    obtain ⟨A₀, σ_f, σs, rfl, rfl, hf, hs⟩ := hendLoan.cyclicMutLoan_right_inv
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hprefix⟩ := hclosed.1 hloan
    obtain ⟨borrow', hborrow', hendBorrow⟩ := hend.read hborrow
    cases hendBorrow with
    | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent =>
        cases hsource
        subst_vars
        exact ⟨π_b, _, _, _, _, _, _, hborrow', hprefix⟩
    | _ => simp only [reduceCtorEq] at *
  · intro π_b ℓ A b₀ β g f p ts hb'
    obtain ⟨borrow, hb, hm⟩ := hend.read_right hb'
    obtain ⟨A₀, p₀, g₀, f₀, ts₀, rfl, rfl, hp, -, hf, hts⟩ := hm.cyclicResBorrow_right_inv
    obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, hpre⟩ := hclosed.2 hb
    obtain ⟨loan', hl', hm_l⟩ := hend.read hl
    cases hm_l with
    | ifThenElse hs => cases hs
    | cyclicResLoan hs ht hf hn hseq hc =>
        cases hs
        subst loan'
        exact ⟨π_l, vis, b_l, _, _, _, hl', hpre⟩
    | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrowNone hs | deadMutBorrowSome hs
    | cyclicMutLoan hs | cyclicMutBorrow hs | pinnedMutBorrow hs | virtualMutLoan hs
    | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrowNone hs | deadShrBorrowSome hs
    | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
    | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs
        | variants hs => cases hs

private theorem BC.LftCtx.killSet_lifetimes_subset (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    (Γ.kill Alpha).lifetimes ⊆ Γ.lifetimes := by
  intro a ha
  simp only [BorrowCheck.BC.LftCtx.lifetimes, BorrowCheck.BC.LftCtx.kill, Finset.mem_union,
    Finset.mem_filter] at ha ⊢
  rcases ha with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Closing at `β⃗` introduces no lifetime outside the layout annotations. -/
private theorem BC.Ty.not_mem_lifetimes_closeLft_of {βs : List Lifetime} {x : Lifetime}
    (τ : BC.Ty) : x ∉ τ.lifetimes → ∀ k, x ∉ (τ.close βs k).lifetimes := by
  have hlist : ∀ (τs : List BC.Ty), (∀ τ ∈ τs, x ∉ τ.lifetimes →
      ∀ k, x ∉ (τ.close βs k).lifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      ∀ k, x ∉ (τs.map (BC.Ty.close βs k)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih h k hx
    obtain ⟨τ, hτ, hxτ⟩ := (BC.Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀
      (fun h' => h (BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, h'⟩))) k hxτ
  have hl := fun k (a : Option BC.LftVar) (h : x ∉ BC.LftVar.freeLifetimes a) =>
    BC.LftVar.not_mem_freeLifetimes_closeLft_of (k := k) (βs := βs) h
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => intro _ k; simp [BC.Ty.close, BC.Ty.lifetimes]
  | tuple τs ih =>
      intro h k; simp only [BC.Ty.close, BC.Ty.lifetimes] at h ⊢; exact hlist τs ih h k
  | mutBorrow α p c ihp ihc =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨hl k α h.1.1, ihp h.1.2 k⟩, ihc h.2 k⟩
  | shrBorrow α τ ih =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨hl k α h.1, ih h.2 k⟩
  | mutLoan α τ ih =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨hl k α h.1, ih h.2 k⟩
  | shrLoan α τ ih =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨hl k α h.1, ih h.2 k⟩
  | resLoan α p c β' f ihp ihc ihf =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨⟨⟨hl k α h.1.1.1.1, ihp h.1.1.1.2 k⟩, ihc h.1.1.2 k⟩, hl k β' h.1.2⟩,
        ihf h.2 k⟩
  | resBorrow α p β' f ihp ihf =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨⟨hl k α h.1.1.1, ihp h.1.1.2 k⟩, hl k β' h.1.2⟩, ihf h.2 k⟩
  | box τ ih =>
      intro h k; simp only [BC.Ty.close, BC.Ty.lifetimes] at h ⊢; exact ih h k
  | bot τ _ =>
      intro _ k; simp [BC.Ty.close, BC.Ty.lifetimes]
  | adt T αs τs ih =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2 k⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hl k a (fun h' => h.1 ?_) (by simpa [BC.LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [BC.LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs _ ihυ =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes] at h ⊢
      exact hlist υs ihυ h k
  | fnPtr n C τs τ ihs ih =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨⟨BC.LftVarConstraint.not_mem_lifetimes_closeLft_of h.1.1,
        hlist τs ihs h.1.2 (k + 1)⟩, ih h.2 (k + 1)⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h k
      simp only [BC.Ty.close, BC.Ty.lifetimes, Finset.mem_union, not_or] at h ⊢
      exact ⟨ih₀ h.1 k, ih₁ h.2 k⟩
  | variants T τs V _ ihV =>
      intro h k hx
      rw [BC.Ty.close_variants, BC.Ty.mem_lifetimes_variants] at hx
      obtain ⟨υs', hυs', υ', hυ', hx⟩ := hx
      obtain ⟨υs, h₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs h₀ υ hυ (fun h' => h (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, h₀, υ, hυ, h'⟩)) k hx

/-- A lifetime of `close(β⃗, τ'')`, where `τ''` has no lifetime outside those of
    `open(β⃗, τ)`, is a lifetime of `τ`. -/
private theorem BC.Ty.mem_lifetimes_closeBody_of {βs : List Lifetime} {τ τ'' : BC.Ty}
    (h : τ''.lifetimes ⊆ (τ.open (βs.map some)).lifetimes) {x : Lifetime}
    (hx : x ∈ (τ''.close βs).lifetimes) : x ∈ τ.lifetimes := by
  have hβ : x ∉ βs := fun hm => BC.Ty.not_mem_lifetimes_closeLft hm τ'' 0 hx
  have hx'' : x ∈ τ''.lifetimes := by
    by_contra hn
    exact BC.Ty.not_mem_lifetimes_closeLft_of τ'' hn 0 hx
  rcases (BC.Ty.mem_lifetimes_openLft βs τ 0 x).2 (h hx'') with h | h
  · exact h
  · exact absurd h hβ

/-- The ended, closed constraints of a function pointer have no lifetime outside those of its
    constraints `C`. -/
private theorem BC.LftVarConstraint.mem_lifetimes_closeBody_endConstraints
    {Γ : BC.LftCtx} {βs : List Lifetime} {C : List BC.LftVarConstraint} {x : Lifetime}
    (hx : x ∈ BC.LftVarConstraint.lifetimes (BC.LftOptConstraint.close βs
      (BC.endConstraints Γ (BC.LftVarConstraint.openFree (βs.map some) C)))) :
    x ∈ BC.LftVarConstraint.lifetimes C := by
  simp only [BC.LftOptConstraint.close, BC.LftVarConstraint.close] at hx
  have hβ : x ∉ βs := fun hm => BC.LftVarConstraint.not_mem_lifetimes_closeLft hm _ hx
  have hx' : x ∈ BC.LftVarConstraint.lifetimes ((BC.endConstraints Γ
      (BC.LftVarConstraint.openFree (βs.map some) C)).map BC.LftOptConstraint.toVar) := by
    by_contra hn
    exact BC.LftVarConstraint.not_mem_lifetimes_closeLft_of hn hx
  obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hx'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  simp only [BC.endConstraints, BC.LftVarConstraint.openFree, BC.LftVarConstraint.open,
    BC.LftVarConstraint.open, List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨c₀, hc₀, rfl⟩ := he
  have hend : ∀ (a : Option BC.LftVar),
      x ∈ BC.LftVar.freeLifetimes (BC.LftVar.ofOpt (Γ.endLft (BC.LftVar.toFree? a))) →
      x ∈ BC.LftVar.freeLifetimes a := by
    intro a ha
    unfold BC.LftCtx.endLft at ha
    split_ifs at ha
    · simp at ha
    · rcases a with _ | ⟨γ⟩ | ⟨d, i⟩
      · simp [BC.LftVar.toFree?] at ha
      · simpa [BC.LftVar.toFree?] using ha
      · simp [BC.LftVar.toFree?] at ha
  simp only [BC.LftOptConstraint.toVar, BC.LftVarConstraint.toFree] at hm
  rcases hm with hm | hm
  · rcases BC.LftVar.mem_freeLifetimes_openLft (hend _ hm) with h | h
    · exact BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl h⟩
    · exact absurd h hβ
  · rcases BC.LftVar.mem_freeLifetimes_openLft (hend _ hm) with h | h
    · exact BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr h⟩
    · exact absurd h hβ

private theorem BC.LftCtx.mem_freeLifetimes_endLft {Γ : BC.LftCtx} {a : Option Lifetime}
    {x : Lifetime} (h : x ∈ BC.LftVar.freeLifetimes (BC.LftVar.ofOpt (Γ.endLft a))) :
    x ∈ BC.LftVar.freeLifetimes (BC.LftVar.ofOpt a) := by
  unfold BC.LftCtx.endLft at h
  split_ifs at h
  · simp at h
  · exact h

private theorem BC.LftCtx.mem_freeLifetimes_endLft_coe {Γ : BC.LftCtx} {a : Option Lifetime}
    {x : Lifetime} (h : x ∈ BC.LftVar.freeLifetimes (↑(Γ.endLft a) : Option BC.LftVar)) :
    x ∈ BC.LftVar.freeLifetimes (↑a : Option BC.LftVar) := by
  unfold BC.LftCtx.endLft at h
  split_ifs at h
  · simp at h
  · exact h

private theorem BC.Tys.mem_foldl_lifetimes_of_getElem {τs τs' : List BC.Ty}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs'[i].lifetimes ⊆ τs[i].lifetimes) {x : Lifetime}
    (hx : x ∈ τs'.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) :
    x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  obtain ⟨τ', hτ', hxτ⟩ := (BC.Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
    (Finset.notMem_empty x)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
  exact BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τs[i], List.getElem_mem _,
    h i (by omega) hxτ⟩)

/-- Ending a BC type introduces no lifetime outside its layout annotations
    (`lifetimes(τ') ⊆ lifetimes(τ)` when `End_Ξ(τ) = τ'`); the End-FnPtr case goes through
    the opened binder. It keeps the named BC views of an ended environment clear of the hidden
    lifetimes (`hidden_wf`). -/
private theorem BC.Ty.EndLifetimes.lifetimes_subset {Ξ : BC.LftCtx}
    {τ τ' : BC.Ty} (h : BC.Ty.EndLifetimes D Ξ τ τ') :
    τ'.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | lit hτ hτ' | var hτ hτ' | symbolic hτ hτ' =>
      subst hτ hτ'
      exact Finset.Subset.refl _
  | bot hτ hτ' _ =>
      subst hτ hτ'
      simp [BC.Ty.lifetimes]
  | tuple hτ hτ' hlen _ ih =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes] at hx ⊢
      exact BC.Tys.mem_foldl_lifetimes_of_getElem hlen ih hx
  | cons hτ hτ' _ _ hlenυ _ ih =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes] at hx ⊢
      exact BC.Tys.mem_foldl_lifetimes_of_getElem hlenυ ih hx
  | @adt Γ τ τ' T αs αs' τs τs' hτ hτ' hlenα hα hlen _ ih =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · left
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hx ⊢
        obtain ⟨_, ⟨a', ha', rfl⟩, hm⟩ := hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
        have hm' : x ∈ BC.LftVar.freeLifetimes (BC.LftVar.ofOpt αs'[i]) := by
          simpa [BC.LftVar.freeLifetimes] using hm
        rw [hα i (by omega)] at hm'
        have := BC.LftCtx.mem_freeLifetimes_endLft hm'
        exact ⟨_, ⟨αs[i], List.getElem_mem _, rfl⟩, by
          simpa [BC.LftVar.freeLifetimes] using this⟩
      · right
        exact BC.Tys.mem_foldl_lifetimes_of_getElem hlen ih hx
  | mutBorrowDead hτ hτ' _ _ _ ihp ihc =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · simp at hx
      · exact Or.inl (Or.inr (ihp hx))
      · exact Or.inr (ihc hx)
  | mutBorrowLive hτ hτ' _ _ _ ihp ihc =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp hx))
      · exact Or.inr (ihc hx)
  | shrBorrowDead hτ hτ' _ _ ih | mutLoanDead hτ hτ' _ _ ih | shrLoanDead hτ hτ' _ _ ih =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · simp at hx
      · exact Or.inr (ih hx)
  | shrBorrowLive hτ hτ' _ _ ih | mutLoanLive hτ hτ' _ _ ih | shrLoanLive hτ hτ' _ _ ih =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (ih hx)
  | resBorrow hτ hτ' hα hβ _ _ ihp ihf =>
      subst hτ hτ' hα hβ
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (BC.LftCtx.mem_freeLifetimes_endLft_coe hx)))
      · exact Or.inl (Or.inl (Or.inr (ihp hx)))
      · exact Or.inl (Or.inr (BC.LftCtx.mem_freeLifetimes_endLft_coe hx))
      · exact Or.inr (ihf hx)
  | resLoan hτ hτ' hα hβ _ _ _ ihp ihc ihf =>
      subst hτ hτ' hα hβ
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (BC.LftCtx.mem_freeLifetimes_endLft_coe hx))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc hx)))
      · exact Or.inl (Or.inr (BC.LftCtx.mem_freeLifetimes_endLft_coe hx))
      · exact Or.inr (ihf hx)
  | box hτ hτ' _ ih =>
      subst hτ hτ'
      simpa only [BC.Ty.lifetimes] using ih
  | ifThenElse hτ hτ' _ _ ih₀ ih₁ =>
      subst hτ hτ'
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (ih₀ hx)
      · exact Or.inr (ih₁ hx)
  | fnPtr hτ hτ' _ _ hlen hlen' _ hcl _ hcl₀ _ hC ihs ih₀ =>
      subst hτ hτ' hC hcl₀
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (BC.LftVarConstraint.mem_lifetimes_closeBody_endConstraints hx))
      · refine Or.inl (Or.inr ?_)
        obtain ⟨τ', hτ', hxτ⟩ := (BC.Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
          (Finset.notMem_empty x)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
        rw [hcl i (by omega)] at hxτ
        exact BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem (by omega),
          BC.Ty.mem_lifetimes_closeBody_of (ihs i (by omega)) hxτ⟩)
      · exact Or.inr (BC.Ty.mem_lifetimes_closeBody_of ih₀ hx)
  | @variants Γ τ τ' T τs τs' V V' hτ hτ' _ _ _ hnone hlen _ ih =>
      subst hτ hτ'
      intro x hx
      obtain ⟨υs', hυs', υ', hυ', hx⟩ := BC.Ty.mem_lifetimes_variants.mp hx
      obtain ⟨m, hm'⟩ := BC.Variants.exists_lookup_of_mem hυs'
      cases hm : BC.Variants.lookup V m with
      | none => rw [(hnone m).mp hm] at hm'; cases hm'
      | some υs =>
          have hl := hlen m υs υs' ⟨hm, hm'⟩
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ'
          exact BC.Ty.mem_lifetimes_variants.mpr ⟨υs, BC.Variants.lookup_mem hm, υs[k],
            List.getElem_mem _, ih m υs υs' ⟨hm, hm'⟩ k (by omega) hk hx⟩

/-- `hidden_wf_end` becomes `hidden_wf` by ending the environment: the hidden lists are kept,
    the context only loses lifetimes, ending introduces no lifetime in the BC views, and resets
    the dead anchors. -/
private theorem Env.HiddenWfEnd.endLifetimes {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hhid : Ω.hidden.Nodup ∧ Ω.hidden.toFinset ∩ Γ.lifetimes = ∅ ∧
      (∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) ∧
      ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω))
    (hnone : Ω.noLifetimeFor (Γ.kill Alpha))
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.HiddenWf (Γ.endLifetimes Alpha) Ω' := by
  have hh := hend.hidden_eq
  have hsource : ∀ b' v', (b', v') ∈ Ω'.bindings → ∃ v, (b', v) ∈ Ω.bindings ∧
      Value.EndLifetimes D (Env.hctx (Γ.kill Alpha) Ω) v v' := by
    intro b' v' hm
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
    obtain ⟨⟨b, v⟩, hx, hrel⟩ :=
      List.Forall₂.exists_of_getElem?_right (Env.EndLifetimes.iff_hctx.mp hend).2
        (List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩)
    obtain ⟨hb, hv⟩ := hrel
    simp only at hb
    subst hb
    exact ⟨v, List.mem_of_getElem? hx, hv⟩
  refine ⟨hh ▸ hhid.1, ?_, ?_, ?_⟩
  · rw [hh, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
    have hm : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨ha₁, BC.LftCtx.killSet_lifetimes_subset Γ Alpha ha₂⟩
    rw [hhid.2.1] at hm
    simp at hm
  · intro x v' hm
    obtain ⟨v, hv, hendv⟩ := hsource _ _ hm
    rw [hh, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
    have hbc := Value.EndLifetimes.toBC hendv (Value.noLifetimeFor.hctx_iff_hctx.mp (hnone _ hv))
    have hm' : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨ha₁, BC.Ty.EndLifetimes.lifetimes_subset hbc ha₂⟩
    rw [hhid.2.2.1 x v hv] at hm'
    simp at hm'
  · intro b v' hm
    obtain ⟨v, hv, hendv⟩ := hsource _ _ hm
    exact hendv.anchorsHidden_of_dead (hhid.2.2.2 b v hv)

/-- **`pinned_links` at the exit of `Reorg-EndLifetimes`**: the phase carries `pinned_links` in
    `kill(Γ, Α)` (`Env.ReorgInvariant.pinnedLinks`), and the closing End keeps it: End keeps the
    loan and initial lifetime of every pinned borrow and of its loan, and transports the promised
    view below the base future type and the content's typing (`BC.Subtype.endLifetimesCtx`,
    `Value.EndLifetimes.toBCSubtype`). -/
theorem Env.ReorgInvariant.pinnedLinks_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hK : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id hend.hctx_eq
  intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
  simp only [hK]
  obtain ⟨src, hsrc, hendv⟩ := Env.EndLifetimes.read_right hend hr
  obtain ⟨σ_p_0, σ_p, σ_c, w_c, rfl, hendc, hendp⟩ := hendv.pinnedMutBorrow_right_inv
  obtain ⟨π_l, vis, α_l, σ_f, σs, hl, hsp, hty⟩ := hinv.pinnedLinks _ _ _ _ _ _ _ _ hsrc
  obtain ⟨vl', hl', hendl⟩ := Env.EndLifetimes.read hend hl
  obtain ⟨τ'_f, τs', rfl, hendf⟩ := hendl.mutLoan_left_inv
  obtain ⟨Α, hwb⟩ := hinv.wellFormed.readValue_hctx hsrc
  obtain ⟨-, -, -, hcw, hpw, -⟩ := hwb
  obtain ⟨Α_l, hwl⟩ := hinv.wellFormed.readValue_hctx hl
  obtain ⟨-, -, -, hfw, -⟩ := hwl
  have hcbw := (hcw.weak hD).toBCWF
  obtain ⟨τ_w, hendw⟩ := BC.Ty.exists_endLifetimes hD
    (Env.hctx (Γ.kill Alpha) Ω) w_c.toBC hcbw
  have hsubw : BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ v_c.toBC τ_w :=
    Value.EndLifetimes.toBCSubtype hD hendc hcbw.toL hcbw.closed hendw
  refine ⟨π_l, vis, α_l, τ'_f, τs', hl',
    BC.Subtype.endLifetimesCtx hD (BC.EndCtx.refl _) hsp hpw hendp hendf hfw.closed, ?_⟩
  exact BC.Subtype.trans hsubw
    (BC.Subtype.endLifetimesCtx hD (BC.EndCtx.refl _) hty hcbw hendw hendf hfw.closed)

/-- **The lifetime-ending phase's exit, at the permissive mode.**

    The phase cannot exit at the *strict* mode: `ReorgEnd-SharedLoan` retargets
    a shared loan of a dead lifetime to `∅` **preserving its visibility**, and
    target-context runtime cleanliness forces it to fire on every hidden loan
    whose lifetime is dead in the target. The result is a hidden shared loan at `∅` whose
    only enclosing justifier is a *dead* one, which the strict mode rejects
    (wave `z20` §3.2 machine-checked the counterexample). The exit obligation is
    therefore discharged in two steps: this theorem produces the permissive
    invariant, and the End's exit (`Call.reorganization_endLifetimes_frameTransport`) appends one further
    `Reorg-Subtype` step that **drops** every hidden shared loan of the dead
    lifetime `∅` (`Env.dropDeadHidden_simPending`), then policy P's pins
    (`Env.KillCarry.endPinsExitOF`). `toBC`'s hidden-SL case erases a
    hidden loan outright, so that step leaves `Ω.toBC` unchanged. -/
theorem Env.ReorgInvariant.finish {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnone : Ω.noLifetimeFor (Γ.kill Alpha))
    (hclosed : Ω.ClosedCycles) :
    ∃ Ω',
      Env.EndLifetimes D (Γ.kill Alpha) Ω Ω' ∧
      Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω') Ω' ∧
      Ω'.ClosedCycles ∧
      Env.HiddenWf (Γ.endLifetimes Alpha) Ω' ∧
      Ω'.toBC = Ω'_r := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  obtain ⟨Ω_r, hto, hendBC⟩ :=
    hinv.bcEnd
  rw [← hto] at hendBC
  obtain ⟨Ω', hend, hto'⟩ :=
    Env.endLifetimes_lift
      (fun p hp => (hinv.wellFormed.bindingsWf p hp).weak hinv.wellFormed.declsWf)
      hnone hinv.hiddenWf.2.2.1 hendBC
  have hvalid' :=
    hinv.allValid.endLifetimes (Γ' := Γ.endLifetimes Alpha)
      (fun _ _ hlive => hlive) hnone hend
  have hwf' :=
    hinv.wellFormed.endLifetimes
      hnone hinv.allValid hend hinv.hiddenWf.not_live hinv.group
  have hdrop' :
      Env.AnonDroppable D Δ
        (Env.hctx (Γ.endLifetimes Alpha) Ω') Ω' :=
    Env.AnonDroppable.endLifetimes
      (Ω := Ω) (Ω' := Ω')
      hinv.anonDroppable
      hnone hend hinv.wellFormed hwf' hinv.allValid
  have hclosed' : Ω'.ClosedCycles := hclosed.endLifetimes hend
  have hwellFormedAndLive :
      Env.WellFormedAndLive D Δ
        (Γ.endLifetimes Alpha) Ω' true := {
    toWellFormed := hwf'
    allLive := hvalid'
  }
  exact ⟨Ω', hend, hwellFormedAndLive, hdrop', hclosed',
    (Env.HiddenWfEnd.endLifetimes ⟨hinv.hiddenWf.1, hinv.hiddenWf.2.1, hinv.hiddenWf.2.2.1,
      fun b v hv => Value.AnchorsDead.hctx_iff_hctx.mp (hinv.hiddenWf.2.2.2.1 b v hv)⟩ hnone hend), hto'⟩

/-- **`anchors_contained` at the exit of `Reorg-EndLifetimes`**: the phase carries it in
    `kill(Γ, Α)^Ω` (`hidden_wf_end`), the next stable context, and the closing End keeps it
    (`Value.EndLifetimes.anchors`) and `kill(Γ, Α)^Ω` (`Env.EndLifetimes.hctx_eq`). -/
theorem Env.ReorgInvariant.anchorsContained_finish {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.AnchorsContained (Γ.endLifetimes Alpha) Ω' := by
  intro b' v' hm
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  obtain ⟨⟨b, v⟩, hx, hrel⟩ := List.Forall₂.exists_of_getElem?_right hend.2
    (List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩)
  obtain ⟨-, hv⟩ := hrel
  change v'.AnchorsContained (Env.hctx (Γ.kill Alpha) Ω')
  rw [Env.EndLifetimes.hctx_eq hend]
  exact hv.anchors.2 (hinv.hiddenWf.2.2.2.2 b v (List.mem_of_getElem? hx))

/-- Retain the same endpoint invariants for a supplied legal metadata-ending
choice, allowing the caller frame to select identity metadata. -/
theorem Env.ReorgInvariant.finish_chosen {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnone : Ω.noLifetimeFor (Γ.kill Alpha))
    (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω') Ω' ∧
        Ω'.ClosedCycles ∧ Env.HiddenWf (Γ.endLifetimes Alpha) Ω' := by
  have hvalid' :=
    hinv.allValid.endLifetimes (Γ' := Γ.endLifetimes Alpha)
      (fun _ _ hlive => hlive) hnone hend
  have hwf' := hinv.wellFormed.endLifetimes hnone hinv.allValid hend hinv.hiddenWf.not_live hinv.group
  have hdrop' : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω') Ω' :=
    Env.AnonDroppable.endLifetimes hinv.anonDroppable hnone hend hinv.wellFormed hwf'
      hinv.allValid
  have hclosed' : Ω'.ClosedCycles := hclosed.endLifetimes hend
  exact ⟨{ toWellFormed := hwf', allLive := hvalid' }, hdrop', hclosed',
    (Env.HiddenWfEnd.endLifetimes ⟨hinv.hiddenWf.1, hinv.hiddenWf.2.1, hinv.hiddenWf.2.2.1,
      fun b v hv => Value.AnchorsDead.hctx_iff_hctx.mp (hinv.hiddenWf.2.2.2.1 b v hv)⟩ hnone hend)⟩

/-- `Values.initLfts` only depends on the pointwise initial lifetimes. -/
theorem Values.initLfts_congr :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), vs'[i].initLfts = vs[i].initLfts) →
      Values.initLfts vs' = Values.initLfts vs
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | v :: vs, v' :: vs', hlen, h => by
      have h0 : v'.initLfts = v.initLfts := h 0 (by simp) (by simp)
      have ht : Values.initLfts vs' = Values.initLfts vs :=
        Values.initLfts_congr (by simpa using hlen)
          (fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi'))
      simp only [Values.initLfts, h0, ht]

/-- Metadata ending keeps the lifetime annotations of every value, hence its initial
    lifetimes. -/
theorem Value.EndLifetimes.initLfts_eq {Ξ : BC.LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Ξ v') : v'.initLfts = v.initLfts := by
  induction h with
  | tuple hs ht hlen _ ih =>
      subst hs ht
      simp only [Value.initLfts]
      exact Values.initLfts_congr hlen (fun i hi _ => ih i hi)
  | cons hs ht _ _ hlenυ _ ih =>
      subst hs ht
      simp only [Value.initLfts]
      exact Values.initLfts_congr hlenυ (fun i hi _ => ih i hi)
  | adt hs ht =>
      subst hs ht
      rfl
  | resLoan hs ht _ _ _ _ _ ih =>
      subst hs ht
      simp only [Value.initLfts, ih]
  | variants hs ht hlenυ _ hbc ih =>
      subst hs ht
      obtain ⟨_, _, heq, -, -, hlenV, -⟩ := BC.Ty.EndLifetimes.variants_inv hbc
      injection heq with _ _ hV
      subst hV
      simp only [Value.initLfts, hlenV]
      rw [Values.initLfts_congr hlenυ (fun i hi _ => ih i hi)]
  | lit | var | mutLoan | cyclicMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrowNone
    | deadShrBorrowSome | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
    | cyclicResLoan | box | botNone | botSome | mutBorrow | deadMutBorrowNone | deadMutBorrowSome
    | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fnPtr | ifThenElse =>
      subst_vars
      simp_all only [Value.initLfts]

/-- Metadata ending adds neither a BC lifetime nor an initial lifetime to a value. -/
theorem Value.EndLifetimes.outerLifetimes_subset {Ξ : BC.LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Ξ v') (hnone : v.noLifetimeFor Ξ) :
    v'.toBC.lifetimes ∪ v'.initLfts ⊆ v.toBC.lifetimes ∪ v.initLfts := by
  rw [h.initLfts_eq]
  exact Finset.union_subset_union
    (BC.Ty.EndLifetimes.lifetimes_subset (Value.EndLifetimes.toBC h hnone))
    (Finset.Subset.refl _)

/-- **Outer-frame frozen lifetimes survive the closing End**, against any frozen sets growing
    along it: End adds neither a BC lifetime nor an initial lifetime to an outer value, and keeps
    the frame shape. -/
theorem Env.OuterFramesFrozen.endLifetimes_mono {Γf Γf' K : BC.LftCtx} {Ω Ω' : Env}
    (hfrozen : Env.OuterFramesFrozen Γf Ω) (hsub : Γf.frozen ⊆ Γf'.frozen)
    (hnone : Ω.noLifetimeFor K) (hend : Env.EndLifetimes D K Ω Ω') :
    Env.OuterFramesFrozen Γf' Ω' := by
  obtain ⟨hframes, hpointwise⟩ := Env.EndLifetimes.iff_hctx.mp hend
  have houter :
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D (Env.hctx K Ω) p.2 p'.2)
        Ω.outFrames.bindings Ω'.outFrames.bindings :=
    Env.forall₂_outFrames_bindings Ω.elems Ω'.elems hframes hpointwise
  have hnoneOuter : ∀ p ∈ Ω.outFrames.bindings, p.2.noLifetimeFor (Env.hctx K Ω) :=
    fun p hp => Value.noLifetimeFor.hctx_iff_hctx.mp (hnone p (Env.mem_bindings_of_mem_outFrames hp))
  unfold Env.OuterFramesFrozen at hfrozen ⊢

  generalize Ω.outFrames.bindings = sources at hfrozen hnoneOuter houter
  generalize Ω'.outFrames.bindings = targets at houter ⊢
  intro x v' hp'
  induction houter with
  | nil => simp at hp'
  | @cons q q' qs qs' hhead htail ih =>
      rcases List.mem_cons.mp hp' with he | hp'
      · subst he
        obtain ⟨b, v⟩ := q
        obtain ⟨hb, hv⟩ := hhead
        simp only at hb hv
        subst hb
        exact (hv.outerLifetimes_subset (hnoneOuter (BC.Binder.named x, v) (by simp))).trans
          ((hfrozen x v (by simp)).trans hsub)
      · exact ih (fun b r hr => hfrozen b r (by simp [hr]))
          (fun r hr => hnoneOuter r (by simp [hr])) hp'

/-- Outer-frame frozen lifetimes survive ending an endable group. Its cascade
    preserves the frozen set, so validity transports between the two intrinsic
    frozen-only contexts. Frame shape is preserved by environment ending. -/
theorem Env.OuterFramesFrozen.endLifetimes {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hnone : Ω.noLifetimeFor (Γ.kill Alpha))
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.OuterFramesFrozen (Γ.endLifetimes Alpha) Ω' :=
  hfrozen.endLifetimes_mono (fun α hα => by
    change α ∈ (Γ.kill Alpha).frozen
    rw [hgroup.killSet_frozen]
    exact hα) hnone hend

private theorem Value.EndLifetimes.toMutOrCyclicBorrow_right
    {Ξ : BC.LftCtx} {v v' current' : Value} {ℓ : LoanId}
    (hend : v.EndLifetimes D Ξ v')
    (hborrow : v'.toMutOrCyclicBorrow = some (ℓ, current')) :
    ∃ current, v.toMutOrCyclicBorrow = some (ℓ, current) ∧
      current.EndLifetimes D Ξ current' := by
  cases v' with
  | mutBorrow ℓ₀ α₀ α τ_0 τ current =>
      simp only [Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at hborrow
      rcases hborrow with ⟨rfl, rfl⟩
      obtain ⟨σ₀, σ, source, rfl, -, -, hc⟩ := hend.mutBorrow_right_inv
      exact ⟨source, rfl, hc⟩
  | cyclicMutBorrow ℓ₀ Α_c α τ_p_0 τ_p τ_c_0 τ_c current =>
      simp only [Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at hborrow
      rcases hborrow with ⟨rfl, rfl⟩
      obtain ⟨_, _, _, _, _, source, rfl, -, -, -, -, -, hv⟩ := hend.cyclicMutBorrow_right_inv
      exact ⟨source, rfl, hv⟩
  | pinnedMutBorrow ℓ₀ α₀ β_c τ_p_0 τ_p τ_c current =>
      simp only [Value.toMutOrCyclicBorrow, Option.some.injEq, Prod.mk.injEq] at hborrow
      rcases hborrow with ⟨rfl, rfl⟩
      obtain ⟨_, _, _, source, rfl, hv, -⟩ := hend.pinnedMutBorrow_right_inv
      exact ⟨source, rfl, hv⟩
  | _ => simp [Value.toMutOrCyclicBorrow] at hborrow

private theorem Value.EndLifetimes.toBorrowCurrent_right
    {Ξ : BC.LftCtx} {v v' current' : Value} {ℓ : LoanId}
    (hend : v.EndLifetimes D Ξ v')
    (hborrow : v'.toBorrowCurrent = some (ℓ, current')) :
    ∃ current, v.toBorrowCurrent = some (ℓ, current) ∧ current.EndLifetimes D Ξ current' := by
  cases v' with
  | resLoan res k a₀ α p current vis b₀ β f ts =>
      cases Option.some.inj hborrow
      obtain ⟨p₀, f₀, ts₀, c₀, rfl, hp, hf, hts, hc⟩ := hend.resLoan_right_inv
      exact ⟨c₀, rfl, hc⟩
  | cyclicResLoan vis k Α_c b₀ β f ts current =>
      cases Option.some.inj hborrow
      obtain ⟨_, f₀, ts₀, c₀, rfl, -, hf, hts, hc⟩ := hend.cyclicResLoan_right_inv
      exact ⟨c₀, rfl, hc⟩
  | mutBorrow k a₀ α q p current =>
      cases Option.some.inj hborrow
      obtain ⟨q₀, p₀, c₀, rfl, -, -, hc⟩ := hend.mutBorrow_right_inv
      exact ⟨c₀, rfl, hc⟩
  | cyclicMutBorrow k Α_c β τ_p_0 p τ_c_0 c current =>
      cases Option.some.inj hborrow
      obtain ⟨_, _, _, _, _, v₀, rfl, -, -, -, -, -, hv⟩ := hend.cyclicMutBorrow_right_inv
      exact ⟨v₀, rfl, hv⟩
  | pinnedMutBorrow k a₀ β_c τ_p_0 p c current =>
      cases Option.some.inj hborrow
      obtain ⟨_, _, _, v₀, rfl, hv, -⟩ := hend.pinnedMutBorrow_right_inv
      exact ⟨v₀, rfl, hv⟩
  | lit | var | tuple | box | adt | variants | bot | mutLoan | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadMutBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | ifThenElse | fnPtr => cases hborrow

private theorem Value.EndLifetimes.toMutOrCyclicLoan_right
    {Ξ : BC.LftCtx} {v v' : Value} {ℓ : LoanId}
    (hend : v.EndLifetimes D Ξ v')
    (hloan : v'.toMutOrCyclicLoan = some ℓ) :
    v.toMutOrCyclicLoan = some ℓ := by
  cases v' with
  | resLoan res k a₀ α p current vis b₀ β f ts =>
      obtain rfl := Option.some.inj hloan
      obtain ⟨p₀, f₀, ts₀, c₀, rfl, hp, hf, hts, hc⟩ := hend.resLoan_right_inv
      rfl
  | cyclicResLoan vis k Α_c b₀ β f ts current =>
      obtain rfl := Option.some.inj hloan
      obtain ⟨_, f₀, ts₀, c₀, rfl, -, hf, hts, hc⟩ := hend.cyclicResLoan_right_inv
      rfl
  | mutLoan vis ℓ₀ α₀ α τ τs =>
      simp only [Value.toMutOrCyclicLoan, Option.some.injEq] at hloan
      subst ℓ
      obtain ⟨σ, σs, rfl, hf, hs⟩ := hend.mutLoan_right_inv
      rfl
  | cyclicMutLoan vis ℓ₀ Α_c α τ τs =>
      simp only [Value.toMutOrCyclicLoan, Option.some.injEq] at hloan
      subst ℓ
      obtain ⟨_, σ, σs, rfl, -, hf, hs⟩ := hend.cyclicMutLoan_right_inv
      rfl
  | _ => simp [Value.toMutOrCyclicLoan] at hloan

/-- Metadata ending preserves every dependency path at the same count.
    This does not use the admitted general reorganization preservation proof. -/
theorem Env.BorrowDepAcyclic.metadataEnding {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hacyc : Ω.BorrowDepAcyclic) (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Ω'.BorrowDepAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' n hdep
  cases hdep with
  | borrow hr hb hi ht hn =>
      obtain ⟨v_b, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨v, hb₀, hv⟩ := hm.toBorrowCurrent_right hb
      obtain ⟨v_t, hi₀, htmeta⟩ := hv.read_right hi
      have ht₀ : v_t.mutBorrowId = some ℓ' := htmeta.mutBorrowId_eq.trans ht
      exact .single (.borrow hr₀ hb₀ hi₀ ht₀ hn)
  | loan hr hb hi ht hn =>
      obtain ⟨v_b, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨v, hb₀, hv⟩ := hm.toBorrowCurrent_right hb
      obtain ⟨v_t, hi₀, htmeta⟩ := hv.read_right hi
      exact .single (.loan hr₀ hb₀ hi₀ (htmeta.toMutOrCyclicLoan_right ht) hn)

/-- Ending preserves a payload's original frozen context whenever those
frozen lifetimes stay live in the actual ending context. -/
theorem Call.ending_preserves_frozen {Γ Ξ : BC.LftCtx} {v v' : Value}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (hend : Value.EndLifetimes D Ξ v v') (hf : v.Frozen Γ) :
    v'.Frozen Γ :=
  Value.Frozen.endLifetimes havoid hend hf

/-- Metadata ending also preserves the weaker original outer-frame check,
which admits empty lifetimes and exempts bottom layouts. -/
theorem Call.ending_preserves_frozenLifetimes {Γ Ξ : BC.LftCtx} {v v' : Value}
    (hnone : v.noLifetimeFor Ξ) (hend : Value.EndLifetimes D Ξ v v')
    (hf : v.FrozenLifetimes Γ) : v'.FrozenLifetimes Γ :=
  Value.AllValidLifetimes.endLifetimes (fun _ ha _ => ha) hf hnone.eraseHidden.eraseCyclicSets
    hend.eraseHidden.eraseCyclicSets

/-- The outer-frame check up to the hidden lifetimes `X` also survives metadata ending. -/
theorem Call.ending_preserves_frozenLifetimesH {Γ Ξ : BC.LftCtx} {X : List Lifetime}
    {v v' : Value} (hnone : v.noLifetimeFor Ξ) (hend : Value.EndLifetimes D Ξ v v')
    (hf : Value.FrozenLifetimesH Γ X v) : Value.FrozenLifetimesH Γ X v' :=
  Value.AllValidLifetimes.endLifetimes (fun _ ha _ => ha) hf hnone.eraseHidden.eraseCyclicSets
    hend.eraseHidden.eraseCyclicSets

/-- Every read of the source of an End has an ended counterpart at the same path. -/
theorem Value.EndLifetimes.read_left {D : BC.DeclCtx} {Ξ : BC.LftCtx} {v v' r : Value}
    {P : PathElems} (hend : v.EndLifetimes D Ξ v') (hread : Read v P r) :
    ∃ r', Read v' P r' ∧ r.EndLifetimes D Ξ r' :=
  Value.EndLifetimes.read hend hread

/-- The BC view of an End, for a value storing no dead lifetime. -/
theorem Value.EndLifetimes.toBC_of_noLifetimeFor {D : BC.DeclCtx} {Ξ : BC.LftCtx}
    {v v' : Value} (hend : v.EndLifetimes D Ξ v') (hnone : v.noLifetimeFor Ξ) :
    BC.Ty.EndLifetimes D Ξ v.toBC v'.toBC :=
  Value.EndLifetimes.toBC hend hnone

/-- Every read of the source of a closing End has an ended counterpart at the same path. -/
theorem Env.EndLifetimes.read_left {D : BC.DeclCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ v', EnvRead Ω' π v' ∧ Value.EndLifetimes D (Env.hctx Ξ Ω) v v' :=
  Env.EndLifetimes.read hend hread

end BorrowCheck.LLBCA

end
