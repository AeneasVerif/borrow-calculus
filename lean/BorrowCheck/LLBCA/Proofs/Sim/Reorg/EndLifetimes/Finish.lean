module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Lift
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.Typing.Shape
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.Typing.TransportMeasures
public import BorrowCheck.BC.Proofs.HR.TrivEq
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LCvClose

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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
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
  | deadShrBorrow hsource htarget htype₀ htype =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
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
  | @adt _ _ _ _ _ _ _ _ υs υs' hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ =>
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

private theorem List.Forall₂.getElem?_right
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys)
    {i : Nat} {x : α}
    (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hxy htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hx
          subst x
          exact ⟨_, by simp, hxy⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hx
          obtain ⟨y, hy, hrel⟩ := ih hx
          exact ⟨y, by simpa using hy, hrel⟩

private theorem List.Forall₂.getElem?_left
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys)
    {i : Nat} {y : β}
    (hy : ys[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ R x y := by
  induction h generalizing i with
  | nil => simp at hy
  | cons hxy htail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hy
          subst y
          exact ⟨_, by simp, hxy⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hy
          obtain ⟨x, hx, hrel⟩ := ih hy
          exact ⟨x, by simpa using hx, hrel⟩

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
      Value.EndLifetimes D Ξ v v' := by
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
            List.Forall₂.getElem?_right hend.2 hp
          obtain ⟨root', hread', hv⟩ :=
            hrel.2.read hvalue
          refine ⟨root', .base ?_ hread', hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p', hp', rfl⟩

private theorem Value.EndLifetimes.childAt_right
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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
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
  | deadShrBorrow hsource htarget htype₀ htype =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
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
  | @adt _ _ _ _ _ _ _ _ υs υs' hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ =>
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

private theorem Value.EndLifetimes.read_right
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

private theorem Env.EndLifetimes.read_right
    {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω')
    {π : Path} {v' : Value}
    (hread : EnvRead Ω' π v') :
    ∃ v, EnvRead Ω π v ∧
      Value.EndLifetimes D Ξ v v' := by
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
            List.Forall₂.getElem?_left hend.2 hp'
          obtain ⟨root, hread, hv⟩ :=
            hrel.2.read_right hvalue
          refine ⟨root, .base ?_ hread, hv⟩
          apply Option.map_eq_some_iff.mpr
          exact ⟨p, hp, rfl⟩




private theorem BC.LftLiveOpt.endLft_of_map {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {α : Option BC.LftVar} (h : BC.LftLiveOpt Γ α) :
    BC.LftLiveOpt Γ' (Ξ.endLft α) := by
  unfold BorrowCheck.BC.LftCtx.endLft
  split
  · trivial
  · rename_i hnd
    rcases α with _ | (a | b)
    · trivial
    · exact hmap a h (by
        by_contra hl
        exact hnd (.mem hl))
    · exact h.elim

private theorem BC.LftLiveOpt.of_map_nonempty {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {α : Option BC.LftVar} (h : BC.LftLiveOpt Γ α) (hn : BC.LftLiveNonempty Ξ α) :
    BC.LftLiveOpt Γ' α := by
  rcases α with _ | (a | b)
  · trivial
  · exact hmap a h hn
  · exact h.elim

private theorem bcValues_allValid_of_get {Γ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length), τs[i].AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs := by
  refine BC.Values.allValid_iff.mpr fun τ hτ => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h i hi

private theorem BC.Value.AllValidLifetimes.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α) :
    ∀ {τ τ' : BC.Value},
      τ.AllValidLifetimes Γ →
      τ.EndLifetimes D Ξ τ' →
      τ'.AllValidLifetimes Γ' := by
  intro τ τ' hall hend
  induction hend generalizing Γ Γ' with
  | symbolic hs ht =>
      subst_vars
      rw [BC.Value.AllValidLifetimes]
      trivial
  | ifThenElse hs ht hleft hright ihl ihr =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ⟨ihl hmap hall.1, ihr hmap hall.2⟩
  | resLoan hs ht ha hb hp hc hf ihp ihc ihf =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ⟨BC.LftLiveOpt.endLft_of_map hmap hall.1, BC.LftLiveOpt.endLft_of_map hmap hall.2.1,
        ihp hmap hall.2.2.1, ihc hmap hall.2.2.2.1, ihf hmap hall.2.2.2.2⟩
  | resBorrow hs ht ha hb hp hf ihp ihf =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ⟨BC.LftLiveOpt.endLft_of_map hmap hall.1, BC.LftLiveOpt.endLft_of_map hmap hall.2.1,
        ihp hmap hall.2.2.1, ihf hmap hall.2.2.2⟩
  | lit hsource htarget =>
      subst_vars
      rw [BC.Value.AllValidLifetimes]
      trivial
  | @fnPtr Ξ₀ Ξ' _ _ τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΞ' hlen hlen' _ hτs' _
      hτ'₀ hC ihτs ihτ₀ =>
      subst hτ hτ' hΞ' hτ'₀ hC
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := BC.Value.AllValidLifetimes.fnPtr_at hall hfr.1
      have hmapβ : ∀ α, BC.LftLive (Γ.addLives βs) α → BC.LftLive (Ξ₀.addLives βs) α →
          BC.LftLive (Γ'.addLives βs) α := by
        intro α ha hb
        rcases BC.LftLive.addLives_iff.mp ha with ha | ha
        · rcases BC.LftLive.addLives_iff.mp hb with hb | hb
          · exact BC.LftLive.addLives_iff.mpr (Or.inl (hmap α ha hb))
          · exact BC.LftLive.addLives_iff.mpr (Or.inr hb)
        · exact BC.LftLive.addLives_iff.mpr (Or.inr ha)
      set X := BC.Value.fnPtr n (BC.LftVarConstraint.closeBody βs
          (BC.endConstraints (Ξ₀.addLives βs) (BC.LftVarConstraint.openBody (βs.map some) C)))
          τs' (τ''₀.closeBody βs) with hX
      obtain ⟨δs, hδlen, hδnd, hδout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (Γ'.lifetimes ∪ X.allLifetimes) n
      have hδ : BC.Fresh n δs (Γ'.lifetimes ∪ X.allLifetimes) :=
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
      refine BC.Value.AllValidLifetimes.fnPtr_intro hδ ⟨?_, ?_, ?_⟩
      · refine BC.LftVarConstraint.AllValid.closeOpen hβδ hmapc 0 ?_
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact ⟨BC.LftLiveOpt.endLft_of_map hmapβ (hC₁ c₀ hc₀).1,
          BC.LftLiveOpt.endLft_of_map hmapβ (hC₁ c₀ hc₀).2⟩
      · refine bcValues_allValid_of_get fun i hi => ?_
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        have hiS : i < τs.length := by omega
        rw [hτs' i hiS]
        have hget := BC.Values.AllValidLifetimes.get hτs₁ i (by simpa using hiS)
        simp only [List.getElem_map] at hget
        have hv := ihτs i hiS hmapβ hget
        exact BC.Value.AllValidLifetimes.closeOpen hβδ _ 0 hmapc hv
      · exact BC.Value.AllValidLifetimes.closeOpen hβδ _ 0 hmapc (ihτ₀ hmapβ hτ₁)
  | var hsource htarget =>
      subst_vars
      rw [BC.Value.AllValidLifetimes]
      trivial
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i τs τs'
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact bcValues_allValid_of_get (fun i hiTarget => by
        have hiSource : i < τs.length := by omega
        exact ih i hiSource hmap
          (BC.Values.AllValidLifetimes.get hall i hiSource))
  | mutBorrowDead hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ⟨trivial, ihp hmap hall.2.1, ihc hmap hall.2.2⟩
  | mutBorrowLive hsource htarget hnot hp hc ihp ihc =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      refine ⟨?_, ihp hmap hall.2.1, ihc hmap hall.2.2⟩
      exact BC.LftLiveOpt.of_map_nonempty hmap hall.1 hnot
  | shrBorrowDead hsource htarget hmem hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ⟨trivial, ih hmap hall.2⟩
  | shrBorrowLive hsource htarget hnot hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      refine ⟨?_, ih hmap hall.2⟩
      exact BC.LftLiveOpt.of_map_nonempty hmap hall.1 hnot
  | mutLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ⟨trivial, ih hmap hall.2⟩
  | mutLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      refine ⟨?_, ih hmap hall.2⟩
      exact BC.LftLiveOpt.of_map_nonempty hmap hall.1 hnot
  | shrLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ⟨trivial, ih hmap hall.2⟩
  | shrLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      refine ⟨?_, ih hmap hall.2⟩
      exact BC.LftLiveOpt.of_map_nonempty hmap hall.1 hnot
  | box hsource htarget hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      exact ih hmap hall
  | bot hsource htarget =>
      subst_vars
      rw [BC.Value.AllValidLifetimes]
      trivial
  | cons hsource htarget hlenτ hτ hlenυ hυ ihυ =>
      rename_i υs υs'
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      refine bcValues_allValid_of_get (fun k hkTarget => ?_)
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource hmap (BC.Values.AllValidLifetimes.get hall k hkSource)
  | adt hsource htarget hlenα hαs hlen hargs ih =>
      rename_i T αs αs' τs τs'
      subst_vars
      rw [BC.Value.AllValidLifetimes] at hall ⊢
      refine ⟨fun α hα => ?_, bcValues_allValid_of_get (fun j hjTarget => ?_)⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
        rw [hαs i (by omega)]
        exact BC.LftLiveOpt.endLft_of_map hmap (hall.1 _ (List.getElem_mem _))
      · have hjSource : j < τs.length := by omega
        exact ih j hjSource hmap (BC.Values.AllValidLifetimes.get hall.2 j hjSource)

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

private theorem BC.Values.AllValidLifetimes.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {τs τs' : List BC.Value}
    (hlen : τs.length = τs'.length)
    (hall : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hend : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes D Ξ τs[i] τs'[i]) :
    ∀ τ' ∈ τs', τ'.AllValidLifetimes Γ' := by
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
              BC.Value.AllValidLifetimes.endLifetimes hmap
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
    {Α : BC.LftSet} (h : ∀ γ ∈ Α, BC.LftLiveOpt Γ γ) :
    ∀ γ ∈ BC.LftSet.validIn Ξ Α, BC.LftLiveOpt Γ' γ := by
  intro γ hγ
  obtain ⟨hmem, hlive⟩ := BC.LftSet.mem_validIn.mp hγ
  cases γ with
  | none => trivial
  | some a =>
      rcases a with a | b
      · exact hmap a (h _ hmem) hlive
      · exact hlive.elim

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
      exact ⟨ih hall.1 hnone, BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.1 hi₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2 ho⟩
  | resLoan hs ht hp hc hf hn hseq ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftLiveOpt Γ α → BC.LftLiveOpt Ξ α → BC.LftLiveOpt Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact hmap a ha hb
      exact ⟨hmap _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2.1,
        hmap _ hall.2.2.1 hnone.2.2.1, hopt _ hall.2.2.2.1 hnone.2.2.2.1,
        ih hall.2.2.2.2.1 hnone.2.2.2.2,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hp,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.2.1 hf,
        BC.Values.AllValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2.2.2 hseq⟩
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftLiveOpt Γ α → BC.LftLiveOpt Ξ α → BC.LftLiveOpt Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact hmap a ha hb
      exact ⟨hmap _ hall.1 hnone.1, hmap _ hall.2.1 hnone.2.1,
        hmap _ hall.2.2.1 hnone.2.2.1, hopt _ hall.2.2.2.1 hnone.2.2.2,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hp,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hf₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.2.1 hf,
        BC.Values.AllValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2.2.2 hseq⟩
  | cyclicResLoan hs ht hf hn hseq hc ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ⟨hmap _ hall.1 hnone.1, hmap _ hall.2.1 hnone.2.1,
        BC.LftSet.validIn_allLive hmap hall.2.2.1,
        ih hall.2.2.2.1 hnone.2.2,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hf,
        BC.Values.AllValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2 hseq⟩
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftLiveOpt Γ α → BC.LftLiveOpt Ξ α → BC.LftLiveOpt Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact hmap a ha hb
      exact ⟨hmap _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2,
        BC.LftSet.validIn_allLive hmap hall.2.2.1,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hf₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hf,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hp,
        BC.Values.AllValidLifetimes.endLifetimes hmap hn hall.2.2.2.2.2.2 hseq⟩
  | activatedResLoan hs ht hp hc hf hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftLiveOpt Γ α → BC.LftLiveOpt Ξ α → BC.LftLiveOpt Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact hmap a ha hb
      exact ⟨hopt _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2.1,
        ih hall.2.2.1 hnone.2.2,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hc,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2 hf⟩
  | activatedResBorrow hs ht hp hf hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hopt : ∀ α : Option Lifetime,
          BC.LftLiveOpt Γ α → BC.LftLiveOpt Ξ α → BC.LftLiveOpt Γ' α := by
        intro α ha hb
        cases α with
        | none => trivial
        | some a => exact hmap a ha hb
      exact ⟨hopt _ hall.1 hnone.1, hopt _ hall.2.1 hnone.2.1,
        ih hall.2.2.1 hnone.2.2,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2 hf⟩
  | lit hsource htarget =>
      subst_vars
      trivial
  | fnPtr hsource htarget hlen hτs hτ hτ₀ =>
      rename_i τs τs' _ _ _ _
      subst_vars
      refine ⟨fun τ hτ' => ?_, BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.1 hτ,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2 hτ₀⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ'
      rw [hτs j (by omega)]
      exact BC.Value.AllValidLifetimes.endDead hmap (hall.1 _ (List.getElem_mem _))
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
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.1 hf,
        BC.Values.AllValidLifetimes.endLifetimes hmap hlen hall.2.2.2 hs⟩
  | mutBorrow hsource htarget hpin hp hc ih =>
      rename_i current current' ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftLive Γ' α₀ := hmap _ hall.1 hnone.1
      have hα :
          BC.LftLiveOpt Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact hmap _ hall.2.1 hnone.2.1
      exact ⟨hα₀, hα,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.1 hpin,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        ih hall.2.2.2.2 hnone.2.2⟩
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftLiveOpt Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact hmap _ hall.1 hnone
      exact ⟨hα,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.1 hp₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.1 hp,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hc₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2 hc⟩
  | cyclicMutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ Α_c α τ_f τ'_f τs τs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftLiveOpt Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact hmap _ hall.1 hnone
      exact ⟨hα, BC.LftSet.validIn_allLive hmap hall.2.1,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.1 hf,
        BC.Values.AllValidLifetimes.endLifetimes hmap hlen hall.2.2.2 hs⟩
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent ih =>
      rename_i current current' ℓ Α_c β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hβ :
          BC.LftLiveOpt Γ' β := by
        cases β with
        | none => trivial
        | some β =>
            exact hmap _ hall.1 hnone.1
      exact ⟨hβ, BC.LftSet.validIn_allLive hmap hall.2.1,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.1 hp₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hc₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2.1 hc,
        ih hall.2.2.2.2.2.2 hnone.2⟩
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      rename_i current current' α₀ α τ_f τ'_f τs τs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftLiveOpt Γ' α₀ := hmap _ hall.1 hnone.1
      have hα :
          BC.LftLiveOpt Γ' α := hmap _ hall.2.1 hnone.2.1
      exact ⟨hα₀, hα,
        ih hall.2.2.1 hnone.2.2,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hf,
        BC.Values.AllValidLifetimes.endLifetimes hmap hlen hall.2.2.2.2 hs⟩
  | fakeMutLoan hsource htarget hcurrent ih =>
      rename_i current current' α
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftLiveOpt Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact hmap _ hall.1 hnone.1
      exact ⟨hα, ih hall.2 hnone.2⟩
  | shrLoan hsource htarget hcurrent ih =>
      rename_i current current' ℓ α
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftLiveOpt Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact hmap _ hall.1 hnone.1
      exact ⟨hα, ih hall.2 hnone.2⟩
  | shrBorrow hsource htarget h₀ hτ =>
      rename_i ℓ α₀ α τ₀ τ'₀ τ τ'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftLive Γ' α₀ := hmap _ hall.1 hnone.1
      have hα :
          BC.LftLiveOpt Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact hmap _ hall.2.2.1 hnone.2
      exact ⟨hα₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.1 h₀,
        hα, BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2 hτ⟩
  | deadShrBorrow hsource htarget hτ₀ hτ =>
      rename_i α τ₀ τ'₀ τ τ'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα :
          BC.LftLiveOpt Γ' α := by
        cases α with
        | none => trivial
        | some α =>
            exact hmap _ hall.1 hnone
      exact ⟨hα,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.1 hτ₀,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2 hτ⟩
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
  | adt hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ ihυ =>
      rename_i T n? βs βs' τs' ρs' υs υs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨fun α hα => ?_, ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
        rw [hαs i (by omega)]
        unfold BorrowCheck.BC.LftCtx.endLftFree
        split
        · trivial
        · rename_i hd
          rcases hb : βs[i] with _ | b
          · trivial
          · rw [hb] at hd
            have hβ := hall.1 _ (List.getElem_mem (l := βs) (n := i) (by omega))
            rw [hb] at hβ
            exact hmap b hβ
              (BC.LftLiveNonempty.of_not_dead (α := some b) hd)
      · intro τ hmem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hjSource : j < τs'.length := by omega
        exact BC.Value.AllValidLifetimes.endLifetimes hmap
          (hall.2.1 _ (List.getElem_mem hjSource))
          (hτ' j hjSource)
      · refine Values.AllValidLifetimes.of_get (fun k hk => ?_)
        have hkSource : k < υs.length := by omega
        exact ihυ k hkSource
          (Values.AllValidLifetimes.get hall.2.2 k hkSource)
          (hnone _ (List.getElem_mem hkSource))
  | cons hsource htarget hlenτ hcompat hlenυ hυ ihυ =>
      rename_i υs υs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine Values.AllValidLifetimes.of_get (fun k hk => ?_)
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource (Values.AllValidLifetimes.get hall k hkSource)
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
  | .deadMutBorrow _ _ _ _ _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .virtualMutLoan _ _ w _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseHidden (v := w) h.2.2⟩
  | .fakeMutLoan _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .shrLoan false _ _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨trivial, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _, h => h
  | .box w, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := w) h
  | .adt _ _ _ _ _ vs, h => by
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
  | deadShrBorrow hv hv' h₀ h => subst hv hv'; exact .deadShrBorrow rfl rfl h₀ h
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
  | deadMutBorrow hv hv' hp₀ hp hc₀ hc =>
      subst hv hv'; exact .deadMutBorrow rfl rfl hp₀ hp hc₀ hc
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc _ ih =>
      subst hv hv'; exact .cyclicMutBorrow rfl rfl hp₀ hp hc₀ hc ih
  | virtualMutLoan hv hv' _ hf hlen hs ih =>
      subst hv hv'; exact .virtualMutLoan rfl rfl ih hf hlen hs
  | adt hv hv' hlenα hα hlenτ hτ hlenυ _ ih =>
      subst hv hv'
      refine .adt rfl rfl hlenα hα hlenτ hτ (by simp only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_)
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
  | .deadMutBorrow _ _ _ _ _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact h
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, Value.noLifetimeFor.eraseCyclicSets (v := w) h.2⟩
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
  | .deadShrBorrow _ _ _, h => h
  | .box w, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := w) h
  | .adt _ _ _ _ _ vs, h => by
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
  | deadShrBorrow hv hv' h₀ h => subst hv hv'; exact .deadShrBorrow rfl rfl h₀ h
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
  | deadMutBorrow hv hv' hp₀ hp hc₀ hc =>
      subst hv hv'; exact .deadMutBorrow rfl rfl hp₀ hp hc₀ hc
  | cyclicMutBorrow hv hv' hp₀ hp hc₀ hc _ ih =>
      subst hv hv'; exact .cyclicMutBorrow rfl rfl hp₀ hp hc₀ hc ih
  | virtualMutLoan hv hv' _ hf hlen hs ih =>
      subst hv hv'; exact .virtualMutLoan rfl rfl ih hf hlen hs
  | adt hv hv' hlenα hα hlenτ hτ hlenυ _ ih =>
      subst hv hv'
      refine .adt rfl rfl hlenα hα hlenτ hτ (by simp only [Values.eraseCyclicSets_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_)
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
  | ifThenElse hs ht _ hτ₀ hτ ih => subst hs ht; exact .ifThenElse rfl rfl ih hτ₀ hτ

/-- Ending lifetimes transports the coverage conjunct of a cyclic clause: the
    stored set is cut down to its valid members, which are below a live member of
    the index; that member is fixed by the ending and stays live. -/
private theorem CyclicCover.endLifetimes {Ξ Γ' : BC.LftCtx}
    (hctx : BC.EndCtx Ξ Γ' Ξ)
    (hback : ∀ a : Option BC.LftVar, BC.LftDead Γ' a → BC.LftDead Ξ a)
    {Α Α' Α_c : BC.LftSet} {allowDead : Bool}
    (hfix : ∀ x ∈ Α, BC.LftCtx.endLft Ξ x = x)
    (hidx : ∀ x ∈ Α, ¬ BC.LftDead Ξ x → x ∈ Α')
    (hcov : CyclicCover Ξ Α Α_c allowDead) :
    CyclicCover Γ' Α' (BC.LftSet.validIn Ξ Α_c) allowDead := by
  intro γ hγ
  have hlive := BC.LftSet.liveOpt_of_mem_validIn hγ
  rcases hcov γ (BC.LftSet.validIn_subset hγ) with hdead | ⟨x, hx, hle, hnd⟩
  · rcases γ with a | b
    · exact absurd hlive hdead.2.not_live
    · exact hlive.elim
  · have hl := hctx.lftLe hle
    rw [BC.LftCtx.endLft_eq_self hlive, hfix x hx] at hl
    exact Or.inr ⟨x, hidx x hx hnd, hl, fun hd => hnd (hback x hd)⟩

private theorem Value.EndLifetimes.toBC
    {Ξ : BC.LftCtx} :
    ∀ {v v' : Value}, v.EndLifetimes D Ξ v' →
      v.noLifetimeFor Ξ →
      BC.Value.EndLifetimes D Ξ v.toBC v'.toBC := by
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
  unfold Env.AllValidLifetimes at hall ⊢
  unfold Env.noLifetimeFor at hnone
  unfold Env.EndLifetimes at hend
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
      · exact Value.AllValidLifetimes.endLifetimes hmap
          (hall p (by simp))
          (hnone p (by simp)) hhead.2
      · exact ih
          (fun q hq => hall q (by simp [hq]))
          (fun q hq => hnone q (by simp [hq]))
          hp'

/-- `BC.Subtype.endLifetimesCtx_alpha` under structural well-formedness only. -/
private theorem Subtype.endLifetimesCtx_alphaRec {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.Subtype D Δ Γ Α τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁)
    (hl₀ : τ₀.LCv [] := by lcv_close) (hl₁ : τ₁.LCv [] := by lcv_close) :
    BC.Subtype D Δ Γ' Α τ'₀ τ'₁ := by
  have h' := BC.Subtype.endLifetimesCtx_imageRec hD hctx h hw h₀ h₁ hl₀ hl₁
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

/-- `BC.Forgettable.endLifetimesCtx_alpha` under structural well-formedness
    only. -/
private theorem Forgettable.endLifetimesCtx_alphaRec {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.LCv [] := by lcv_close) :
    BC.Forgettable D Δ Γ' Α inside τ' := by
  have h' := BC.Forgettable.endLifetimesCtx_imageRec hD hctx h hw hend hl
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

private theorem HasType.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType D Δ Γ Α v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hnone : v.noLifetimeFor Ξ)
    (hendv : v.EndLifetimes D Ξ v')
    (hend : τ.EndLifetimes D Ξ τ') {Γv : BC.LftCtx} (hvv : v.AllValidLifetimes Γv)
    (hlτ : τ.LCv [] := by lcv_close) :
    HasType D Δ Γ' Α v' τ' := by
  /- `End-Bottom` is not deterministic, so use the ending of v.toBC already
     produced by the LLBCα derivation, namely v'.toBC. -/
  exact Subtype.endLifetimesCtx_alphaRec hD hctx hΑ hty
    hwfv.toBC (hendv.toBC hnone) hend (Value.BCWellFormed.toBC_LCv hwfv hvv) hlτ


private theorem Values.Frozen.of_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].Frozen Γ) :
    Values.Frozen Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp),
        ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- A frozen-preserving lifetime map that fixes `∅` keeps a lifetime frozen or
    bound. -/
private theorem LftFrozenOrBound.mapFree {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α : Option Lifetime,
      BC.LftFrozenOpt Γ (BC.LftVar.ofOpt α) → BC.LftFrozenOpt Γ (BC.LftVar.ofOpt (g α)))
    {x : Option BC.LftVar} (hx : LftFrozenOrBound Γ x) :
    LftFrozenOrBound Γ (BC.LftVar.mapFree g x) := by
  rcases x with _ | a | b
  · exact hx.elim
  · have h := hg (some a) hx
    simp only [BC.LftVar.mapFree]
    rcases hga : g (some a) with _ | c
    · rw [hga] at h
      exact h.elim
    · rw [hga] at h
      exact h
  · trivial

/-- The free lifetimes of the constraints stay frozen under a frozen-preserving
    lifetime map that fixes `∅`. -/
private theorem LftVarConstraint.frozen_mapFree {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α : Option Lifetime,
      BC.LftFrozenOpt Γ (BC.LftVar.ofOpt α) → BC.LftFrozenOpt Γ (BC.LftVar.ofOpt (g α)))
    (hg0 : g none = none)
    {C : List BC.LftVarConstraint}
    (hC : ∀ α ∈ BC.LftVarConstraint.lifetimes C, α ∈ Γ.frozen) :
    ∀ α ∈ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.mapFree g C), α ∈ Γ.frozen := by
  have hx : ∀ x : Option BC.LftVar, (∀ β ∈ BC.LftVar.freeLifetimes x, β ∈ Γ.frozen) →
      ∀ α ∈ BC.LftVar.freeLifetimes (BC.LftVar.mapFree g x), α ∈ Γ.frozen := by
    intro x hfx α hα
    rcases x with _ | a | b
    · simp [BC.LftVar.mapFree, hg0] at hα
    · have h := hg (some a) (hfx a (by simp))
      simp only [BC.LftVar.mapFree, BC.LftVar.mem_freeLifetimes,
        BC.LftVar.ofOpt_eq_some_free] at hα
      rw [hα] at h
      exact h
    · simp [BC.LftVar.mapFree] at hα
  intro α hα
  obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rcases hm with hm | hm
  · exact hx _ (fun β hβ =>
      hC β (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hβ⟩)) α hm
  · exact hx _ (fun β hβ =>
      hC β (BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hβ⟩)) α hm

private theorem BCValueAllFrozenDeep.mapOptNoLayout {Γ : BC.LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ α : Option Lifetime,
      BC.LftFrozenOpt Γ (BC.LftVar.ofOpt α) → BC.LftFrozenOpt Γ (BC.LftVar.ofOpt (g α)))
    (hg0 : g none = none) :
    ∀ (τ : BC.Value), BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.mapOptLifetimesNoLayout g) := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  | var => intro _; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  | tuple τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ (h σ hσ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ⟨LftFrozenOrBound.mapFree hg h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ⟨LftFrozenOrBound.mapFree hg h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ⟨LftFrozenOrBound.mapFree hg h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ⟨LftFrozenOrBound.mapFree hg h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ⟨LftFrozenOrBound.mapFree hg h.1, LftFrozenOrBound.mapFree hg h.2.1, ihp h.2.2.1, ihc h.2.2.2.1,
          ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ⟨LftFrozenOrBound.mapFree hg h.1, LftFrozenOrBound.mapFree hg h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        exact LftFrozenOrBound.mapFree hg (h.1 β hβ)
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact ih σ hσ (h.2 σ hσ)
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      intro υ hυ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
      exact ihυ σ hσ (h σ hσ)
  | bot => intro _; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      refine ⟨LftVarConstraint.frozen_mapFree hg hg0 h.1, fun τ' hτ' => ?_, ih h.2.2⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      exact ihs σ hσ (h.2.1 σ hσ)
  | symbolic => intro _; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

private theorem LftFrozenOrBound.not_dead {Γ Ξ : BC.LftCtx}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α) {α : Option BC.LftVar}
    (hα : LftFrozenOrBound Γ α) : ¬ BC.LftDead Ξ α := by
  intro hmem
  rcases α with _ | a | b
  · exact hα
  · exact hmem.not_live (havoid a hα)
  · cases hmem

private theorem BCValueAllFrozenDeep.endLifetimes_core :
    ∀ {Ξ : BC.LftCtx} {τ τ' : BC.Value}, BC.Value.EndLifetimes D Ξ τ τ' →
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
      simp only [BCValueAllFrozenDeep] at h ⊢
      rw [BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.1),
        BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.2.1)]
      exact ⟨h.1, h.2.1, ihp havoid h.2.2.1, ihc havoid h.2.2.2.1, ihf havoid h.2.2.2.2⟩
  | resBorrow hs ht ha hb hp hf ihp ihf =>
      subst_vars
      intro Γ havoid h
      simp only [BCValueAllFrozenDeep] at h ⊢
      rw [BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.1),
        BorrowCheck.BC.LftCtx.endLft, if_neg (LftFrozenOrBound.not_dead havoid h.2.1)]
      exact ⟨h.1, h.2.1, ihp havoid h.2.2.1, ihf havoid h.2.2.2⟩
  | lit hsource htarget =>
      subst_vars
      intro _ _ _
      trivial
  | @fnPtr Ξ Ξ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hsource htarget hfresh hΞ' hlen hlen'
      hends hclose hend₀ hτ'₀ hC' ihs ih =>
      subst_vars
      intro Γ havoid h
      simp only [BCValueAllFrozenDeep] at h ⊢
      have havoid' : ∀ α ∈ (BC.LftCtx.freezeWith Γ βs).frozen,
          BC.LftLive (Ξ.addLives βs) α := by
        intro α hα
        rcases Finset.mem_union.mp hα with hα | hα
        · exact BC.LftLive.addLives_iff.mpr (Or.inl (havoid α hα))
        · exact BC.LftLive.addLives_iff.mpr (Or.inr (List.mem_toFinset.mp hα))
      refine ⟨fun α hα => ?_, fun σ hσ => ?_,
        BCValueAllFrozenDeep.closeLft _ 0 (ih havoid' (BCValueAllFrozenDeep.openLft τ₀ 0 h.2.2))⟩
      · obtain ⟨hα, hn⟩ := BC.LftVarConstraint.lifetimes_closeLft hα
        have hα := BC.endConstraints_lifetimes_subset hα
        rcases BC.LftVarConstraint.lifetimes_openLft hα with hα | hα
        · exact h.1 α hα
        · exact (hn hα).elim
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hσ
        rw [hclose k (by omega)]
        exact BCValueAllFrozenDeep.closeLft _ 0 (ihs k (by omega) havoid'
          (BCValueAllFrozenDeep.openLft _ 0 (h.2.1 _ (List.getElem_mem (by omega)))))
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
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
        rw [hαs i (by omega)]
        have hfz := hfrozen.1 _ (List.getElem_mem (by omega : i < αs.length))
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
  | mutBorrowDead hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | mutBorrowLive hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      exact ⟨hfrozen.1, ihp havoid hfrozen.2.1, ihc havoid hfrozen.2.2⟩
  | shrBorrowDead hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | mutLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | shrLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen
      exact absurd hmem (LftFrozenOrBound.not_dead havoid hfrozen.1)
  | shrBorrowLive hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      exact ⟨hfrozen.1, ih havoid hfrozen.2⟩
  | mutLoanLive hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      exact ⟨hfrozen.1, ih havoid hfrozen.2⟩
  | shrLoanLive hsource htarget hmem hinner ih =>
      subst_vars
      intro Γ havoid hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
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
    ∀ {τ τ' : BC.Value}, BC.Value.EndLifetimes D Ξ τ τ' →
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
      refine BCValueAllFrozenDeep.mapOptNoLayout (fun α hα => ?_) (by simp) _
        (hfrozen.1 _ (List.getElem_mem (by omega)))
      have hnd : ¬ BC.LftDead Ξ (BC.LftVar.ofOpt α) := by
        intro hmem
        cases α with
        | none => exact hα
        | some β => exact hmem.not_live (havoid β hα)
      simp only [BC.LftVar.monadLift_eq_ofOpt, hnd, if_false]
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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc₀ hfrozen.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc hfrozen.2.2.2.2⟩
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
  | deadShrBorrow hsource htarget htype₀ htype =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype hfrozen.2.2⟩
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
  | adt hsource htarget hlenα hαs hlenτ' hτ' hlenυ hcomponents ih =>
      rename_i βs βs' τs' ρs' υs υs'
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      obtain ⟨lfts, he, hlfts, hargs⟩ := hfrozen.2 trivial
      have he' : βs = lfts := Option.some.inj he
      subst lfts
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
          unfold BorrowCheck.BC.LftCtx.endLftFree
          exact if_neg (fun hd => BC.LftDead.not_live (α := γ) hd (havoid γ hfz))
      refine ⟨βs', rfl, ?_, ?_⟩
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


/-- Valid types are closed outside their layout annotations. -/
private theorem lcvs_of_valid {Γ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) : ∀ τ ∈ τs, τ.LCv [] :=
  fun τ hτ => (h τ hτ).toLCv

private theorem subtypeSequence.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) :
    ∀ {τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      subtypeSequence D Δ Γ Α τ_f τs →
      BC.Value.WellFormedL D Δ.toBC τ_f → τ_f.LCv [] → (∀ τ ∈ τs, τ.LCv []) →
      τ_f.EndLifetimes D Ξ τ'_f →
      List.Forall₂ (BC.Value.EndLifetimes D Ξ) τs τs' →
      subtypeSequence D Δ Γ' Α τ'_f τs' := by
  intro τ_f τ'_f τs τs' hseq hwf hlf hls hf hs
  induction hs generalizing τ_f τ'_f with
  | nil =>
      trivial
  | @cons τ τ' τs τs' hτ htail ih =>
      have hlτ := hls τ List.mem_cons_self
      exact ⟨Subtype.endLifetimesCtx_alphaRec hD hctx hΑ hseq.1 hwf hf hτ hlf hlτ,
        ih hseq.2 ((BC.Subtype.wellFormedL_compat hD hseq.1).1.mp hwf) hlτ
          (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hτ⟩

/-- Ending the lifetimes of a list of well-formed BC types yields well-formed
    BC types. -/
private theorem BCValues.wellFormed_endLifetimes {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Ξ : BC.LftCtx}
    {τs τs' : List BC.Value}
    (hs : List.Forall₂ (BC.Value.EndLifetimes D Ξ) τs τs')
    (hwf : ∀ τ ∈ τs, BC.Value.WellFormedL D Δ τ) :
    ∀ τ ∈ τs', BC.Value.WellFormedL D Δ τ := by
  induction hs with
  | nil => intro τ hτ; simp at hτ
  | @cons σ σ' σs σs' hσ _ ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact (hσ.wellFormedL_iff hD).mp (hwf σ (by simp))
      · exact ih (fun ρ hρ => hwf ρ (by simp [hρ])) τ hmem
private theorem BC.endLifetime_eq_self'
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    (hα : BC.LftLiveOpt Ξ α) :
    BC.LftCtx.endLft Ξ α = α :=
  BorrowCheck.BC.LftCtx.endLft_eq_self hα

private theorem BC.endLifetime_free_eq_self
    {Ξ : BC.LftCtx} {a : Lifetime}
    (h : BC.LftLive Ξ a) :
    BC.LftCtx.endLft Ξ (some (BC.LftVar.free a)) = some (BC.LftVar.free a) :=
  BorrowCheck.BC.LftCtx.endLft_eq_self h

private theorem BC.endLifetime_ofOpt_eq_self
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftLiveOpt Ξ (do let a ← α; pure (BC.LftVar.free a))) :
    BC.LftCtx.endLft Ξ (BC.LftVar.ofOpt α) = BC.LftVar.ofOpt α := by
  rw [BC.LftVar.monadLift_eq_ofOpt] at h
  exact BorrowCheck.BC.LftCtx.endLft_eq_self h

private theorem SharedEndCtx.terminal
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hctx : BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) (Γ.killSet Alpha)) :
    SharedEndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) (Γ.killSet Alpha) where
  endCtx := hctx
  endedDead := by
    intro α hα
    exact hα

/-- The BC view of an ADT whose lifetime arguments come from an LLBCα value. -/
private theorem lcv_adt_coe {Γ : BC.LftCtx} {T : String} {βs : List (Option Lifetime)}
    {f : Option Lifetime → Option BC.LftVar} (hf : ∀ a, BC.LftVar.ClosedIn [] (f a))
    {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    (BC.Value.adt T (do let a ← βs; pure (f a)) τs).LCv [] := by
  simp only [BC.Value.LCv, BC.Values.LCv_iff]
  refine ⟨fun α hα => ?_, fun τ hτ => (h τ hτ).toLCv⟩
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def,
    List.mem_singleton] at hα
  obtain ⟨a, -, rfl⟩ := hα
  exact hf a

/-- The field values of a valid ADT value are valid. -/
private theorem Value.AllValidLifetimes.adt_vs {Γ : BC.LftCtx} {T : String} {n : Nat}
    {b : Bool} {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : (Value.adt T n b αs τs vs).AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h
  | some αs => exact h.2.2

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
    {Γ₀ Γ₁ Ξ Γv : BC.LftCtx}
    (hD : D.WellFormed)
    (hctx : BC.EndCtx Γ₀ Γ₁ Ξ) :
    ∀ {v v' : Value},
      v.EndLifetimes D Ξ v' →
      ∀ {Α : BC.LftSet} {inside : Bool},
        Forgettable D Δ Γ₀ Α inside v →
        v.noLifetimeFor Ξ →
        v.BCWellFormed D Δ → v.AllValidLifetimes Γv →
        (∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) →
        Forgettable D Δ Γ₁ Α inside v' := by
  intro v v' hend
  have hΑempty : ∀ β ∈ (∅ : BC.LftSet), BC.LftCtx.endLft Ξ β = β :=
    fun _ hβ => absurd hβ (by simp)
  induction hend with
  | ifThenElse hs ht hi hi₀ ho ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv hfi hfo =>
          cases hv
          exact .ifThenElse rfl (ih hfi hnone hwf.1 hvv.1 hΑ)
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hfo hwf.2.1 ho)
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | @resLoan source target current current' res vis ℓ α₀ β₀ α β p p' f f' ts ts'
      hs ht hp hc hf hn hseq ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | resLoan hv htype hfc hfl =>
          cases hv
          have hk := hctx.kill α
          rw [BC.endLifetime_eq_self' hnone.2.1] at hk
          have hlw := BC.Value.WellFormedL.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2
          refine .resLoan rfl ?_ (ih hfc hnone.2.2.2.2 hwf.2.1 hvv.2.2.2.2.1 hΑempty) ?_
          · exact Subtype.endLifetimesCtx_alphaRec hD hk hΑempty htype hwf.2.1.toBC
              (hc.toBC hnone.2.2.2.2) hp
          · exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hfl
              (BC.Value.WellFormedL.mutLoan_iff.mpr hlw)
              (.mutLoan_valid hnone.2.2.2.1 (latestFuture.endLifetimes hf hn hseq))
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | resBorrow hv hbc =>
          cases hv
          have hlw := BC.Value.WellFormedL.latestFuture hwf.2.1 hwf.2.2.2
          have hwhole := hwf.1
          have hcomp : BC.Compat D f (latestFuture p ts) := by
            cases res with
            | false =>
                simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff] at hwhole
                exact hwhole.1
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.resBorrow_iff] at hwhole
                exact hwhole.1.symm
          refine .resBorrow rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
            (.mutBorrow_valid hnone.2.2.2 hf (latestFuture.endLifetimes hp hn hseq)))
          exact BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hcomp, hwf.2.2.1, hlw⟩
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | cyclicResLoan hs ht hf hn hseq hc ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | cyclicResLoan hv hbc =>
          cases hv
          have hlw := BC.Value.WellFormedL.latestFuture hwf.2.2.1 hwf.2.2.2
          exact .cyclicResLoan rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (BC.Value.WellFormedL.mutLoan_iff.mpr hlw)
            (.mutLoan_valid hnone.2.1 (latestFuture.endLifetimes hf hn hseq)))
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | cyclicResBorrow hv hbc =>
        -- REQUEST (LLBCA/Proofs/WellFormed.lean:2658): the `cyclicResBorrow` clause of the proof-only
        -- `Value.BCWellFormed` is a `sorry` placeholder upstream, so `hwf` is unusable here.
        sorry
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | activatedResLoan hs ht hp hc hf hi ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | activatedResLoan hv hbc hfi =>
        -- REQUEST (LLBCA/Proofs/WellFormed.lean:2658): the `activatedResLoan` clause of the proof-only
        -- `Value.BCWellFormed` is a `sorry` placeholder upstream, so `hwf` is unusable here.
        sorry
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | activatedResBorrow hs ht hp hf hi ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv hbc hfi =>
          cases hv
          refine .activatedResBorrow rfl ?_ (ih hfi hnone.2.2 hwf.2 hvv.2.2.1 hΑ)
          exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (by simpa only [Value.toBC] using hwf.1)
            (.resBorrow rfl rfl (BC.endLifetime_eq_self' hnone.1).symm
              (BC.endLifetime_eq_self' hnone.2.1).symm hp hf)
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | lit hsource htarget =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      exact .lit rfl
  | fnPtr hsource htarget _ hτ =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      exact .fnPtr rfl
  | var hsource htarget hinner ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      cases hforget with
      | var hv hty =>
          cases hv
          exact .var rfl hty
      | _ => simp only [reduceCtorEq] at *
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i vs vs'
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      cases hforget with
      | tuple hv hcomp =>
          cases hv
          refine .tuple rfl (fun i hi => ?_)
          have hiSource : i < vs.length := by omega
          exact ih i hiSource (hcomp i hiSource)
            (hnone _ (List.getElem_mem hiSource))
            (Values.BCWellFormed.get hwf i hiSource) (Values.AllValidLifetimes.get hvv i hiSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | mutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ α₀ α τ_f τ'_f τs τs'
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | mutLoan hv hbc =>
          cases hv
          have hlatestWf :
              BC.Value.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.1
            · exact hwf.2 _ hmem
          refine .mutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid (α := some α) hnone.2
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Value.WellFormedL.mutLoan_iff.mpr hlatestWf
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hsource htarget hpin hp hcurrent ih =>
      rename_i current current' ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | mutBorrow hv hsub hinner =>
        -- REQUEST (LLBCA/Proofs/WellFormed.lean:2658): the `mutBorrow` clause of the proof-only
        -- `Value.BCWellFormed` is a `sorry` placeholder upstream, so `hwf` is unusable here.
        sorry
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | deadMutBorrow hv hbc =>
          cases hv
          have hwfmb :
              BC.Value.WellFormedL D Δ.toBC (BC.Value.mutBorrow α τ_p τ_c) :=
            BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwf.1, hwf.2.1, hwf.2.2.1⟩
          exact .deadMutBorrow rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc hwfmb
              (BC.Value.EndLifetimes.mutBorrow_valid hnone hp hc))
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ α τ_f τ'_f τs τs'
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | cyclicMutLoan hv hbc =>
          cases hv
          have hlatestWf :
              BC.Value.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.1
            · exact hwf.2 _ hmem
          refine .cyclicMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid hnone
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Value.WellFormedL.mutLoan_iff.mpr hlatestWf
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent ih =>
      rename_i current current' ℓ β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | cyclicMutBorrow hv hsub hbc =>
          cases hv
          exact .cyclicMutBorrow rfl
            (Subtype.endLifetimesCtx_alphaRec hD hctx hΑempty hsub
              hwf.2.2.1 hc hp)
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
              hwf.2.2.1 hc)
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      rename_i current current' α₀ α τ_f τ'_f τs τs'
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | virtualMutLoan hv hbc hinner =>
          cases hv
          have hlatestWf :
              BC.Value.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.2.1
            · exact hwf.2.2 _ hmem
          refine .virtualMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid (α := some α) hnone.2.1
                (latestFuture.endLifetimes hf hlen hs)))
            (ih hinner hnone.2.2 hwf.1 hvv.2.2.1 hΑ)
          exact BC.Value.WellFormedL.mutLoan_iff.mpr hlatestWf
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hsource htarget hinner ih =>
      rename_i current current' α
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | fakeMutLoan hv hguard hinner' =>
          cases hv
          refine .fakeMutLoan rfl ?_ (ih hinner' hnone.2 hwf hvv.2 hΑ)
          rcases hguard with hin | hdead
          · exact Or.inl hin
          · refine Or.inr ?_
            have hd := hctx.lftDead hdead
            rwa [BC.endLifetime_eq_self' hnone.1] at hd
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hsource htarget hinner ih =>
      rename_i current current' vis ℓ α
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | shrLoan hv hguard hinner' =>
          cases hv
          refine .shrLoan rfl (fun hvis => ?_) (ih hinner' hnone.2 hwf hvv.2 hΑ)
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
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      exact .shrBorrow rfl
  | deadShrBorrow hsource htarget hτ₀ hτ =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      exact .deadShrBorrow rfl
  | box hsource htarget hinner ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | box hv hinner' =>
          cases hv
          exact .box rfl (ih hinner' hnone hwf hvv hΑ)
      | _ => simp only [reduceCtorEq] at *
  | adt hsource htarget hlenα hαs hlenτ hτ hlenυ hυ ih =>
      rename_i T n αs αs' τs ρs υs υs'
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | adt hv hd hshape hlenτ' hm hlenvs hcons hfields =>
          cases hv
          obtain ⟨lfts, he, hα, hbc⟩ := hcons rfl
          have he' : αs = lfts := Option.some.inj he
          subst lfts
          have hwfHeader : BC.Value.WellFormedL D Δ.toBC (.adt T αs τs) := by
            obtain ⟨Td, hd', _, hα', ht, _⟩ := hwf.1
            exact BC.Value.WellFormedL.adt_iff.mpr
              ⟨⟨Td, hd', by simpa using (hα' αs rfl).symm, ht.symm⟩, hwf.2.1⟩
          refine .adt rfl hd (by simp) (hlenτ'.trans hlenτ) hm ?_ ?_ ?_
          · rw [← hlenυ]; exact hlenvs
          · intro _
            refine ⟨αs', rfl, by rw [← hlenα]; exact hα, ?_⟩
            refine Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc hwfHeader
              (BC.Value.EndLifetimes.adt rfl rfl (by simpa using hlenα) ?_ hlenτ hτ)
              (lcv_adt_coe (f := BC.LftVar.ofOpt) (fun a => lftVar_LC_ofOpt a []) hvv.2.1)
            have hm : ∀ {β : Type} (f : Option Lifetime → β) (l : List (Option Lifetime)),
                (l >>= fun a => pure (f a)) = l.map f := by
              intro β f l
              induction l with
              | nil => rfl
              | cons a l ih => rw [List.map_cons, ← ih]; rfl
            intro i hi
            simp only [hm, List.length_map] at hi ⊢
            simp only [List.getElem_map, hαs i hi]
            simp only [BC.LftCtx.endLftFree, BC.LftCtx.endLft]
            split_ifs <;> simp_all [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt]
          · intro k hk
            have hkSource : k < υs.length := by omega
            exact ih k hkSource (hfields k hkSource)
              (hnone _ (List.getElem_mem hkSource))
              (Values.BCWellFormed.get hwf.2.2 k hkSource) (Values.AllValidLifetimes.get hvv.adt_vs k hkSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | cons hsource htarget hlenτ hcompat hlenυ hυ ih =>
      rename_i υs υs'
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | adt hv hd hshape hlenArgs hm hlenvs hfolded hfields =>
          cases hv
          refine .adt rfl hd (by simp) (hlenArgs.trans hlenτ) hm ?_ ?_ ?_
          · rw [← hlenυ]; exact hlenvs
          · intro hfalse
            cases hfalse
          · intro k hk
            have hkSource : k < υs.length := by omega
            exact ih k hkSource (hfields k hkSource)
              (hnone _ (List.getElem_mem hkSource))
              (Values.BCWellFormed.get hwf.2.2 k hkSource) (Values.AllValidLifetimes.get hvv.adt_vs k hkSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | botNone hsource htarget hcompat =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      exact .bot rfl
  | botSome hsource htarget hinner hcompat ih =>
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      exact .bot rfl

private theorem Forgettable.endLifetimesTerminal {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    {inside : Bool}
    {v v' : Value}
    {Α : BC.LftSet}
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft (Γ.killSet Alpha) β = β)
    (hwfv : v.BCWellFormed D Δ)
    (hnone : v.noLifetimeFor (Γ.killSet Alpha))
    (hforget : Forgettable D Δ (Γ.killSet Alpha) Α
      inside v)
    (hend : v.EndLifetimes D (Γ.killSet Alpha) v') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    Forgettable D Δ (Γ.endLifetimes Alpha) Α
      inside v' := by
  exact Forgettable.endLifetimesStructural hD
    (LftCtxWellFormed.endLifetimesCtx (Γ := Γ) (Alpha := Alpha))
    hend hforget hnone hwfv hvv hΑ

/-- Final metadata normalization keeps the already killed context exactly. -/
private theorem BC.Ctx.Le.endLifetimes_killSet {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} :
    BC.Ctx.Le (Γ.endLifetimes Alpha) (Γ.killSet Alpha) :=
  BC.Ctx.Le.refl (Γ.killSet Alpha)

/-- A set without bound members is covered by its members valid in `Γ`, up to
    dead lifetimes. -/
private theorem BC.LftSet.dead_or_le_validIn (Γ : BC.LftCtx) {Α : BC.LftSet}
    (hΑ : ∀ β ∈ Α, ∀ b, β ≠ some (BC.LftVar.bound b)) :
    ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ BC.LftSet.validIn Γ Α, BC.LftLe Γ β γ := by
  intro β hβ
  by_cases hl : BC.LftLiveOpt Γ β
  case pos => exact .inr ⟨β, BC.LftSet.mem_validIn.mpr ⟨hβ, hl⟩, BC.LftLe.refl rfl⟩
  case neg =>
    rcases β with _ | a | b
    · exact (hl trivial).elim
    · exact .inl (.mem hl)
    · exact (hΑ _ hβ b rfl).elim

/-- A set of lifetimes valid in some context has no bound member. -/
private theorem BC.LftSet.unbound_of_liveOpt {Γ : BC.LftCtx} {Α : BC.LftSet}
    (h : ∀ γ ∈ Α, BC.LftLiveOpt Γ γ) : ∀ β ∈ Α, ∀ b, β ≠ some (BC.LftVar.bound b) := by
  intro β hβ b hb
  subst hb
  exact h _ hβ


/-- Ending lifetimes preserves the well-formedness of a function pointer: the
    context is unchanged (`Γ.endLifetimes Alpha` is `Γ.killSet Alpha`), the type
    arguments' dead lifetimes become `∅`, the generic signature is ended
    accordingly (`DeclCtx.fnSig_endLifetimes`, the witness `κ^?⃗` ending to
    `end(κ^?⃗)`), shared subtyping is transported
    across the ending (`BC.SharedSubtype.endLifetimesRec`), and the conditions (*)
    hold for the ended instantiation (`FnPtrStar.endDead`; ending twice is
    ending once). -/
private theorem Value.WellFormed.fnPtr_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Value}
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hτ : BC.Value.EndLifetimes D (Γ.killSet Alpha) τ_fn τ'_fn)
    (hτ₀ : BC.Value.EndLifetimes D (Γ.killSet Alpha) τ_fn_0 τ'_fn_0) {Γv : BC.LftCtx}
    (hvv : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γv) :
    (Value.fnPtr f (τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha))) τ'_fn
      τ'_fn_0).WellFormed D Δ (Γ.endLifetimes Alpha) Α allowDead := by
  -- RULE-CHANGE REQUEST 1 (reports/par-D-journal.md): not provable as stated — the
  -- invariant asks `BC.Value.WellFormed τ'_fn` (closed), but `hτ` is an arbitrary BC
  -- ending, whose `End-Bottom` steps may produce non-closed annotations. The old proof
  -- (105 lines, 521c16ae) also predates the new `FnPtr` well-formedness clause (fresh `β⃗`,
  -- `sig β⃗ κ⃗ τ⃗`), to be re-done once the rule is settled.
  sorry

private theorem Value.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    (htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ →
      τ.AllFrozen (Γ.killSet Alpha)) :
    ∀ {v v' : Value} {Α : BC.LftSet} {allowDead : Bool},
      (∀ β ∈ Α, BC.LftCtx.endLft (Γ.killSet Alpha) β = β) →
      v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead →
      v.noLifetimeFor (Γ.killSet Alpha) →
      v.AllValidLifetimes Γ₀ →
      v.EndLifetimes D (Γ.killSet Alpha) v' →
      v'.WellFormed D Δ (Γ.endLifetimes Alpha) Α allowDead := by
  -- RULE-CHANGE REQUEST (reports/par-D-journal.md, "End of stored types loses closedness"):
  -- false as stated. `EndValue-MutLoan` (and the other LLBCα rules ending a stored BC type)
  -- uses BC `End`, whose `End-Bottom` accepts any `Compat`ible annotation, and `Compat`
  -- does not constrain borrow lifetimes: `bot(&∅ T) ⇝ bot(&'⟨0,0⟩ T)` is an ending whose
  -- target is not `closed`, so the target loan violates the `BC.Value.WellFormed τ_f`
  -- conjunct of the invariant (`BC.Value.WellFormed` = `Closed` ∧ `WellFormedL`). The old
  -- proof (structural `WellFormedRec`) also relies on the removed
  -- `TrivEquivalent.of_endLifetimes_noLifetime`/`AllFrozen.noLifetimeFor`.
  sorry
private theorem Value.EndLifetimes.mutLoan_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.EndLifetimes D Ξ
      (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ σ_f σs,
      v = .mutLoan vis ℓ α₀ α σ_f σs ∧
      σ_f.EndLifetimes D Ξ τ_f ∧
      List.Forall₂ (BC.Value.EndLifetimes D Ξ)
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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrow hsource htarget hτ₀ hτ => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resLoan_right_inv {Ξ : BC.LftCtx} {v current : Value}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value}
    (h : v.EndLifetimes D Ξ (.resLoan res ℓ a₀ α p current vis b₀ β f ts)) :
    ∃ p₀ f₀ ts₀ c₀, v = .resLoan res ℓ a₀ α p₀ c₀ vis b₀ β f₀ ts₀ ∧
      p₀.EndLifetimes D Ξ p ∧ f₀.EndLifetimes D Ξ f ∧
      List.Forall₂ (BC.Value.EndLifetimes D Ξ) ts₀ ts ∧ c₀.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hs ht hp hc hf hn hseq =>
      cases ht
      exact ⟨_, _, _, _, hs, hp, hf, List.Forall₂.of_get hn hseq, hc⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrow hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrow hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

private theorem Value.EndLifetimes.resBorrow_right_inv {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p g f : BC.Value} {ts : List BC.Value}
    (h : v.EndLifetimes D Ξ (.resBorrow res_b ℓ a₀ α p ts b₀ β g f)) :
    ∃ p₀ g₀ f₀ ts₀, v = .resBorrow res_b ℓ a₀ α p₀ ts₀ b₀ β g₀ f₀ ∧
      p₀.EndLifetimes D Ξ p ∧ g₀.EndLifetimes D Ξ g ∧ f₀.EndLifetimes D Ξ f ∧
      List.Forall₂ (BC.Value.EndLifetimes D Ξ) ts₀ ts := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      cases ht
      exact ⟨_, _, _, _, hs, hp, hf₀, hf, List.Forall₂.of_get hn hseq⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrow hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrow hs ht | resLoan hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

private theorem Value.EndLifetimes.cyclicResLoan_right_inv {Ξ : BC.LftCtx} {v current : Value}
    {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (h : v.EndLifetimes D Ξ (.cyclicResLoan vis ℓ Α_c b₀ β f ts current)) :
    ∃ A₀ f₀ ts₀ c₀, v = .cyclicResLoan vis ℓ A₀ b₀ β f₀ ts₀ c₀ ∧
      Α_c = BC.LftSet.validIn Ξ A₀ ∧ f₀.EndLifetimes D Ξ f ∧ List.Forall₂ (BC.Value.EndLifetimes D Ξ) ts₀ ts ∧
      c₀.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | cyclicResLoan hs ht hf hn hseq hc =>
      cases ht
      exact ⟨_, _, _, _, hs, rfl, hf, List.Forall₂.of_get hn hseq, hc⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrow hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrow hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

private theorem Value.EndLifetimes.cyclicResBorrow_right_inv {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime} {p g f : BC.Value}
    {ts : List BC.Value}
    (h : v.EndLifetimes D Ξ (.cyclicResBorrow ℓ Α_c b₀ β g f p ts)) :
    ∃ A₀ p₀ g₀ f₀ ts₀, v = .cyclicResBorrow ℓ A₀ b₀ β g₀ f₀ p₀ ts₀ ∧
      Α_c = BC.LftSet.validIn Ξ A₀ ∧ p₀.EndLifetimes D Ξ p ∧ g₀.EndLifetimes D Ξ g ∧
      f₀.EndLifetimes D Ξ f ∧ List.Forall₂ (BC.Value.EndLifetimes D Ξ) ts₀ ts := by
  cases h with
  | ifThenElse hs ht => cases ht
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      cases ht
      exact ⟨_, _, _, _, _, hs, rfl, hp, hf₀, hf, List.Forall₂.of_get hn hseq⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrow hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrow hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

private theorem Value.EndLifetimes.mutBorrow_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrow hsource htarget hτ₀ hτ => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | cons =>
      simp only [reduceCtorEq] at *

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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrow hsource htarget hτ₀ hτ => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.shrBorrow_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | deadShrBorrow hsource htarget hτ₀ hτ => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.EndLifetimes D Ξ
      (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ A₀ σ_f σs,
      v = .cyclicMutLoan vis ℓ A₀ α σ_f σs ∧ Α_c = BC.LftSet.validIn Ξ A₀ ∧
      σ_f.EndLifetimes D Ξ τ_f ∧
      List.Forall₂ (BC.Value.EndLifetimes D Ξ)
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
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc => cases htarget
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrow hsource htarget hτ₀ hτ => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | cons =>
      simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_right_inv
    {Ξ : BC.LftCtx} {v : Value}
    {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {current : Value}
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
  | lit hsource htarget => cases htarget
  | tuple hsource htarget hlen hcomponents => cases htarget
  | mutLoan hsource htarget hf hlen hs => cases htarget
  | mutBorrow hsource htarget hpin hp hc => cases htarget
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc => cases htarget
  | cyclicMutLoan hsource htarget hf hlen hs => cases htarget
  | virtualMutLoan hsource htarget hinner hf hlen hs => cases htarget
  | fakeMutLoan hsource htarget hinner => cases htarget
  | shrLoan hsource htarget hinner => cases htarget
  | shrBorrow hsource htarget h₀ hτ => cases htarget
  | deadShrBorrow hsource htarget hτ₀ hτ => cases htarget
  | box hsource htarget hinner => cases htarget
  | botNone hsource htarget => cases htarget
  | botSome hsource htarget hinner => cases htarget
  | adt | cons =>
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
  | adt => subst_vars; rfl
  | cons => subst_vars; rfl
  | mutLoan => subst_vars; rfl
  | mutBorrow => subst_vars; rfl
  | deadMutBorrow => subst_vars; rfl
  | cyclicMutLoan => subst_vars; rfl
  | cyclicMutBorrow => subst_vars; rfl
  | virtualMutLoan => subst_vars; rfl
  | fakeMutLoan => subst_vars; rfl
  | shrLoan => subst_vars; rfl
  | shrBorrow => subst_vars; rfl
  | deadShrBorrow => subst_vars; rfl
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
  | adt => subst_vars; rfl
  | cons => subst_vars; rfl
  | mutLoan => subst_vars; rfl
  | mutBorrow => subst_vars; rfl
  | deadMutBorrow => subst_vars; rfl
  | cyclicMutLoan => subst_vars; rfl
  | cyclicMutBorrow => subst_vars; rfl
  | virtualMutLoan => subst_vars; rfl
  | fakeMutLoan => subst_vars; rfl
  | shrLoan => subst_vars; rfl
  | shrBorrow => subst_vars; rfl
  | deadShrBorrow => subst_vars; rfl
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
  | @fieldAdt _ _ component T n? cons αs τs values index _ Q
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
    v.noLifetimeFor Ξ := by
  cases hread with
  | base hlook hvalue =>
      obtain ⟨p, hp, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      exact Value.noLifetimeFor_read
        (hnone p (List.mem_of_getElem? hp)) hvalue

private theorem Env.EndLifetimes.bindingsWf {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hvalid : Env.AllValidLifetimes Γ₀ Ω)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    ∀ p ∈ Ω'.bindings,
      p.2.WellFormed D Δ (Γ.endLifetimes Alpha) ∅ allowDead := by
  have hDwf := hwf.declsWf
  have hwfb := hwf.bindingsWf
  have htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ →
      τ.AllFrozen (Γ.killSet Alpha) :=
    hwf.tyVarsWf.frozen
  clear hwf
  unfold Env.noLifetimeFor at hnone
  unfold Env.AllValidLifetimes at hvalid
  unfold Env.EndLifetimes at hend
  obtain ⟨-, hend⟩ := hend
  generalize Ω.bindings = bindings at hwfb hnone hvalid hend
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
          (fun _ hβ => absurd hβ (by simp))
          (hwfb p (by simp))
          (hnone p (by simp)) (hvalid p (by simp)) hhead.2
      · exact ih
          (fun q hq => hwfb q (by simp [hq]))
          (fun q hq => hnone q (by simp [hq]))
          (fun q hq => hvalid q (by simp [hq]))
          hp'

def Capa.NoLifetimeFor
    (Ξ : BC.LftCtx) : Capa → Prop
  | .deref α => BC.LftLive Ξ α
  | _ => True


private theorem PlaceEval.endLifetimes
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hctx : BC.EndCtx (Γ.killSet Alpha)
      (Γ.endLifetimes Alpha) (Γ.killSet Alpha))
    (henv : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hnoneEnv : Ω.noLifetimeFor (Γ.killSet Alpha))
    {π π' : Path} {v v' out : Value}
    {P : Projs} {k : Capa}
    (hpe : PlaceEval (Γ.killSet Alpha) Ω
      π v P k out π')
    (hendv : v.EndLifetimes D (Γ.killSet Alpha) v')
    (hnone : v.noLifetimeFor (Γ.killSet Alpha))
    (hk : k.NoLifetimeFor (Γ.killSet Alpha)) :
    ∃ out',
      PlaceEval (Γ.endLifetimes Alpha) Ω'
        π v' P k out' π' ∧
      out.EndLifetimes D (Γ.killSet Alpha) out' := by
  induction hpe generalizing v' with
  | ifThenElse hv hi ih =>
      subst hv
      cases hendv with
      | ifThenElse hs ht hchild hother =>
          cases hs
          subst v'
          simp only [Value.noLifetimeFor] at hnone
          obtain ⟨out', he, hend⟩ := ih hchild hnone hk
          exact ⟨out', .ifThenElse rfl he, hend⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resLoan hs | resBorrow hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResLoan hs | cyclicResBorrow hs | box hs | adt hs | cons hs
      | botNone hs | botSome hs | fnPtr hs => cases hs
  | enterReservedLoan hv hcap hi ih =>
      subst hv
      cases hendv with
      | ifThenElse hs => cases hs
      | resLoan hs ht hp hc hf hn hseq =>
          cases hs
          subst v'
          simp only [Value.noLifetimeFor] at hnone
          obtain ⟨out', he, hend⟩ := ih hc hnone.2.2.2.2 hk
          exact ⟨out', .enterReservedLoan rfl hcap he, hend⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
  | enterActivatedResLoan hv hi ih =>
      subst hv
      cases hendv with
      | ifThenElse hs => cases hs
      | activatedResLoan hs ht hp hc hf hv =>
          cases hs
          subst v'
          simp only [Value.noLifetimeFor] at hnone
          obtain ⟨out', he, hend⟩ := ih hv hnone.2.2 hk
          exact ⟨out', .enterActivatedResLoan rfl he, hend⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      cases hendv with
      | ifThenElse hs => cases hs
      | activatedResBorrow hs ht hp hf hv =>
          cases hs
          subst v'
          simp only [Value.noLifetimeFor] at hnone
          obtain ⟨out', he, hend⟩ := ih hv hnone.2.2 hk
          exact ⟨out', .enterActivatedResBorrow rfl he, hend⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
  | cyclicResBorrow hv hP hcap hl hi ih =>
      subst hv
      cases hendv with
      | ifThenElse hs => cases hs
      | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
          cases hs
          subst v'
          obtain ⟨loan', hl', hendLoan⟩ := henv.read hl
          cases hendLoan with
          | ifThenElse hs => cases hs
          | cyclicResLoan hs ht hf hn hseq hc =>
              cases hs
              subst loan'
              have hnl := Env.noLifetimeFor_read hnoneEnv hl
              simp only [Value.noLifetimeFor] at hnl
              obtain ⟨out', he, hend⟩ := ih hc hnl.2.2 hk
              exact ⟨out', .cyclicResBorrow rfl hP hcap hl' he, hend⟩
          | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
          | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
          | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
          | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
          | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResLoan hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
  | base hP hout =>
      subst hP
      subst hout
      exact ⟨v', .base rfl rfl, hendv⟩
  | derefBox hv hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | box hsource htarget hendInner =>
          cases hsource
          subst_vars
          obtain ⟨out', hpe', hendOut⟩ :=
            ih hendInner hnone hk
          exact ⟨out', .derefBox rfl rfl hpe', hendOut⟩
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hallow hinner ih =>
      subst hv
      subst hP
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | mutBorrow hsource htarget hpin hp hcurrent =>
          cases hsource
          subst_vars
          obtain ⟨out', hpe', hendOut⟩ :=
            ih hcurrent hnone.2.2 hk
          exact ⟨out',
            .derefMutBorrow rfl rfl hallow hpe', hendOut⟩
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrowDerefCapa hv hP hkEq hle hinner ih =>
      subst hv
      rename_i π₀ πout current out₀ ℓ α₀ γ α
        τ_p_0 τ_p P₀ Q k₀
      subst hP
      subst hkEq
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | mutBorrow hsource htarget hpin hp hcurrent =>
          cases hsource
          subst_vars
          have hle' := hctx.lftLe hle
          have hγ : BC.LftLiveOpt (Γ.killSet Alpha) (some γ) := hk
          have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
          rw [BC.endLifetime_ofOpt_eq_self (α := some γ) hγ,
            BC.endLifetime_ofOpt_eq_self (α := some α₀) hα₀] at hle'
          obtain ⟨out', hpe', hendOut⟩ :=
            ih hcurrent hnone.2.2 hk
          exact ⟨out',
            .derefMutBorrowDerefCapa rfl rfl rfl hle' hpe',
            hendOut⟩
      | _ => simp only [reduceCtorEq] at *
  | derefShrBorrow hv hloan hallow hinner ih =>
      subst hv
      rename_i π₀ πloan πout vl out₀ ℓ α₀
        τ₀ α β τ vis P' k₀
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | shrBorrow hsource htarget h₀ hτ =>
        cases hsource
        subst_vars
        obtain ⟨loan', hloan', hendLoan⟩ :=
          henv.read hloan
        cases hendLoan with
        | shrLoan hsourceLoan htargetLoan hvl =>
            cases hsourceLoan
            subst_vars
            have hallow' :
                k₀ = .immut ∨
                  ∃ γ, k₀ = .deref γ ∧
                    BC.LftLe (Γ.endLifetimes Alpha) γ α₀ := by
              rcases hallow with himmut | ⟨γ, hkγ, hle⟩
              · exact Or.inl himmut
              · have hle' := hctx.lftLe hle
                have hγ : BC.LftLiveOpt (Γ.killSet Alpha) (some γ) := by
                  subst hkγ
                  exact hk
                have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
                rw [BC.endLifetime_ofOpt_eq_self (α := some γ) hγ,
                  BC.endLifetime_ofOpt_eq_self (α := some α₀) hα₀] at hle'
                exact Or.inr ⟨γ, hkγ, hle'⟩
            have hloanNone :=
              Env.noLifetimeFor_read hnoneEnv hloan
            simp only [Value.noLifetimeFor] at hloanNone
            obtain ⟨out', hpe', hendOut⟩ :=
              ih hvl hloanNone.2 hk
            exact ⟨out',
              .derefShrBorrow rfl hloan' hallow' hpe',
              hendOut⟩
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | enterSharedLoan hv hnotMut hinner ih =>
      subst hv
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | shrLoan hsource htarget hendInner =>
          cases hsource
          subst_vars
          obtain ⟨out', hpe', hendOut⟩ :=
            ih hendInner hnone.2 hk
          exact ⟨out',
            .enterSharedLoan rfl hnotMut hpe', hendOut⟩
      | _ => simp only [reduceCtorEq] at *
  | enterVirtualMutLoan hv hallow hinner ih =>
      subst hv
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | virtualMutLoan hsource htarget hendInner hf hlen hs =>
          cases hsource
          subst_vars
          obtain ⟨out', hpe', hendOut⟩ :=
            ih hendInner hnone.2.2 hk
          exact ⟨out',
            .enterVirtualMutLoan rfl hallow hpe', hendOut⟩
      | _ => simp only [reduceCtorEq] at *
  | enterFakeMutLoan hv hinner ih =>
      subst hv
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | fakeMutLoan hsource htarget hendInner =>
          cases hsource
          subst_vars
          obtain ⟨out', hpe', hendOut⟩ :=
            ih hendInner hnone.2 hk
          exact ⟨out',
            .enterFakeMutLoan rfl hpe', hendOut⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv hborrow hinner ih =>
      subst hv
      cases hendv with
      | cyclicMutLoan hsource htarget hf hlen hs =>
          cases hsource
          subst_vars
          obtain ⟨borrow', hborrow', hendBorrow⟩ :=
            henv.read hborrow
          cases hendBorrow with
          | cyclicMutBorrow hsourceB htargetB hp₀ hp hc₀ hc hendCur =>
              cases hsourceB
              subst_vars
              have hborrowNone :=
                Env.noLifetimeFor_read hnoneEnv hborrow
              simp only [Value.noLifetimeFor] at hborrowNone
              obtain ⟨out', hpe', hendOut⟩ :=
                ih hendCur hborrowNone.2 hk
              exact ⟨out',
                .cyclicMutLoan rfl hborrow' hpe', hendOut⟩
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | enterVirtualBottom hv hinner ih =>
      subst hv
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | botSome hsource htarget hendInner =>
          cases hsource
          subst_vars
          obtain ⟨out', hpe', hendOut⟩ :=
            ih hendInner hnone hk
          exact ⟨out',
            .enterVirtualBottom rfl hpe', hendOut⟩
      | _ => simp at *
  | @fieldTuple _ _ _ component _ values index _ Q _
      hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | tuple hsource htarget hlen hcomponents =>
          rename_i sourceValues targetValues
          injection hsource
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          subst component
          have hiTarget : index < targetValues.length := by omega
          have hnoneComponent :=
            Values.noLifetimeFor_get hnone index hi
          obtain ⟨out', hpe', hendOut⟩ :=
            ih (hcomponents index hi) hnoneComponent hk
          exact ⟨out',
            .fieldTuple rfl
              (List.getElem?_eq_getElem hiTarget) rfl hpe',
            hendOut⟩
      | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ component _ _ _ _ _ _ values index _ Q _
      hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | adt hsource htarget hlenα hαs hlenτ' hτ' hlenυ hcomponents
      | cons hsource htarget hlenτ' hτ' hlenυ hcomponents =>
          rename_i sourceValues targetValues
          injection hsource
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          subst component
          have hiTarget : index < targetValues.length := by omega
          have hnoneComponent :=
            Values.noLifetimeFor_get hnone index hi
          obtain ⟨out', hpe', hendOut⟩ :=
            ih (hcomponents index hi) hnoneComponent hk
          exact ⟨out',
            .fieldAdt rfl
              (List.getElem?_eq_getElem hiTarget) rfl hpe',
            hendOut⟩
      | _ => simp only [reduceCtorEq] at *

private theorem BC.Value.AllFrozen.endLifetimesCtx
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (h : τ.AllFrozen (Γ.killSet Alpha)) :
    τ.AllFrozen (Γ.endLifetimes Alpha) := h

private theorem Value.EndLifetimes.symbolic_right_inv
    {Ξ : BC.LftCtx} {v : Value} {s : SymbolId} {transparent : Bool} {lv : Literal}
    (h : v.EndLifetimes D Ξ (.lit (some (s, transparent)) lv)) :
    v = .lit (some (s, transparent)) lv := by
  cases h with
  | lit hs ht => cases ht; exact hs
  | ifThenElse hs ht | var hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrow hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrow hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

private theorem Value.EndLifetimes.conditional_right_inv
    {Ξ : BC.LftCtx} {v child : Value} {s : SymbolId} {b : Bool} {pin other : BC.Value}
    (h : v.EndLifetimes D Ξ (.ifThenElse s b child pin other)) :
    ∃ child₀ pin₀ other₀, v = .ifThenElse s b child₀ pin₀ other₀ ∧
      child₀.EndLifetimes D Ξ child ∧ pin₀.EndLifetimes D Ξ pin ∧
      other₀.EndLifetimes D Ξ other := by
  cases h with
  | ifThenElse hs ht hi hi₀ ho => cases ht; exact ⟨_, _, _, hs, hi, hi₀, ho⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrow hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrow hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht


private theorem Env.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hvalid : Env.AllValidLifetimes Γ₀ Ω)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.WellFormed D Δ (Γ.endLifetimes Alpha) Ω' allowDead := by
  have hctx := LftCtxWellFormed.endLifetimesCtx (Γ := Γ) (Alpha := Alpha)
  have hshared := SharedEndCtx.terminal hctx
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hend.bindingsWf hwf hnone hvalid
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
    rlToRb := by
      intro π res vis ℓ a₀ b₀ b α p f ts current hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨p₀, f₀, ts₀, c₀, rfl, hp, hf, hts, hc⟩ := hm.resLoan_right_inv
      obtain ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hpb, hfb⟩ := hwf.rlToRb hr₀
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
            hpb.endLifetimesCtxRec hwf.declsWf hctx hlw.2.2.2.2.2.2.2.2.2.1.toL hp hp_b,
            hfb.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.2.2.2.1.toL hf_b hf⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resLoan hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
    rbToRl := by
      intro π res_b ℓ a₀ α b₀ β p g f ts hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨p₀, g₀, f₀, ts₀, rfl, hp, -, hf, hts⟩ := hm.resBorrow_right_inv
      obtain ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hpl, hfl⟩ := hwf.rbToRl hr₀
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
            hpl.endLifetimesCtxRec hwf.declsWf hctx hlw.2.2.2.2.2.2.2.2.2.1.toL hp_l hp,
            hfl.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.2.2.2.1.toL hf hf_l⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
    crlToCrb := by
      intro π vis ℓ A b₀ β f ts current hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨A₀, f₀, ts₀, c₀, rfl, rfl, hf, hts, hc⟩ := hm.cyclicResLoan_right_inv
      obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, htype, hfb⟩ := hwf.crlToCrb hr₀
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
              hlw.2.2.2.1.bcWellFormed hnl.2.2 hc hp hlwv.2.2.2.1,
            hfb.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.1.toL hf_b hf⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResLoan hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
    crbToCrl := by
      intro π ℓ A b₀ β g f p ts hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨A₀, p₀, g₀, f₀, ts₀, rfl, rfl, hp, -, hf, hts⟩ := hm.cyclicResBorrow_right_inv
      obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, htype, hfl⟩ := hwf.crbToCrl hr₀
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
              hlw.2.2.2.1.bcWellFormed hnl.2.2 hc hp hlwv.2.2.2.1,
            hfl.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.1.toL hf hf_l⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSl := ?_
  }
  · intro π_l vis ℓ α₀ α τ_f τs hloan'
    obtain ⟨loan, hloan, hendLoan⟩ :=
      hend.read_right hloan'
    obtain ⟨σ_f, σs, rfl, hf, hs⟩ :=
      hendLoan.mutLoan_right_inv
    obtain ⟨π_b, β₀, β, σ_p_0, σ_p, current,
        hborrow, hrelated⟩ :=
      hwf.mlToMb hloan
    obtain ⟨borrow', hborrow', hendBorrow⟩ :=
      hend.read hborrow
    cases hendBorrow with
    | mutBorrow hsource htarget hpin hp hcurrent =>
        cases hsource
        subst_vars
        have hlv := hvalid.read hloan
        have hbv := hvalid.read hborrow
        exact ⟨π_b, β₀, β, _, _, _,
          hborrow',
          ⟨hrelated.1,
            hrelated.2.endLifetimesCtxRec hwf.declsWf hctx
              (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2.toL hp hf⟩⟩
    | _ => simp only [reduceCtorEq] at *
  · intro π_b ℓ α₀ α τ_p_0 τ_p current hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨σ_p_0, σ_p, source, rfl, -, hp, hcurrent⟩ :=
      hendBorrow.mutBorrow_right_inv
    obtain ⟨π_l, vis, β₀, β, σ_f, σs,
        hloan, hrelated⟩ :=
      hwf.mbToMl hborrow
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
            hrelated.2.endLifetimesCtxRec hwf.declsWf hctx
              (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2.toL hp hf⟩⟩
    | _ => simp only [reduceCtorEq] at *
  · intro π_l vis ℓ A α τ_f τs hloan'
    obtain ⟨loan, hloan, hendLoan⟩ :=
      hend.read_right hloan'
    obtain ⟨A₀, σ_f, σs, rfl, rfl, hf, hs⟩ :=
      hendLoan.cyclicMutLoan_right_inv
    obtain ⟨π_b, β, σ_p_0, σ_p, σ_c_0, σ_c, v_c, hborrow, htype⟩ :=
      hwf.cmlToCmb hloan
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
          hborrowNone.2 hcurrent hf (hvalid.read hborrow).2.2.2.2.2.2
    | _ => simp only [reduceCtorEq] at *
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c current hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨A₀, σ_p_0, σ_p, σ_c_0, σ_c, source, rfl, rfl, hp₀, hp, hc₀, hc, hcurrent⟩ :=
      hendBorrow.cyclicMutBorrow_right_inv
    obtain ⟨π_l, vis, α, σ_f, σs, hloan, htype⟩ :=
      hwf.cmbToCml hborrow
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
          hborrowNone.2 hcurrent hf (hvalid.read hborrow).2.2.2.2.2.2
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
  · intro π_b ℓ α₀ τ₀ α τ hborrow'
    obtain ⟨borrow, hborrow, hendBorrow⟩ :=
      hend.read_right hborrow'
    obtain ⟨σ₀, σ, rfl, h₀, hτ⟩ :=
      hendBorrow.shrBorrow_right_inv
    obtain ⟨π_l, vis_l, β, v_l, hloan, hle, hsub⟩ :=
      hwf.sbToSl hborrow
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
        have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hborrowNone.1
        rw [BorrowCheck.BC.LftCtx.endLft_eq_self hα₀,
          BC.endLifetime_eq_self' hloanNone.1] at hle'
        have hrootLoan := hloan.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hsub' :=
          hsub.endLifetimesCtxRec hwf.declsWf hshared
            (Env.wellFormed_read_at hwf.bindingsWf hrootLoan).bcWellFormed
            (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.1.toL hv_l h₀
            (hvalid.read hrootLoan) (hvalid.read hborrow).2.1.toLCv
        exact ⟨π_l, vis_l, β, _, hloan', hle', hsub'⟩
    | _ => simp only [reduceCtorEq] at *

private theorem Env.AnonDroppable.endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hdrop : Env.AnonDroppable D Δ
      (Γ.killSet Alpha) Ω)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hwf' : Env.WellFormed D Δ
      (Γ.endLifetimes Alpha) Ω' allowDead) {Γv : BC.LftCtx}
    (hvalid : Env.AllValidLifetimes Γv Ω) :
    Env.AnonDroppable D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hDwf := hwf'.declsWf
  have hwfb' := hwf'.bindingsWf
  have hwfb : ∀ p ∈ Ω.bindings, p.2.BCWellFormed D Δ :=
    fun p hp => (hwf.bindingsWf p hp).bcWellFormed
  clear hwf
  clear hwf'
  unfold Env.AnonDroppable at hdrop
  unfold Env.noLifetimeFor at hnone
  unfold Env.EndLifetimes at hend
  unfold Env.AllValidLifetimes at hvalid
  obtain ⟨-, hend⟩ := hend
  intro b' v' hmem hb'
  generalize Ω.bindings = bindings at hdrop hnone hwfb hend hvalid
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
        exact Forgettable.endLifetimesTerminal hDwf
          (fun _ hβ => absurd hβ (by simp))
          hsourceBCWf
          hsourceNone
          hsourceForget hhead.2 (hvalid (b, v) (by simp))
      · exact ih
          (fun {b} {v} hmem hb =>
            hdrop (b := b) (v := v)
              (by simp [hmem]) hb)
          (fun q hq => hnone q (by simp [hq]))
          (fun q hq => hwfb q (by simp [hq]))
          (fun q hq => hvalid q (by simp [hq]))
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
    | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
    | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
    | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
    | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
    | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs => cases hs

/-- **The lifetime-ending phase's exit, at the permissive mode.**

    The phase cannot exit at the *strict* mode: `ReorgEnd-SharedLoan` retargets
    a shared loan of a dead lifetime to `∅` **preserving its visibility**, and
    target-context runtime cleanliness forces it to fire on every hidden loan
    whose lifetime is dead in the target. The result is a hidden shared loan at `∅` whose
    only enclosing justifier is a *dead* one, which the strict mode rejects
    (wave `z20` §3.2 machine-checked the counterexample). The exit obligation is
    therefore discharged in two steps: this theorem produces the permissive
    invariant, and `reorganization_endLifetimes_sim` appends one further
    `Reorg-Subtype` step that **drops** every hidden shared loan of the dead
    lifetime `∅` (`Env.dropDeadHidden_sim`). `toBC`'s hidden-SL case erases a
    hidden loan outright, so that step leaves `Ω.toBC` unchanged. -/
theorem Env.ReorgInvariant.finish {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hclosed : Ω.ClosedCycles) :
    ∃ Ω',
      Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω' ∧
      Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Γ.endLifetimes Alpha) Ω' ∧
      Ω'.ClosedCycles ∧
      Ω'.toBC = Ω'_r := by
  obtain ⟨Ω_r, hto, hendBC⟩ :=
    hinv.bcEnd
  rw [← hto] at hendBC
  obtain ⟨Ω', hend, hto'⟩ :=
    Env.endLifetimes_lift
      (fun p hp => (hinv.wellFormed.bindingsWf p hp).weak hinv.wellFormed.declsWf)
      hnone hendBC
  have hvalid' :=
    hinv.allValid.endLifetimes (Γ' := Γ.endLifetimes Alpha)
      (fun _ _ hlive => hlive) hnone hend
  have hwf' :=
    hinv.wellFormed.endLifetimes
      hnone hinv.allValid hend
  have hdrop' :
      Env.AnonDroppable D Δ
        (Γ.endLifetimes Alpha) Ω' :=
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
  exact ⟨Ω', hend, hwellFormedAndLive, hdrop', hclosed', hto'⟩

/-- Retain the same endpoint invariants for a supplied legal metadata-ending
choice, allowing the caller frame to select identity metadata. -/
theorem Env.ReorgInvariant.finish_chosen {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Γ.endLifetimes Alpha) Ω' ∧ Ω'.ClosedCycles := by
  have hvalid' :=
    hinv.allValid.endLifetimes (Γ' := Γ.endLifetimes Alpha)
      (fun _ _ hlive => hlive) hnone hend
  have hwf' := hinv.wellFormed.endLifetimes hnone hinv.allValid hend
  have hdrop' : Env.AnonDroppable D Δ (Γ.endLifetimes Alpha) Ω' :=
    Env.AnonDroppable.endLifetimes hinv.anonDroppable hnone hend hinv.wellFormed hwf'
      hinv.allValid
  have hclosed' : Ω'.ClosedCycles := hclosed.endLifetimes hend
  exact ⟨{ toWellFormed := hwf', allLive := hvalid' }, hdrop', hclosed'⟩

/-- Outer-frame frozen lifetimes survive ending an endable group. Its cascade
    preserves the frozen set, so validity transports between the two intrinsic
    frozen-only contexts. Frame shape is preserved by environment ending. -/
theorem Env.OuterFramesFrozen.endLifetimes {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.OuterFramesFrozen (Γ.endLifetimes Alpha) Ω' := by
  have hmap : ∀ α, BC.LftLive Γ.frozenOnly α →
      BC.LftLive (Γ.killSet Alpha) α →
      BC.LftLive (Γ.endLifetimes Alpha).frozenOnly α := by
    intro α hα _
    change α ∈ (Γ.killSet Alpha).frozen
    rw [hgroup.killSet_frozen]
    exact hα
  obtain ⟨hframes, hpointwise⟩ := hend
  have houter :
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          Value.EndLifetimes D (Γ.killSet Alpha) p.2 p'.2)
        Ω.outFrames.bindings Ω'.outFrames.bindings :=
    Env.forall₂_outFrames_bindings Ω.elems Ω'.elems hframes hpointwise
  unfold Env.OuterFramesFrozen at hfrozen ⊢
  have hnoneOuter : ∀ p ∈ Ω.outFrames.bindings,
      p.2.noLifetimeFor (Γ.killSet Alpha) :=
    fun p hp => hnone p (Env.mem_bindings_of_mem_outFrames hp)
  generalize Ω.outFrames.bindings = sources at hfrozen hnoneOuter houter
  generalize Ω'.outFrames.bindings = targets at houter ⊢
  intro p' hp'
  induction houter with
  | nil => simp at hp'
  | @cons q q' qs qs' hhead htail ih =>
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact Value.AllValidLifetimes.endLifetimes hmap
          (hfrozen q (by simp)) (hnoneOuter q (by simp)).eraseHidden.eraseCyclicSets
          hhead.2.eraseHidden.eraseCyclicSets
      · exact ih (fun r hr => hfrozen r (by simp [hr]))
          (fun r hr => hnoneOuter r (by simp [hr])) hp'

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
  | lit | var | tuple | box | adt | bot | mutLoan | cyclicMutLoan | virtualMutLoan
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

/-- Metadata ending establishes the outer-frame invariant when all target
    live lifetimes are frozen. Source outer values may be arbitrary.
    Value well-formedness, droppability and closed cycles are transported by
    the existing ending proofs, at the same strict mode. -/
theorem Env.SimInvariant.of_metadataEnding {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hfrozen : ∀ α, BC.LftLive (Γ.killSet Alpha) α →
      α ∈ (Γ.killSet Alpha).frozen) :
    Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' := by
  have hwf' := hwf.toWellFormed.endLifetimes hnone hwf.allLive hend
  have hall' : Env.AllValidLifetimes (Γ.endLifetimes Alpha) Ω' :=
    hwf.allLive.endLifetimes (fun _ ha _ => ha) hnone hend
  have hvalidFrozen : Env.AllValidLifetimes (Γ.endLifetimes Alpha).frozenOnly Ω' :=
    hwf.allLive.endLifetimes (Γ' := (Γ.endLifetimes Alpha).frozenOnly)
      (fun α ha _ => hfrozen α ha) hnone hend
  refine ⟨⟨?_, hdrop.endLifetimes hnone hend hwf.toWellFormed hwf' hwf.allLive, ?_⟩, ?_, ?_⟩
  · rw [Env.consAnonList_nil]
    exact { toWellFormed := hwf', allLive := hall' }
  · intro p hp
    have hmem := Env.mem_bindings_of_mem_outFrames hp
    exact (hvalidFrozen p hmem).eraseHidden.eraseCyclicSets
  · rw [Env.consAnonList_nil]
    exact hclosed.endLifetimes hend
  · rw [Env.consAnonList_nil]
    intro ℓ n hcycle
    exact hend.borrowDepAcyclic hacyc hcycle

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

end BorrowCheck.LLBCA

end
