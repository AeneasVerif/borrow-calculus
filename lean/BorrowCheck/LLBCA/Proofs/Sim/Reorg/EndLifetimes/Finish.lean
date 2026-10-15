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
  | adt hsource htarget hlenτ' hτ' hlenυ hυ
  | cons hsource htarget hlenτ' hτ' hlenυ hυ =>
      rename_i υs υs'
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
  | adt hsource htarget hlenτ' hτ' hlenυ hυ
  | cons hsource htarget hlenτ' hτ' hlenυ hυ =>
      rename_i υs υs'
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

private theorem BC.LftValidOrBound.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {α : Option BC.LftVar} {A : List Nat}
    (hvalid : BC.LftValidOrBound Γ α A) :
    BC.LftValidOrBound Γ' (BC.endLifetime Ξ α) A := by
  by_cases hd : BC.LftDead Ξ α
  · rw [BC.endLifetime, if_pos hd]
    trivial
  · rw [BC.endLifetime, if_neg hd]
    rcases α with _ | a | b
    · trivial
    · exact hmap a hvalid (BC.LftLiveNonempty.of_not_dead (α := some a) hd)
    · exact hvalid

private theorem BC.Values.AllValidLifetimes.of_get
    {Γ : BC.LftCtx} {τs : List BC.Value} {A : List Nat}
    (h : ∀ i (hi : i < τs.length), τs[i].AllValidLifetimes Γ A) :
    BC.Values.AllValidLifetimes Γ τs A := by
  induction τs with
  | nil => trivial
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

private theorem BC.Value.AllValidLifetimes.endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α) :
    ∀ {τ τ' : BC.Value} {A : List Nat},
      τ.AllValidLifetimes Γ A →
      τ.EndLifetimes D Ξ τ' →
      τ'.AllValidLifetimes Γ' A := by
  intro τ τ' A hall hend
  induction hend generalizing A with
  | symbolic hs ht =>
      subst_vars
      trivial
  | ifThenElse hs ht hleft hright ihl ihr =>
      subst_vars
      exact ⟨ihl hall.1, ihr hall.2⟩
  | resLoan hs ht ha hb hp hc hf ihp ihc ihf =>
      subst hs
      subst ht
      refine ⟨?_, ?_, ihp hall.2.2.1, ihc hall.2.2.2.1, ihf hall.2.2.2.2⟩
      · rw [ha]
        exact BC.LftValidOrBound.endLifetimes hmap hall.1
      · rw [hb]
        exact BC.LftValidOrBound.endLifetimes hmap hall.2.1
  | resBorrow hs ht ha hb hp hf ihp ihf =>
      subst hs
      subst ht
      refine ⟨?_, ?_, ihp hall.2.2.1, ihf hall.2.2.2⟩
      · rw [ha]
        exact BC.LftValidOrBound.endLifetimes hmap hall.1
      · rw [hb]
        exact BC.LftValidOrBound.endLifetimes hmap hall.2.1
  | lit hsource htarget =>
      subst_vars
      trivial
  | fnPtr hsource htarget hlen hcomps hτ ihs ih =>
      rename_i τs τs'
      subst_vars
      refine ⟨fun α hα => ?_, BC.endConstraints_LC hall.2.1,
        BC.Values.AllValidLifetimes.of_get (fun i hiTarget => by
        have hiSource : i < τs.length := by omega
        exact ihs i hiSource (BC.Values.AllValidLifetimes.get hall.2.2.1 i hiSource)),
        ih hall.2.2.2⟩
      exact hmap α (hall.1 α (BC.endConstraints_lifetimes_subset hα))
        (BC.endConstraints_live α hα)
  | var hsource htarget =>
      subst_vars
      trivial
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i τs τs'
      subst_vars
      exact BC.Values.AllValidLifetimes.of_get (fun i hiTarget => by
        have hiSource : i < τs.length := by omega
        exact ih i hiSource
          (BC.Values.AllValidLifetimes.get hall i hiSource))
  | mutBorrowDead hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hmem] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ihp hall.2.1, ihc hall.2.2⟩
  | mutBorrowLive hsource htarget hnot hp hc ihp ihc =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hnot] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ihp hall.2.1, ihc hall.2.2⟩
  | shrBorrowDead hsource htarget hmem hinner ih =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hmem] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ih hall.2⟩
  | shrBorrowLive hsource htarget hnot hinner ih =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hnot] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ih hall.2⟩
  | mutLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hmem] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ih hall.2⟩
  | mutLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hnot] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ih hall.2⟩
  | shrLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hmem] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ih hall.2⟩
  | shrLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      exact ⟨by
          simpa [BC.endLifetime, hnot] using
            BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) hall.1,
        ih hall.2⟩
  | box hsource htarget hinner ih =>
      subst_vars
      exact ih hall
  | bot hsource htarget =>
      subst_vars
      trivial
  | cons hsource htarget hlenτ hτ hlenυ hυ ihυ =>
      rename_i υs υs'
      subst_vars
      refine BC.Values.AllValidLifetimes.of_get (fun k hkTarget => ?_)
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource (BC.Values.AllValidLifetimes.get hall k hkSource)
  | adt hsource htarget hlen hargs ih =>
      rename_i T αs τs τs'
      subst_vars
      refine ⟨fun α hα => ?_, BC.Values.AllValidLifetimes.of_get (fun j hjTarget => ?_)⟩
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        exact BC.LftValidOrBound.endLifetimes hmap (Ξ := Ξ) (hall.1 β hβ)
      · have hjSource : j < τs.length := by omega
        exact ih j hjSource (BC.Values.AllValidLifetimes.get hall.2 j hjSource)

private theorem List.Forall₂.allLive_endLifetimes
    {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {τs τs' : List BC.Value}
    (hall : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hend : List.Forall₂
      (BC.Value.EndLifetimes D Ξ) τs τs') :
    ∀ τ' ∈ τs', τ'.AllValidLifetimes Γ' := by
  induction hend with
  | nil =>
      intro τ' hτ'
      simp at hτ'
  | @cons τ τ' τs τs' hhead htail ih =>
      intro target htarget
      simp only [List.mem_cons] at htarget
      rcases htarget with rfl | htarget
      · exact BC.Value.AllValidLifetimes.endLifetimes hmap
          (hall τ (by simp)) hhead
      · exact ih
          (fun value hvalue => hall value (by simp [hvalue]))
          target htarget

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
  | cons head tail ih =>
      constructor
      · exact h 0 (by simp)
      · exact ih (fun i hi => by
          have hsucc := h (i + 1) (by simpa using hi)
          rw [List.getElem_cons_succ] at hsucc
          exact hsucc)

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
  | fnPtr hsource htarget hτs hτ hτ₀ =>
      subst_vars
      refine ⟨?_, BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.1 hτ,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2 hτ₀⟩
      intro τ hτ'
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      exact BC.Value.AllValidLifetimes.endDead hmap (hall.1 σ hσ)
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
  | adt hsource htarget hlenτ' hτ' hlenυ hυ ihυ =>
      rename_i T n? βs τs' ρs' υs υs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      have hlft : ∀ γs : List (Option Lifetime),
          (∀ α ∈ γs, BC.LftLiveOpt Γ α) →
          ∀ α ∈ BC.endLftArgsFree Ξ γs,
            BC.LftLiveOpt Γ' α := by
        intro γs hlive α hα
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        by_cases hd : BC.LftDead Ξ (BC.LftVar.ofOpt β)
        · rw [if_pos hd]
          trivial
        · rw [if_neg hd]
          cases β with
          | none => trivial
          | some b => exact hmap b (hlive _ hβ) (BC.LftLiveNonempty.of_not_dead (α := some b) hd)
      refine ⟨hlft βs hall.1, ?_, ?_⟩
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
  | fnPtr hv hv' hτs hτ hτ₀ => subst hv hv'; exact .fnPtr rfl rfl hτs hτ hτ₀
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
  | adt hv hv' hlenτ hτ hlenυ _ ih =>
      subst hv hv'
      refine .adt rfl rfl hlenτ hτ (by simp only [Values.eraseHiddenLoanLifetimes_eq_map,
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
  | fnPtr hv hv' hτs hτ hτ₀ => subst hv hv'; exact .fnPtr rfl rfl hτs hτ hτ₀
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
  | adt hv hv' hlenτ hτ hlenυ _ ih =>
      subst hv hv'
      refine .adt rfl rfl hlenτ hτ (by simp only [Values.eraseCyclicSets_eq_map,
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
    (hfix : ∀ x ∈ Α, BC.endLifetime Ξ x = x)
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
    rw [BC.endLifetime_eq_self hlive, hfix x hx] at hl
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
    (hΑ : ∀ β ∈ Α, BC.endLifetime Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.Subtype D Δ Γ Α τ₀ τ₁)
    (hw : τ₀.WellFormedRec D Δ)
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
    (hΑ : ∀ β ∈ Α, BC.endLifetime Ξ β = β)
    {inside : Bool} {τ τ' : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedRec D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.LCv [] := by lcv_close) :
    BC.Forgettable D Δ Γ' Α inside τ' := by
  have h' := BC.Forgettable.endLifetimesCtx_imageRec hD hctx h hw hend hl
  rwa [Finset.image_congr (g := id) (fun x hx => hΑ x hx), Finset.image_id] at h'

private theorem HasType.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.endLifetime Ξ β = β)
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
private theorem BC.Value.AllFrozen.noLifetimeFor
    {Γ Ξ : BC.LftCtx} {τ : BC.Value} {A : List Nat}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (hlc : τ.LC A) (hfrozen : τ.AllFrozen Γ) :
    τ.noLifetimeFor Ξ A := by
  have hopt : ∀ {α : Option BC.LftVar} {A : List Nat}, BC.LftVar.LC A α →
      BC.LftFrozenOptOrBound Γ α → BC.LftValidOrBound Ξ α A := by
    intro α A hlc hfrozen
    rcases α with _ | a | b
    · exact hfrozen.elim
    · exact havoid a hfrozen
    · exact hlc
  induction τ using BC.Value.induct generalizing A with
  | symbolic => simp only [BC.Value.noLifetimeFor]
  | ifThenElse s left right ihl ihr =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ⟨ihl hlc.1 hfrozen.1, ihr hlc.2 hfrozen.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ⟨hopt hlc.1 hfrozen.1, hopt hlc.2.2.2.1 hfrozen.2.1, ihp hlc.2.1 hfrozen.2.2.1,
        ihc hlc.2.2.1 hfrozen.2.2.2.1, ihf hlc.2.2.2.2 hfrozen.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ⟨hopt hlc.1 hfrozen.1, hopt hlc.2.2.1 hfrozen.2.1, ihp hlc.2.1 hfrozen.2.2.1,
        ihf hlc.2.2.2 hfrozen.2.2.2⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ⟨fun α hα => havoid α (hfrozen.1 α hα), hlc.1,
        fun τ' hτ' => ihs τ' hτ' (BC.Values.LC_iff.mp hlc.2.1 τ' hτ') (hfrozen.2.1 τ' hτ'),
        ih hlc.2.2 hfrozen.2.2⟩
  | lit => simp only [BC.Value.noLifetimeFor]
  | var => simp only [BC.Value.noLifetimeFor]
  | tuple τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      intro τ hmem
      exact ihs τ hmem (BC.Values.LC_iff.mp hlc τ hmem) (hfrozen τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ⟨hopt hlc.1 hfrozen.1, ihp hlc.2.1 hfrozen.2.1, ihc hlc.2.2 hfrozen.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ⟨hopt hlc.1 hfrozen.1, ih hlc.2 hfrozen.2⟩
  | box τ ih =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ih hlc hfrozen
  | bot =>
      simp only [BC.Value.noLifetimeFor]
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact fun υ hυ => ihυ υ hυ (BC.Values.LC_iff.mp hlc.2 υ hυ) (hfrozen υ hυ)
  | adt T αs τs ihs =>
      simp only [BC.Value.AllFrozen] at hfrozen
      simp only [BC.Value.noLifetimeFor]
      exact ⟨fun α hα => hopt (hlc.1 α hα) (hfrozen.1 α hα),
        fun τ hτ => ihs τ hτ (BC.Values.LC_iff.mp hlc.2 τ hτ) (hfrozen.2 τ hτ)⟩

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

/-- Lifetime ending preserves frozenness of a BC type: frozen lifetimes
    survive in the target, so `End-Adt` and `End-Cons` leave the lifetime
    arguments alone and the rules that kill a dead lifetime cannot fire.
    `End-Bottom` may replace a bottom annotation by any compatible type, but
    bottom annotations are layout-only witnesses that `BCValueAllFrozenDeep`
    ignores. -/
private theorem BCValueAllFrozenDeep.endLifetimes
    {Γ Ξ : BC.LftCtx}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α) :
    ∀ {τ τ' : BC.Value}, BC.Value.EndLifetimes D Ξ τ τ' →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ τ' := by
  have hnotDead : ∀ {α : Option BC.LftVar},
      LftFrozenOrBound Γ α → ¬ BC.LftDead Ξ α := by
    intro α hα hmem
    rcases α with _ | a | b
    · exact hα
    · exact hmem.not_live (havoid a hα)
    · cases hmem
  intro τ τ' hend
  induction hend with
  | symbolic hs ht =>
      subst_vars
      intro h
      exact h
  | ifThenElse hs ht hl hr ihl ihr =>
      subst_vars
      intro h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨ihl h.1, ihr h.2⟩
  | resLoan hs ht ha hb hp hc hf ihp ihc ihf =>
      subst hs
      subst ht
      intro h
      simp only [BCValueAllFrozenDeep] at h ⊢
      rw [ha, if_neg (hnotDead h.1), hb, if_neg (hnotDead h.2.1)]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow hs ht ha hb hp hf ihp ihf =>
      subst hs
      subst ht
      intro h
      simp only [BCValueAllFrozenDeep] at h ⊢
      rw [ha, if_neg (hnotDead h.1), hb, if_neg (hnotDead h.2.1)]
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | lit hsource htarget =>
      subst_vars
      intro _
      trivial
  | fnPtr hsource htarget hlen hcomps hτ ihs ih =>
      rename_i τs τs'
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      refine ⟨fun α hα => hfrozen.1 α (BC.endConstraints_lifetimes_subset hα),
        fun σ hσ => ?_, ih hfrozen.2.2⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact ihs i (by omega) (hfrozen.2.1 _ (List.getElem_mem (by omega)))
  | var hsource htarget =>
      subst_vars
      intro _
      trivial
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i τs τs'
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      intro σ hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact ih i (by omega)
        (hfrozen _ (List.getElem_mem (by omega)))
  | adt hsource htarget hlen hcomponents ih =>
      rename_i T αs τs τs'
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      refine ⟨?_, ?_⟩
      · have hnd : ∀ γ ∈ αs, ¬BC.LftDead Ξ γ := by
          intro γ hγ hd
          have hfz := hfrozen.1 γ hγ
          rcases γ with _ | a | b
          · exact hfz.elim
          · exact hd.not_live (havoid a hfz)
          · cases hd
        rw [BC.endLftArgs_eq_self_of_not_dead hnd]
        exact hfrozen.1
      · intro σ hσ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
        exact ih j (by omega)
          (hfrozen.2 _ (List.getElem_mem (by omega)))
  | cons hsource htarget hlenτ hτ hlenυ hυ ihυ =>
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      intro σ hσ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hσ
      exact ihυ k (by omega) (hfrozen _ (List.getElem_mem (by omega)))
  | mutBorrowDead hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen
      exact absurd hmem (hnotDead hfrozen.1)
  | mutBorrowLive hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      exact ⟨hfrozen.1, ihp hfrozen.2.1, ihc hfrozen.2.2⟩
  | shrBorrowDead hsource htarget hmem hinner ih
  | mutLoanDead hsource htarget hmem hinner ih
  | shrLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen
      exact absurd hmem (hnotDead hfrozen.1)
  | shrBorrowLive hsource htarget hmem hinner ih
  | mutLoanLive hsource htarget hmem hinner ih
  | shrLoanLive hsource htarget hmem hinner ih =>
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      exact ⟨hfrozen.1, ih hfrozen.2⟩
  | box hsource htarget hinner ih =>
      subst_vars
      intro hfrozen
      simp only [BCValueAllFrozenDeep] at hfrozen ⊢
      exact ih hfrozen
  | bot hsource htarget hcompat =>
      subst_vars
      intro _
      simp only [BCValueAllFrozenDeep]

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
  | fnPtr hsource htarget hτs hτ hτ₀ =>
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      refine ⟨fun σ hσ => ?_,
        BCValueAllFrozenDeep.endLifetimes havoid hτ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hτ₀ hfrozen.2.2⟩
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hσ
      refine BCValueAllFrozenDeep.mapOptNoLayout (fun α hα => ?_) (by simp) ρ (hfrozen.1 ρ hρ)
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
  | adt hsource htarget hlenτ' hτ' hlenυ hcomponents ih =>
      rename_i βs τs' ρs' υs υs'
      subst_vars
      intro hfrozen
      simp only [Value.Frozen] at hfrozen ⊢
      obtain ⟨lfts, he, hlfts, hargs⟩ := hfrozen.2 trivial
      have he' : βs = lfts := Option.some.inj he
      subst lfts
      refine ⟨Values.Frozen.of_get (fun k hk =>
        ih k (by omega) (Values.Frozen.get hfrozen.1 k (by omega))), ?_⟩
      intro _
      refine ⟨BC.endLftArgsFree Ξ βs, rfl, ?_, ?_⟩
      · have hfix : BC.endLftArgsFree Ξ βs = βs := by
          unfold BC.endLftArgsFree
          refine (List.map_congr_left (fun γ hγ => ?_)).trans (List.map_id βs)
          have hfz := hlfts γ hγ
          cases γ with
          | none => exact hfz.elim
          | some γ => exact if_neg (fun hd => BC.LftDead.not_live (α := γ) hd (havoid γ hfz))
        rw [hfix]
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
    (hΑ : ∀ β ∈ Α, BC.endLifetime Ξ β = β) :
    ∀ {τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      subtypeSequence D Δ Γ Α τ_f τs →
      BC.Value.WellFormedRec D Δ.toBC τ_f → τ_f.LCv [] → (∀ τ ∈ τs, τ.LCv []) →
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
        ih hseq.2 ((BC.Subtype.wellFormedRec_compat hD hseq.1).1.mp hwf) hlτ
          (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hτ⟩

/-- Ending the lifetimes of a list of well-formed BC types yields well-formed
    BC types. -/
private theorem BCValues.wellFormed_endLifetimes {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Ξ : BC.LftCtx}
    {τs τs' : List BC.Value}
    (hs : List.Forall₂ (BC.Value.EndLifetimes D Ξ) τs τs')
    (hwf : ∀ τ ∈ τs, BC.Value.WellFormedRec D Δ τ) :
    ∀ τ ∈ τs', BC.Value.WellFormedRec D Δ τ := by
  induction hs with
  | nil => intro τ hτ; simp at hτ
  | @cons σ σ' σs σs' hσ _ ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact (hσ.wellFormedRec_iff hD).mp (hwf σ (by simp))
      · exact ih (fun ρ hρ => hwf ρ (by simp [hρ])) τ hmem
private theorem BC.endLifetime_eq_self'
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    (hα : BC.LftLiveOpt Ξ α) :
    BC.endLifetime Ξ α = α :=
  BorrowCheck.BC.endLifetime_eq_self hα

private theorem BC.endLifetime_free_eq_self
    {Ξ : BC.LftCtx} {a : Lifetime}
    (h : BC.LftLive Ξ a) :
    BC.endLifetime Ξ (some (BC.LftVar.free a)) = some (BC.LftVar.free a) :=
  BorrowCheck.BC.endLifetime_eq_self h

private theorem BC.endLifetime_ofOpt_eq_self
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftLiveOpt Ξ (do let a ← α; pure (BC.LftVar.free a))) :
    BC.endLifetime Ξ (BC.LftVar.ofOpt α) = BC.LftVar.ofOpt α := by
  rw [BC.LftVar.monadLift_eq_ofOpt] at h
  exact BorrowCheck.BC.endLifetime_eq_self h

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
    {f : Option Lifetime → Option BC.LftVar} (hf : ∀ a, BC.LftVar.LC [] (f a))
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
        (∀ β ∈ Α, BC.endLifetime Ξ β = β) →
        Forgettable D Δ Γ₁ Α inside v' := by
  intro v v' hend
  have hΑempty : ∀ β ∈ (∅ : BC.LftSet), BC.endLifetime Ξ β = β :=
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
          have hlw := BC.Value.WellFormedRec.latestFuture hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2
          refine .resLoan rfl ?_ (ih hfc hnone.2.2.2.2 hwf.2.1 hvv.2.2.2.2.1 hΑempty) ?_
          · exact Subtype.endLifetimesCtx_alphaRec hD hk hΑempty htype hwf.2.1.toBC
              (hc.toBC hnone.2.2.2.2) hp
          · exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hfl
              (BC.Value.WellFormedRec.mutLoan_iff.mpr hlw)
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
          have hlw := BC.Value.WellFormedRec.latestFuture hwf.2.1 hwf.2.2.2
          have hwhole := hwf.1
          have hcomp : BC.Compat D f (latestFuture p ts) := by
            cases res with
            | false =>
                simp only [Value.toBC, BC.Value.WellFormedRec.mutBorrow_iff] at hwhole
                exact hwhole.1
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedRec.resBorrow_iff] at hwhole
                exact hwhole.1.symm
          refine .resBorrow rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
            (.mutBorrow_valid hnone.2.2.2 hf (latestFuture.endLifetimes hp hn hseq)))
          exact BC.Value.WellFormedRec.mutBorrow_iff.mpr ⟨hcomp, hwf.2.2.1, hlw⟩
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
          have hlw := BC.Value.WellFormedRec.latestFuture hwf.2.2.1 hwf.2.2.2
          exact .cyclicResLoan rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (BC.Value.WellFormedRec.mutLoan_iff.mpr hlw)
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
          cases hv
          exact .cyclicResBorrow rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (by simpa only [Value.toBC] using hwf.1)
            (.mutBorrow_valid hnone.2 hf (latestFuture.endLifetimes hp hn hseq)))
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
          cases hv
          refine .activatedResLoan rfl ?_ (ih hfi hnone.2.2 hwf.2 hvv.2.2.1 hΑ)
          exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (by simpa only [Value.toBC] using hwf.1)
            (.resLoan rfl rfl (BC.endLifetime_eq_self' hnone.1).symm
              (BC.endLifetime_eq_self' hnone.2.1).symm hp hc hf)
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
              BC.Value.WellFormedRec D Δ.toBC (latestFuture τ_f τs) := by
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.1
            · exact hwf.2 _ hmem
          refine .mutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid (α := some α) hnone.2
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Value.WellFormedRec.mutLoan_iff.mpr hlatestWf
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hsource htarget hpin hp hcurrent ih =>
      rename_i current current' ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | mutBorrow hv hsub hinner =>
          cases hv
          have hαSelf : BC.endLifetime Ξ α = α :=
            BC.endLifetime_eq_self' hnone.2.1
          have hkill := hctx.kill α
          rw [hαSelf] at hkill
          have hwfτc : BC.Value.WellFormedRec D Δ.toBC current.toBC :=
            hwf.2.2.toBC
          have hendc :
              BC.Value.EndLifetimes D Ξ current.toBC current'.toBC :=
            hcurrent.toBC hnone.2.2
          exact .mutBorrow rfl
            (Subtype.endLifetimesCtx_alphaRec hD hkill hΑempty hsub
              hwfτc hendc hp)
            (ih hinner hnone.2.2 hwf.2.2 hvv.2.2.2.2 hΑempty)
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
              BC.Value.WellFormedRec D Δ.toBC (BC.Value.mutBorrow α τ_p τ_c) :=
            BC.Value.WellFormedRec.mutBorrow_iff.mpr ⟨hwf.1, hwf.2.1, hwf.2.2.1⟩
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
              BC.Value.WellFormedRec D Δ.toBC (latestFuture τ_f τs) := by
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.1
            · exact hwf.2 _ hmem
          refine .cyclicMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid hnone
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Value.WellFormedRec.mutLoan_iff.mpr hlatestWf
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
              BC.Value.WellFormedRec D Δ.toBC (latestFuture τ_f τs) := by
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.2.1
            · exact hwf.2.2 _ hmem
          refine .virtualMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid (α := some α) hnone.2.1
                (latestFuture.endLifetimes hf hlen hs)))
            (ih hinner hnone.2.2 hwf.1 hvv.2.2.1 hΑ)
          exact BC.Value.WellFormedRec.mutLoan_iff.mpr hlatestWf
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
  | adt hsource htarget hlenτ' hτ' hlenυ hυ ih =>
      rename_i T n? βs τs' ρs' υs υs'
      intro Α inside hforget hnone hwf hvv hΑ
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      have hwfHeader : BC.Value.WellFormedRec D Δ.toBC (.adt T βs τs') := by
        obtain ⟨Td, hd, _, hα, ht, _⟩ := hwf.1
        exact BC.Value.WellFormedRec.adt_iff.mpr
          ⟨⟨Td, hd, by simpa [List.bind_eq_flatMap, List.pure_def] using (hα βs rfl).symm,
            ht.symm⟩, hwf.2.1⟩
      cases hforget with
      | adt hv hd hshape hlenτ hm hlenvs hcons hfields =>
          cases hv
          obtain ⟨lfts, he, hα, hbc⟩ := hcons rfl
          have he' : βs = lfts := Option.some.inj he
          subst lfts
          refine .adt rfl hd (by simp) (hlenτ.trans hlenτ') hm ?_ ?_ ?_
          · rw [← hlenυ]; exact hlenvs
          · intro _
            refine ⟨BC.endLftArgsFree Ξ βs, rfl, ?_, ?_⟩
            · simpa only [BC.endLftArgsFree, List.length_map] using hα
            · exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ
                hbc hwfHeader (BC.Value.EndLifetimes.adt rfl
                  (congrArg (fun l => BC.Value.adt T l ρs') (endLftArgs_coe Ξ βs).symm)
                  hlenτ' hτ')
                (lcv_adt_coe (f := BC.LftVar.ofOpt) (fun a => lftVar_LC_ofOpt a [])
                  hvv.2.1)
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
    (hΑ : ∀ β ∈ Α, BC.endLifetime (Γ.killSet Alpha) β = β)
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
  rintro β hβ b rfl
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
  have hctxk : BC.EndCtx (Γ.killSet Alpha) (Γ.killSet Alpha) (Γ.killSet Alpha) :=
    BC.EndCtx.refl _
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  have hwτs' := Value.WellFormed.fnPtr_args_wellFormed hD hwf (Γ.killSet Alpha)
  obtain ⟨f_d', hf', hlτ, hsig₀, hwτ, hwfs, hsym, -, hmove, hforget, -, -, hpin, hw₀,
    hshape⟩ := hwf
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  have hpin' := hpin.endLifetimesRec hD hctxk hw₀ hτ₀ hτ
  have hshape' : ∃ n C τs' τ', τ'_fn = .fnPtr n C τs' τ' := by
    obtain ⟨n, C, τs', τ', rfl⟩ := hshape
    obtain ⟨τe, τ'', rfl, -⟩ := hτ.fnPtr_inv
    exact ⟨_, _, _, _, rfl⟩
  have hlive : ∀ α : Option Lifetime, BC.LftLiveOpt (Γ.killSet Alpha) (BC.LftVar.ofOpt α) →
      BC.LftLiveOpt (Γ.killSet Alpha) (BC.LftVar.ofOpt
        (if BC.LftDead (Γ.killSet Alpha) ((α : Option Lifetime) : Option BC.LftVar)
          then none else α)) :=
    fun α _ => liveOpt_endDead (Γ.killSet Alpha) α
  have hτidem := fnPtrArgs_endDead_comp (Γ := Γ.killSet Alpha) (fun _ hd => hd) τs
  have hstarEnd : FnPtrStar D Δ (Γ.killSet Alpha) f_d'
      (τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha))) := by
    cases allowDead with
    | false =>
        simp only [Bool.false_eq_true, if_false] at hstar
        have hfresh : FnPtrFresh D Δ.toBC (Γ.killSet Alpha) f_d'
            (τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha))) := by
          rw [fnPtrArgs_endDead_self hstar.1]
          exact hstar.2.2
        exact FnPtrStar.endDead hlive hstar hfresh
    | true =>
        simp only [if_true] at hstar
        exact hstar
  have hmapGet : ∀ (j : Nat) (τ_j : BC.Value),
      (τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha)))[j]? = some τ_j →
      ∃ τ₀ : BC.Value, τs[j]? = some τ₀ ∧
        τ_j = τ₀.endDeadLifetimes (Γ.killSet Alpha) := by
    intro j τ_j hj
    rw [List.getElem?_map] at hj
    cases hτ₀ : τs[j]? with
    | none => simp [hτ₀] at hj
    | some τ₀ =>
        simp only [hτ₀, Option.map_some, Option.some.injEq] at hj
        exact ⟨τ₀, rfl, hj.symm⟩
  have htarget : FnPtrStar D Δ (Γ.killSet Alpha) f_d'
      (if allowDead then (τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha))).map
          (BC.Value.endDeadLifetimes (Γ.killSet Alpha))
        else τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha))) := by
    cases allowDead with
    | false => simpa only [Bool.false_eq_true, if_false] using hstarEnd
    | true => simpa only [if_true, hτidem] using hstarEnd
  have hsigEnd : FnPtrSig D Δ (Γ.killSet Alpha) allowDead f_d'
      (τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha))) τ'_fn_0 := by
    obtain ⟨n, C, τs_fn, τ', rfl, κs, hκ, hs, hc, hsat⟩ := hsig₀
    obtain ⟨τe, τ'', rfl, -⟩ := hτ₀.fnPtr_inv
    have hwsig : (f_d'.sig n κs τs).type.WellFormed D Δ.toBC :=
      ⟨sig_LC hD hf' (FnPtrLftArgs.LC hκ) (fun τ hτ => (hwfs τ hτ).toLC),
        (hs.wellFormedRec_iff hD).mpr hw₀⟩
    have hend := BC.DeclCtx.fnSig_endLifetimes (Γ := Γ.killSet Alpha) hD
      (by rw [hf'.fnSig_eq]; exact hwsig)
    rw [hf'.fnSig_eq, hf'.fnSig_eq] at hend
    refine ⟨n, _, _, _, rfl, BC.endLftArgs (Γ.killSet Alpha) κs, FnPtrLftArgs.endLftArgs hκ _,
      hs.endLifetimesRec hD hctxk hwsig.toRec hend hτ₀, ?_, ?_⟩
    · cases allowDead with
      | false =>
          simp only [Bool.false_eq_true, if_false] at hc ⊢
          exact sig_callable_endDead hlive hc
      | true =>
          simp only [if_true] at hc ⊢
          rw [endLftArgs_comp (fun _ hd => hd), hτidem]
          exact hc
    · cases allowDead with
      | false =>
          simp only [Bool.false_eq_true, if_false] at hsat ⊢
          exact satisfies_sig_endLftArgs (BC.Ctx.Le.refl _) hsat
      | true =>
          simp only [if_true] at hsat ⊢
          exact satisfies_sig_endLftArgs (κs := BC.endLftArgs _ κs) (BC.Ctx.Le.refl _) hsat
  obtain ⟨hvalid, hcallc, hfresh⟩ := htarget
  refine ⟨f_d', hf', by simpa using hlτ, hsigEnd, (hτ.wellFormedRec_iff hD).mp hwτ,
    hwτs', ?_, hvalid, ?_, ?_, hcallc, hfresh, hpin', (hτ₀.wellFormedRec_iff hD).mp hw₀, hshape'⟩
  · intro τ hτ'
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
    rw [BC.Value.endDeadLifetimes, BC.Value.symbols_mapOptLifetimesNoLayout]
    exact hsym τ₀ hτ₀
  · intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet j τ_j hj
    exact BC.Value.isMoveable.mapOptNoLayout (by simp [BC.LftDead.empty]) τ₀ (hmove j τ₀ hτ₀ hm)
  · intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet j τ_j hj
    have hw₀ := hwfs τ₀ (List.mem_of_getElem? hτ₀)
    have hend₀ := BC.Value.EndLifetimes.endDead (D := D) (Γ := Γ.killSet Alpha) τ₀
    exact BC.Forgettable.endLifetimesCtx hD hctxk (hforget j τ₀ hτ₀ hm) hw₀ hend₀

private theorem Value.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    (htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ →
      τ.AllFrozen (Γ.killSet Alpha)) :
    ∀ {v v' : Value} {Α : BC.LftSet} {allowDead : Bool},
      (∀ β ∈ Α, BC.endLifetime (Γ.killSet Alpha) β = β) →
      v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead →
      v.noLifetimeFor (Γ.killSet Alpha) →
      v.AllValidLifetimes Γ₀ →
      v.EndLifetimes D (Γ.killSet Alpha) v' →
      v'.WellFormed D Δ (Γ.endLifetimes Alpha) Α allowDead := by
  intro v v' Α allowDead hΑ hwf hnone hvalid hend
  have hctx := LftCtxWellFormed.endLifetimesCtx (Γ := Γ) (Alpha := Alpha)
  have hΑempty :
      ∀ β ∈ (∅ : BC.LftSet), BC.endLifetime (Γ.killSet Alpha) β = β :=
    fun _ hβ => absurd hβ (by simp)
  have hΑfilter : ∀ (μ : Option BC.LftVar) (Α' : BC.LftSet),
      ∀ β ∈ BC.LftSet.filterLe (Γ.killSet Alpha) μ Α', BC.endLifetime (Γ.killSet Alpha) β = β :=
    fun _ _ _ hβ => BorrowCheck.BC.endLifetime_eq_self (BC.LftSet.mem_filterLe.mp hβ).1.valid
  have hΑvalid : ∀ (Α' : BC.LftSet),
      ∀ β ∈ BC.LftSet.validIn (Γ.killSet Alpha) Α', BC.endLifetime (Γ.killSet Alpha) β = β :=
    fun _ _ hβ => BorrowCheck.BC.endLifetime_eq_self (BC.LftSet.liveOpt_of_mem_validIn hβ)
  have htoValid : ∀ {w : Value} {Α' : BC.LftSet} {ad : Bool},
      (∀ γ ∈ Α', BC.LftLiveOpt Γ₀ γ) →
      w.WellFormed D Δ (Γ.killSet Alpha) Α' ad →
      w.WellFormed D Δ (Γ.killSet Alpha) (BC.LftSet.validIn (Γ.killSet Alpha) Α') ad :=
    fun hl h => h.change_alpha
      (BC.LftSet.dead_or_le_validIn _ (BC.LftSet.unbound_of_liveOpt hl))
  induction hend generalizing Α allowDead with
    | ifThenElse hs ht hi hi₀ ho ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ⟨ih hΑ hwf.1 hnone hvalid.1, (ho.wellFormedRec_iff hD).mp hwf.2.1,
          hwf.2.2.1.endLifetimes hD hwf.1.bcWellFormed hi ho
            (Value.BCWellFormed.toBC_LCv hwf.1.bcWellFormed hvalid.1),
          hwf.2.2.2.1.endLifetimesRec hD hctx hwf.2.2.2.2 hi₀ ho,
          (hi₀.wellFormedRec_iff hD).mp hwf.2.2.2.2⟩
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
        refine ⟨ha', hb', hab', ih (hΑfilter _ _) hcWf hnone.2.2.2.2 hvalid.2.2.2.2.1,
          hcomp.endLifetimes hD hcWf.bcWellFormed hc hp,
          hpf.endLifetimesRec hD hpWf hp hf,
          subtypeSequence.endLifetimesCtx hD hctx hΑ hfuture hfWf hvalid.2.2.2.2.2.2.1.toLCv
            (lcvs_of_valid hvalid.2.2.2.2.2.2.2) hf (List.Forall₂.of_get hn hseq),
          ?_, ?_, (hp.wellFormedRec_iff hD).mp hpWf, (hf.wellFormedRec_iff hD).mp hfWf,
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hn hseq) hseqWf⟩
        · intro hres
          obtain ⟨hd, htype, hforget⟩ := hhidden hres
          have hd' := hctx.lftDead hd
          rw [BC.endLifetime_eq_self' hnone.2.1] at hd'
          exact ⟨hd',
            HasType.endLifetimesCtx hD hctx hΑempty htype hcWf.bcWellFormed hnone.2.2.2.2 hc hp
              hvalid.2.2.2.2.1,
            Forgettable.endLifetimesStructural hD hctx hc hforget hnone.2.2.2.2 hcWf.bcWellFormed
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
        have hlw := BC.Value.WellFormedRec.latestFuture hpWf hseqWf
        refine ⟨ha', hb', hab', ?_,
          subtypeSequence.endLifetimesCtx hD hctx (hΑfilter _ _) hpromise hpWf hvalid.2.2.2.2.1.toLCv
            (lcvs_of_valid hvalid.2.2.2.2.2.2.2) hp (List.Forall₂.of_get hn hseq),
          hcomp.endLifetimesRec hD hlw (latestFuture.endLifetimes hp hn hseq) hf,
          BC.Subtype.endLifetimesCtxRec hD hctx hpin hfWf hf hf₀,
          (hp.wellFormedRec_iff hD).mp hpWf, (hf.wellFormedRec_iff hD).mp hfWf,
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
          subtypeSequence.endLifetimesCtx hD hctx hΑ hfuture hfWf hvalid.2.2.2.2.1.toLCv
            (lcvs_of_valid hvalid.2.2.2.2.2) hf (List.Forall₂.of_get hn hseq),
          ih (hΑvalid _) (htoValid hvalid.2.2.1 hcWf) hnone.2.2 hvalid.2.2.2.1,
          Forgettable.endLifetimesTerminal hD hΑempty hcWf.bcWellFormed hnone.2.2 hforget hc
            hvalid.2.2.2.1,
          (hf.wellFormedRec_iff hD).mp hfWf,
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
        have hAimg : Α.image (BC.endLifetime (Γ.killSet Alpha)) = Α := by
          rw [Finset.image_congr (g := id) (fun b hb => hΑ b hb), Finset.image_id]
        have hidx : ∀ x ∈ BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) Α,
            ¬ BC.LftDead (Γ.killSet Alpha) x →
            x ∈ BC.LftSet.filterLe (Γ.endLifetimes Alpha) (some β₀) Α := by
          intro x hx hnd
          have himg : x ∈ (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) Α).image
              (BC.endLifetime (Γ.killSet Alpha)) :=
            Finset.mem_image.mpr ⟨x, hx, hΑfilter _ _ x hx⟩
          rcases hctx.filterLe x himg with hmem | hdead
          · rwa [BC.endLifetime_free_eq_self hnone.1, hAimg] at hmem
          · exact absurd (BC.Ctx.Le.lftDead BC.Ctx.Le.endLifetimes_killSet hdead) hnd
        exact ⟨hb', CyclicCover.endLifetimes hctx
            (fun _ hd => BC.Ctx.Le.lftDead BC.Ctx.Le.endLifetimes_killSet hd)
            (hΑfilter _ _) hidx hcov,
          hcomp.endLifetimesRec hD hfWf hf (latestFuture.endLifetimes hp hn hseq),
          BC.Subtype.endLifetimesCtxRec hD hctx hpin hfWf hf hf₀,
          subtypeSequence.endLifetimesCtx hD hctx (hΑfilter _ _) hpromise hpWf hvalid.2.2.2.2.2.1.toLCv
            (lcvs_of_valid hvalid.2.2.2.2.2.2) hp (List.Forall₂.of_get hn hseq),
          (hf.wellFormedRec_iff hD).mp hfWf, (hp.wellFormedRec_iff hD).mp hpWf,
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hn hseq) hseqWf⟩
    | activatedResLoan hs ht hp hc hf hi ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hd, hm, hw, htype⟩ := hwf
        have hd' := hctx.lftDead hd
        rw [BC.endLifetime_eq_self' hnone.1] at hd'
        have hmend := BC.Value.EndLifetimes.resLoan rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hc hf
        exact ⟨hd', (hmend.wellFormedRec_iff hD).mp hm, ih hΑ hw hnone.2.2 hvalid.2.2.1,
          HasType.endLifetimesCtx hD hctx hΑ htype hw.bcWellFormed hnone.2.2 hi
            (.mutLoan_valid hnone.2.1 hf) hvalid.2.2.1⟩
    | activatedResBorrow hs ht hp hf hi ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hm, hw, htype⟩ := hwf
        have hmend := BC.Value.EndLifetimes.resBorrow rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hf
        exact ⟨(hmend.wellFormedRec_iff hD).mp hm, ih hΑ hw hnone.2.2 hvalid.2.2.1,
          HasType.endLifetimesCtx hD hctx hΑ htype hw.bcWellFormed hnone.2.2 hi
            (.mutBorrow_valid hnone.2.1 hf hp) hvalid.2.2.1⟩
    | lit hsource htarget =>
        subst_vars
        trivial
    | fnPtr hsource htarget hτs hτ hτ₀ =>
        subst_vars
        exact Value.WellFormed.fnPtr_endLifetimes hD (by assumption) hτ hτ₀ hvalid
    | var hsource htarget hinner ih =>
        rename_i source target vInner vInner' name
        subst_vars
        obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
        have hfrozen' : vInner'.Frozen (Γ.killSet Alpha) :=
          Value.Frozen.endLifetimes
            (fun _ hmem => (Γ.killSet Alpha).frozenLive hmem)
            hinner hfrozen
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hwfInner' :=
          ih hΑ hwfInner hnone hvalid
        have htype' : HasType D Δ (Γ.endLifetimes Alpha) Α vInner' τ := by
          /- Ending may change the layout annotations of `τ`, so type at an
             ending `τ'` of `τ` and come back up along `τ' ≈ₜ τ`. -/
          obtain ⟨τ', hτ'⟩ := BC.Value.existsEndLifetimes (D := D) (Γ.killSet Alpha) τ
          have hnoneτ : τ.noLifetimeFor (Γ.killSet Alpha) :=
            BC.Value.AllFrozen.noLifetimeFor
              (fun _ hmem => (Γ.killSet Alpha).frozenLive hmem) hwfτ.1
              (htyFrozen hlookup)
          have hwfτ' := (hτ'.wellFormedRec_iff hD).mp hwfτ.2
          have htriv := BC.Value.TrivEquivalent.of_endLifetimes_noLifetime hτ' hnoneτ
            hwfτ.2 hwfτ'
          exact BC.Subtype.trans
            (HasType.endLifetimesCtx hD hctx hΑ htype hwfInner.bcWellFormed hnone hinner hτ' hvalid)
            (htriv.subtypeRec hD _ _ _ hwfτ.1.toLCv hwfτ.2 hwfτ').2
        exact ⟨τ, hlookup, hwfInner', htype',
          hfrozen'.mono (fun α hmem => by
            change α ∈ (Γ.killSet Alpha).frozen at hmem
            change α ∈ (Γ.killSet Alpha).frozen
            exact hmem), hwfτ,
          /- The clause's forgettability index is the fixed `∅`, while the
             ambient well-formedness index is `Α`; the structural transport is
             what keeps the two apart. -/
          fun hconstraint =>
            Forgettable.endLifetimesStructural hD hctx hinner
              (hforget hconstraint) hnone hwfInner.bcWellFormed hvalid hΑempty⟩
    | tuple hsource htarget hlen hcomponents ih =>
        rename_i vs vs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact Values.WellFormed.of_get (fun i hiTarget => by
          have hiSource : i < vs.length := by omega
          exact ih i hiSource hΑ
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
        have hαLive : BC.LftLiveOpt (Γ.killSet Alpha) (some α) := hnone.2
        /- The loan's runtime fields are already target-valid, so a hidden loan's dead
           current lifetime is carried over unchanged by the ending step. -/
        have hhidden : vis = false →
            BC.LftDead (Γ.endLifetimes Alpha) (some α) := by
          intro hvis
          have hdead := hctx.lftDead (hwf.2.1 hvis)
          rwa [BorrowCheck.BC.endLifetime_eq_self hαLive] at hdead
        exact ⟨hle', hhidden,
          subtypeSequence.endLifetimesCtx hD
            hctx hΑ hwf.2.2.1 hwf.2.2.2.1 hvalid.2.2.1.toLCv (lcvs_of_valid hvalid.2.2.2) hf
            (List.Forall₂.of_get hlen hs),
          (hf.wellFormedRec_iff hD).mp hwf.2.2.2.1,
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
          have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
          rw [BC.endLifetime_eq_self' hnone.2.1,
            BorrowCheck.BC.endLifetime_eq_self hα₀] at hle
          exact hle
        have hcurrentWf :=
          ih (hΑfilter _ _) hwf.2.2.2.1 hnone.2.2 hvalid.2.2.2.2
        exact ⟨hle',
          hwf.2.1.endLifetimes hD hwf.2.2.2.1.bcWellFormed hcurrent hp
            (Value.BCWellFormed.toBC_LCv hwf.2.2.2.1.bcWellFormed hvalid.2.2.2.2),
          BC.Subtype.endLifetimesCtxRec hD hctx hwf.2.2.1 hwf.2.2.2.2 hp hpin,
          hcurrentWf,
          (hp.wellFormedRec_iff hD).mp hwf.2.2.2.2⟩
    | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
            rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.2.1
            have hdead' :
                BC.LftDead (Γ.endLifetimes Alpha) α := by
              simpa [BC.endLifetime_ofOpt_eq_self hnone] using hdead
            exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.1 hp hc, hdead',
              (hp.wellFormedRec_iff hD).mp hwf.2.2.1,
              (hc.wellFormedRec_iff hD).mp hwf.2.2.2.1,
              BC.Subtype.endLifetimesCtxRec hD hctx hwf.2.2.2.2.1 hwf.2.2.1 hp hp₀,
              hwf.2.2.2.2.2.1.endLifetimesRec hD hctx hwf.2.2.2.2.2.2 hc₀ hc,
              (hc₀.wellFormedRec_iff hD).mp hwf.2.2.2.2.2.2⟩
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
            hctx hΑ hwf.2.2.1 hwf.2.2.2.1 hvalid.2.2.1.toLCv (lcvs_of_valid hvalid.2.2.2) hf
            (List.Forall₂.of_get hlen hs),
          (hf.wellFormedRec_iff hD).mp hwf.2.2.2.1,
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
          ih (hΑvalid _) (htoValid hvalid.2.1 hwf.2.2.2.1) hnone.2 hvalid.2.2.2.2.2.2
        /- A cyclic mutable borrow is a dead borrow whose retained value is
           typed at `τ_c`, so the typing is transported along `hc`. -/
        have htype :=
          HasType.endLifetimesCtx hD hctx hΑempty hwf.2.2.1
            hwf.2.2.2.1.bcWellFormed hnone.2 hcurrent hc hvalid.2.2.2.2.2.2
        exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.2.2.1 hp hc, hdead',
          htype, hcurrentWf,
          (hp.wellFormedRec_iff hD).mp hwf.2.2.2.2.1,
          (hc.wellFormedRec_iff hD).mp hwf.2.2.2.2.2.1,
          BC.Subtype.endLifetimesCtxRec hD hctx hwf.2.2.2.2.2.2.1 hwf.2.2.2.2.1 hp hp₀,
          hwf.2.2.2.2.2.2.2.1.endLifetimesRec hD hctx hwf.2.2.2.2.2.2.2.2 hc₀ hc,
          (hc₀.wellFormedRec_iff hD).mp hwf.2.2.2.2.2.2.2.2⟩
    | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
        rename_i current current' α₀ α τ_f τ'_f τs τs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hcurrentWf :=
          ih hΑ hwf.1 hnone.2.2 hvalid.2.2.1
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
            hnone.2.2 hcurrent hf hvalid.2.2.1
        have htype' :
            HasType D Δ ((Γ.endLifetimes Alpha).kill (some α₀)) Α
              current' τ'_f := by
          simpa [BC.endLifetime_free_eq_self hnone.1] using htype
        have hforget :=
          Forgettable.endLifetimesTerminal hD
            hΑ
            hwf.1.bcWellFormed hnone.2.2
            (hwf.2.2.2.2.1.change_alpha (fun _ _ => Or.inl rfl)) hcurrent hvalid.2.2.1
        exact ⟨hcurrentWf, hle', htype',
          subtypeSequence.endLifetimesCtx hD
            hctx hΑ hwf.2.2.2.1 hwf.2.2.2.2.2.1 hvalid.2.2.2.1.toLCv
              (lcvs_of_valid hvalid.2.2.2.2) hf (List.Forall₂.of_get hlen hs),
          hforget.change_alpha (fun _ _ => Or.inl rfl),
          (hf.wellFormedRec_iff hD).mp hwf.2.2.2.2.2.1,
          BCValues.wellFormed_endLifetimes hD
            (List.Forall₂.of_get hlen hs) hwf.2.2.2.2.2.2⟩
    | fakeMutLoan hsource htarget hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hΑ hwf hnone.2 hvalid.2
    | shrLoan hsource htarget hcurrent ih =>
        rename_i v₀ v'₀ vis ℓ α
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        /- The only rule that *moves* the well-formedness index: a visible
           shared loan grows it by the loan's own lifetime, which the ending map
           fixes because the runtime lifetime is already target-valid. -/
        have hαSelf : BC.endLifetime (Γ.killSet Alpha) (BC.LftVar.ofOpt α) =
            BC.LftVar.ofOpt α :=
          BC.endLifetime_ofOpt_eq_self hnone.1
        have hαSelf' := BC.endLifetime_eq_self' hnone.1
        cases vis with
        | true =>
            refine ⟨fun hvis => absurd hvis (by simp), ?_⟩
            have hΑ' : ∀ β ∈ insert (BC.LftVar.ofOpt α) Α,
                BC.endLifetime (Γ.killSet Alpha) β = β := by
              intro β hβ
              rcases Finset.mem_insert.mp hβ with rfl | hβ
              · exact hαSelf
              · exact hΑ β hβ
            exact ih hΑ' hwf.2 hnone.2 hvalid.2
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
            · exact ih hΑ hwf.2 hnone.2 hvalid.2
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
          have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
          rw [BC.endLifetime_eq_self' hnone.2,
            BorrowCheck.BC.endLifetime_eq_self hα₀] at hle
          exact hle
        exact ⟨hle',
          hwf.2.1.endLifetimesRec hD hctx hwf.2.2.1 h₀ hτ,
          (h₀.wellFormedRec_iff hD).mp hwf.2.2.1,
          (hτ.wellFormedRec_iff hD).mp hwf.2.2.2⟩
    | deadShrBorrow hsource htarget hτ₀ hτ =>
            rename_i α τ₀ τ'₀ τ τ'
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.1
            refine ⟨?_, (hτ.wellFormedRec_iff hD).mp hwf.2.1,
              hwf.2.2.1.endLifetimesRec hD hctx hwf.2.2.2 hτ₀ hτ,
              (hτ₀.wellFormedRec_iff hD).mp hwf.2.2.2⟩
            simpa [BC.endLifetime_ofOpt_eq_self hnone] using hdead
    | box hsource htarget hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hΑ hwf hnone hvalid
    | botNone hsource htarget hcompatτ =>
        subst_vars
        exact (BC.Compat.wellFormedRec_iff hD hcompatτ).mp hwf
    | botSome hsource htarget hcurrent hcompatτ ih =>
        rename_i current current' τ τ'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hcurrentWf :=
          ih hΑ hwf.2.2.1 hnone hvalid
        have hforget :=
          Forgettable.endLifetimesTerminal hD
            (v := current) (v' := current')
            hΑ hwf.2.2.1.bcWellFormed hnone
            hwf.1 hcurrent hvalid
        have hshape :
            current'.toBC.shape = τ'.shape := by
          have hsourceShape :=
            CompatType.toBC_shape hwf.2.1
          have hendBC := hcurrent.toBC hnone
          exact hendBC.shape.trans
            (hsourceShape.trans hcompatτ.toShape)
        have hwfτ' : BC.Value.WellFormedRec D Δ.toBC τ' :=
          (BC.Compat.wellFormedRec_iff hD hcompatτ).mp hwf.2.2.2
        have hcompat : CompatType D current' τ' :=
          BC.Compat.ofShapeRec hcurrentWf.toBC hwfτ' hshape
        exact ⟨hforget, hcompat, hcurrentWf, hwfτ'⟩

    | @adt v v' T nn βs τs' ρs' υs υs'
        hsource htarget hlenτ' hends' hlenυ hendυ ih =>
        /- `End-Adt` preserves arities and transports declared field types:
           instantiating the declared fields commutes with normalization. -/
        subst_vars
        obtain ⟨⟨T_d, hd, hshape, hα, hlenτs', hnnlt, hmatch⟩,
          hwfυs, hwfArgs⟩ := hwf
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hargsρ : ∀ σ ∈ ρs', BC.Value.WellFormedRec D Δ.toBC σ :=
          BCValues.wellFormed_endLifetimes hD
            (List.Forall₂.of_get hlenτ' hends') hwfArgs
        have hfieldsWf :
            Values.WellFormed D Δ (Γ.endLifetimes Alpha) Α υs' allowDead :=
          Values.WellFormed.of_get fun k hk => by
            have hk' : k < υs.length := by omega
            exact ih k hk' hΑ (Values.WellFormed.get hwfυs k hk')
              (hnone υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.2.2 k hk')
        refine ⟨⟨T_d, hd, by simp, ?_, by omega,
          hnnlt, ?_⟩, hfieldsWf, hargsρ⟩
        · intro lfts he
          have he' := Option.some.inj he
          subst lfts
          simpa only [BC.endLftArgsFree, List.length_map] using hα βs rfl
        · dsimp only [Option.getD] at hmatch ⊢
          rintro τf' rfl
          have hok : BC.SubstWfOk D T_d Δ.toBC τs' ρs' :=
            { decls := hD
              len := hlenτs'.symm
              len' := by omega
              args := hwfArgs
              args' := hargsρ
              shape := by
                refine List.ext_getElem (by simpa using hlenτ') ?_
                intro j hj hj'
                simpa using (hends' j (by simpa using hj)).shape.symm }
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (D := D) (T_d := T_d)
              (n := nn) (αs := (do let a ← βs; pure (BC.LftVar.ofOpt a)))
              (hD.wellFormedCtors hd) hok hlenτ' hends' rfl
          simp only [endLftArgs_coe] at hendf hlenf
          obtain ⟨hlenυf, hcompat, hhas⟩ := hmatch _ rfl
          have hlenOut : υs'.length = (T_d.fieldTypes nn
              (do let a ← BC.endLftArgsFree (Γ.killSet Alpha) βs; pure (BC.LftVar.ofOpt a))
              ρs').length := by
            simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenυf ⊢
            omega
          refine ⟨hlenOut, fun k hk hk' => ?_, fun hcons k hk hk' => ?_⟩
          · exact CompatType.endLifetimes hD
              (hcompat k (by omega) (by omega))
              (Values.WellFormed.get hwfυs k (by omega)).bcWellFormed
              (hendυ k (by omega)) (hendf k (by omega))
              (Value.BCWellFormed.toBC_LCv (Values.WellFormed.get hwfυs k (by omega)).bcWellFormed
                (Values.AllValidLifetimes.get hvalid.2.2 k (by omega)))
          · exact HasType.endLifetimesCtx hD hctx hΑ
              (hhas hcons k (by omega) (by omega))
              (Values.WellFormed.get hwfυs k (by omega)).bcWellFormed
              (hnone υs[k] (List.getElem_mem (by omega)))
              (hendυ k (by omega)) (hendf k (by omega))
              (Values.AllValidLifetimes.get hvalid.2.2 k (by omega))
              (BC.TypeDecl.fieldTypes_LCv (n := nn) hD hd
                (lcv_adt_coe (T := T) (βs := βs) (f := BC.LftVar.ofOpt)
                  (fun a => lftVar_LC_ofOpt a []) hvalid.2.1).1
                (lcv_adt_coe (T := T) (βs := βs) (f := BC.LftVar.ofOpt)
                  (fun a => lftVar_LC_ofOpt a []) hvalid.2.1).2 k (by omega))
    | @cons v v' T nn τs ρs υs υs'
        hsource htarget hlenτ hcompatτ hlenυ hendυ ih =>
        subst_vars
        obtain ⟨⟨T_d, hd, hshape, hα, hlenArgs, hnnlt, hmatch⟩,
          hwfυs, hwfArgs⟩ := hwf
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hargsρ : ∀ σ ∈ ρs, BC.Value.WellFormedRec D Δ.toBC σ := by
          intro σ hσ
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
          have hjSource : j < τs.length := by omega
          exact (BC.Compat.wellFormedRec_iff hD (hcompatτ j hjSource)).mp
            (hwfArgs _ (List.getElem_mem hjSource))
        have hfieldsWf :
            Values.WellFormed D Δ (Γ.endLifetimes Alpha) Α υs' allowDead :=
          Values.WellFormed.of_get fun k hk => by
            have hk' : k < υs.length := by omega
            exact ih k hk' hΑ (Values.WellFormed.get hwfυs k hk')
              (hnone υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid k hk')
        have hargsShape : τs.map BC.Value.shape = ρs.map BC.Value.shape := by
          refine List.ext_getElem (by simpa using hlenτ) ?_
          intro j hj hj'
          simpa only [List.getElem_map] using
            (hcompatτ j (by simpa using hj)).toShape
        have hwfHeader : BC.Value.WellFormedRec D Δ.toBC
            (.adt T (List.replicate T_d.lifetimes.length none) τs) :=
          BC.Value.WellFormedRec.adt_iff.mpr
            ⟨⟨T_d, hd, by simp, hlenArgs.symm⟩, hwfArgs⟩
        have hwfHeader' : BC.Value.WellFormedRec D Δ.toBC
            (.adt T (List.replicate T_d.lifetimes.length none) ρs) :=
          BC.Value.WellFormedRec.adt_iff.mpr
            ⟨⟨T_d, hd, by simp, by omega⟩, hargsρ⟩
        refine ⟨⟨T_d, hd, by simp, ?_, by omega, hnnlt, ?_⟩,
          hfieldsWf, hargsρ⟩
        · intro lfts he
          cases he
        · dsimp only [Option.getD] at hmatch ⊢
          have hrep : ∀ m : Nat,
              (do let a ← List.replicate m (none : Option Lifetime); pure (BC.LftVar.ofOpt a)) =
                List.replicate m none := by
            intro m
            induction m with
            | zero => rfl
            | succ m ih =>
                simp only [List.replicate_succ, List.bind_eq_flatMap, List.pure_def,
                  List.flatMap_cons] at ih ⊢
                rw [ih]
                rfl
          rw [hrep] at hmatch ⊢
          rintro τf' rfl
          obtain ⟨hlenf, hcompat, _⟩ :=
            hmatch (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs) rfl
          have hlenFields :
              (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs).length =
              (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) ρs).length := by
            simp only [BC.TypeDecl.fieldTypes, List.length_map]
          refine ⟨by omega, ?_, ?_⟩
          · intro k hk hk'
            have hkSource : k < υs.length := by omega
            have hkField :
                k < (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs).length := by
              omega
            have hfieldCompat :=
              BC.TypeDecl.fieldTypes_compatRec hD hd hwfHeader hwfHeader'
                hargsShape k hkField hk'
            have hvalueShape :=
              ((hendυ k hkSource).toBC (hnone _ (List.getElem_mem hkSource))).shape
            exact BC.Compat.ofShapeRec
              (Values.WellFormed.get hfieldsWf k hk).toBC
              (BC.TypeDecl.fieldTypes_wellFormedRec hD hd hwfHeader' k hk')
              (hvalueShape.trans ((hcompat k hkSource hkField).toShape.trans hfieldCompat.toShape))
          · intro hfalse
            cases hfalse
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
      | adt hsource htarget hlenτ' hτ' hlenυ hcomponents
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

/-- Converse of `PlaceEval.endLifetimes`: lifetime ending keeps every value
    constructor (and every borrow lifetime), so a walk of the ended environment
    replays in the original one, under the same context. -/
private theorem PlaceEval.endLifetimes_inv {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Ξ Ω allowDead)
    (henv : Env.EndLifetimes D Ξ Ω Ω')
    {π π' : Path} {v' out' : Value} {P : Projs} {k : Capa}
    (hpe : PlaceEval Ξ Ω' π v' P k out' π')
    {v : Value} (hendv : v.EndLifetimes D Ξ v') (hr : EnvRead Ω π v) :
    ∃ out, PlaceEval Ξ Ω π v P k out π' := by
  induction hpe generalizing v with
  | base hP hv =>
      subst hP
      exact ⟨v, .base rfl rfl⟩
  | ifThenElse hsrc _ ih =>
      subst hsrc
      obtain ⟨_, _, _, rfl, hc, -, -⟩ := hendv.conditional_right_inv
      have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
        (.ifThenElse rfl (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hc hr'
      exact ⟨w, .ifThenElse rfl hw⟩
  | derefBox hv hP _ ih =>
      subst hv hP
      cases hendv with
      | box hs ht hi =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (k := .immut)
            (.derefBox rfl rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hi hr'
          exact ⟨w, .derefBox rfl rfl hw⟩
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hallow _ ih =>
      subst hv hP
      cases hendv with
      | mutBorrow hs ht hpin hp hc =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (k := .mut)
            (.derefMutBorrow rfl rfl (Or.inl rfl) (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hc hr'
          exact ⟨w, .derefMutBorrow rfl rfl hallow hw⟩
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      subst hv hP
      cases hendv with
      | mutBorrow hs ht hpin hp hc =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (k := .mut)
            (.derefMutBorrow rfl rfl (Or.inl rfl) (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hc hr'
          exact ⟨w, .derefMutBorrowDerefCapa rfl rfl hk hle hw⟩
      | _ => simp only [reduceCtorEq] at *
  | derefShrBorrow hv hread hallow _ ih =>
      subst hv
      cases hendv with
      | shrBorrow hs ht h₀ hτ =>
          cases ht
          subst hs
          obtain ⟨l₀, hl₀, hl⟩ := henv.read_right hread
          obtain ⟨vl₀, rfl, hvl⟩ := hl.shrLoan_right_inv
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
            (.enterSharedLoan rfl (fun hm => by cases hm) (.base rfl rfl)) hl₀
          obtain ⟨w, hw⟩ := ih hvl hr'
          exact ⟨w, .derefShrBorrow rfl hl₀ hallow hw⟩
      | _ => simp only [reduceCtorEq] at *
  | enterSharedLoan hv hnotMut _ ih =>
      subst hv
      obtain ⟨w₀, rfl, hw₀⟩ := hendv.shrLoan_right_inv
      have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
        (.enterSharedLoan rfl (fun hm => by cases hm) (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hw₀ hr'
      exact ⟨w, .enterSharedLoan rfl hnotMut hw⟩
  | enterVirtualMutLoan hv hallow _ ih =>
      subst hv
      cases hendv with
      | virtualMutLoan hs ht hi hf hlen hseq =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
            (.enterVirtualMutLoan rfl (Or.inl rfl) (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hi hr'
          exact ⟨w, .enterVirtualMutLoan rfl hallow hw⟩
      | _ => simp only [reduceCtorEq] at *
  | enterFakeMutLoan hv _ ih =>
      subst hv
      cases hendv with
      | fakeMutLoan hs ht hi =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
            (.enterFakeMutLoan rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hi hr'
          exact ⟨w, .enterFakeMutLoan rfl hw⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv hborrow _ ih =>
      subst hv
      obtain ⟨A₀, σ_f, σs, rfl, hA, -, -⟩ := hendv.cyclicMutLoan_right_inv
      obtain ⟨b₀, hb₀, hb⟩ := henv.read_right hborrow
      cases hb with
      | cyclicMutBorrow hsB htB hp₀B hpB hc₀B hcB hiB =>
          injection htB with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
          subst h₁ h₈ hsB
          obtain ⟨π_b', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v_c', hb', -⟩ := hwf.cmlToCmb hr
          obtain rfl := hwf.cmbUnique hb₀ hb'
          cases EnvRead.det hb₀ hb'
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
            (.cyclicMutLoan rfl hb₀ (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hiB hr'
          exact ⟨w, .cyclicMutLoan rfl hb₀ hw⟩
      | _ => simp only [reduceCtorEq] at *
  | enterVirtualBottom hv _ ih =>
      subst hv
      cases hendv with
      | botSome hs ht hi hc =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
            (.enterVirtualBottom rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hi hr'
          exact ⟨w, .enterVirtualBottom rfl hw⟩
      | _ => simp at *
  | enterActivatedResBorrow hv _ ih =>
      subst hv
      cases hendv with
      | activatedResBorrow hs ht hp hf hi =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
            (.enterActivatedResBorrow rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hi hr'
          exact ⟨w, .enterActivatedResBorrow rfl hw⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv hP hk hloan _ ih =>
      subst hv hP
      obtain ⟨A₀, p₀, g₀, f₀, ts₀, rfl, hA, -, -, -, -⟩ := hendv.cyclicResBorrow_right_inv
      obtain ⟨l₀, hl₀, hl⟩ := henv.read_right hloan
      obtain ⟨A₁, f₁, ts₁, c₁, rfl, hA₁, -, -, hc⟩ := hl.cyclicResLoan_right_inv
      obtain ⟨π_l', vis', β_l, τ_f_l, τ_s_l, v_c', hl', -⟩ := hwf.crbToCrl hr
      obtain rfl := hwf.loanUnique hl₀ hl' rfl rfl
      cases EnvRead.det hl₀ hl'
      have hr' := PlaceEval.read_endpoint (Γ := Ξ) (k := .mut)
        (.cyclicResBorrow rfl rfl (Or.inl rfl) hl₀ (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hc hr'
      exact ⟨w, .cyclicResBorrow rfl rfl hk hl₀ hw⟩
  | enterReservedLoan hv hk _ ih =>
      subst hv
      obtain ⟨p₀, f₀, ts₀, c₀, rfl, -, -, -, hc⟩ := hendv.resLoan_right_inv
      have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .mut)
        (.enterReservedLoan rfl (Or.inl rfl) (.base rfl rfl)) hr
      obtain ⟨w, hw⟩ := ih hc hr'
      exact ⟨w, .enterReservedLoan rfl hk hw⟩
  | enterActivatedResLoan hv _ ih =>
      subst hv
      cases hendv with
      | activatedResLoan hs ht hp hc hf hi =>
          cases ht
          subst hs
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (P := []) (k := .immut)
            (.enterActivatedResLoan rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih hi hr'
          exact ⟨w, .enterActivatedResLoan rfl hw⟩
      | _ => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hP _ ih =>
      subst hv hP
      cases hendv with
      | tuple hs ht hlen hcomp =>
          cases ht
          subst hs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          subst hget
          have hi₀ : _ < _ := hlen ▸ hi
          have hget₀ := List.getElem?_eq_getElem hi₀
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (k := .immut)
            (.fieldTuple rfl hget₀ rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih (hcomp _ hi₀) hr'
          exact ⟨w, .fieldTuple rfl hget₀ rfl hw⟩
      | _ => simp only [reduceCtorEq] at *
  | fieldAdt hv hlookup hP _ ih =>
      subst hv hP
      cases hendv with
      | adt hs ht hlenτ hτ hlenυ hcomp =>
          cases ht
          subst hs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          subst hget
          have hi₀ : _ < _ := hlenυ ▸ hi
          have hget₀ := List.getElem?_eq_getElem hi₀
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (k := .immut)
            (.fieldAdt rfl hget₀ rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih (hcomp _ hi₀) hr'
          exact ⟨w, .fieldAdt rfl hget₀ rfl hw⟩
      | cons hs ht hlenτ hτ hlenυ hcomp =>
          cases ht
          subst hs
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          subst hget
          have hi₀ : _ < _ := hlenυ ▸ hi
          have hget₀ := List.getElem?_eq_getElem hi₀
          have hr' := PlaceEval.read_endpoint (Γ := Ξ) (k := .immut)
            (.fieldAdt rfl hget₀ rfl (.base rfl rfl)) hr
          obtain ⟨w, hw⟩ := ih (hcomp _ hi₀) hr'
          exact ⟨w, .fieldAdt rfl hget₀ rfl hw⟩
      | _ => simp only [reduceCtorEq] at *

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
            hpb.endLifetimesCtxRec hwf.declsWf hctx hlw.2.2.2.2.2.2.2.2.2.1 hp hp_b,
            hfb.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.2.2.2.1 hf_b hf⟩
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
            hpl.endLifetimesCtxRec hwf.declsWf hctx hlw.2.2.2.2.2.2.2.2.2.1 hp_l hp,
            hfl.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.2.2.2.1 hf hf_l⟩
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
            hfb.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.1 hf_b hf⟩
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
            hfl.endLifetimesCtxRec hwf.declsWf hctx hbw.2.2.2.2.2.1 hf hf_l⟩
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
              (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2 hp hf⟩⟩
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
              (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2 hp hf⟩⟩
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
        rw [BorrowCheck.BC.endLifetime_eq_self hα₀,
          BC.endLifetime_eq_self' hloanNone.1] at hle'
        have hrootLoan := hloan.append
          (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hsub' :=
          hsub.endLifetimesCtxRec hwf.declsWf hshared
            (Env.wellFormed_read_at hwf.bindingsWf hrootLoan).bcWellFormed
            (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.1 hv_l h₀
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
