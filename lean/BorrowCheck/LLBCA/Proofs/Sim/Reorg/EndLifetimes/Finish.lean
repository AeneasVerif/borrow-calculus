module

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
public import BorrowCheck.LLBCA.Proofs.Typing.EndPadding
public import BorrowCheck.LLBCA.Proofs.Typing.FoldEndStep

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.EndLifetimes.childAt
    {Ξ : LftCtx} {v v' child : Value}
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
  | activatedResLoan hs ht hp hct hf hc | activatedResBorrow hs ht hp hf hc | ghost hs ht hc =>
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
  | @adt _ _ _ _ _ _ _ _ υs υs' _ hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ =>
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
  | @cons _ _ _ _ _ _ υs υs' _ hsource htarget hlenτ' hτ' hlenυ hυ =>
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
    {Ξ : LftCtx}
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
    {Ξ : LftCtx} {Ω Ω' : Env}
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
    {Ξ : LftCtx} {v v' child' : Value}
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
  | activatedResLoan hs ht hp hct hf hc | activatedResBorrow hs ht hp hf hc | ghost hs ht hc =>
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
  | @adt _ _ _ _ _ _ _ _ υs υs' _ hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ =>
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
  | @cons _ _ _ _ _ _ υs υs' _ hsource htarget hlenτ' hτ' hlenυ hυ =>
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
    {Ξ : LftCtx} {v v' r' : Value}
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
    {Ξ : LftCtx} {Ω Ω' : Env}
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

/-- A read before the metadata ending has an image after it, at the same path. -/
theorem Env.EndLifetimes.envRead_left {Ξ : LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    ∃ v', EnvRead Ω' π v' ∧ Value.EndLifetimes D Ξ v v' :=
  hend.read hread

/-- A read after the metadata ending comes from a read before it, at the same path. -/
theorem Env.EndLifetimes.envRead_right {Ξ : LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') {π : Path} {v' : Value} (hread : EnvRead Ω' π v') :
    ∃ v, EnvRead Ω π v ∧ Value.EndLifetimes D Ξ v v' :=
  hend.read_right hread




private theorem BC.LftLiveOpt.endLft_of_map {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {α : Option Lifetime} (h : BC.LftLiveOpt Γ α) :
    BC.LftLiveOpt Γ' (Ξ.endLft α) := by
  unfold BorrowCheck.BC.LftCtx.endLft
  split
  · trivial
  · rename_i hnd
    rcases α with _ | a
    · trivial
    · exact hmap a h (by
        by_contra hl
        exact hnd (.mem hl))

private theorem BC.LftLiveOpt.of_map_nonempty {Γ Γ' Ξ : BC.LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {α : Option Lifetime} (h : BC.LftLiveOpt Γ α) (hn : BC.LftLiveNonempty Ξ α) :
    BC.LftLiveOpt Γ' α := by
  rcases α with _ | a
  · trivial
  · exact hmap a h hn

private theorem lvOfLift {Γ : BC.LftCtx} {α : Option Lifetime} (h : BC.LftLiveOptV Γ ↑α) :
    BC.LftLiveOpt Γ α := by
  simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftLiveOptV_ofOpt] using h

private theorem lvToLift {Γ : BC.LftCtx} {α : Option Lifetime} (h : BC.LftLiveOpt Γ α) :
    BC.LftLiveOptV Γ ↑α := by
  simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.LftLiveOptV_ofOpt] using h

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
      simp
  | ifThenElse hs ht hleft hright ihl ihr =>
      subst_vars
      rw [BC.Value.AllValidLifetimes_ifThenElse] at hall ⊢
      exact ⟨ihl hmap hall.1, ihr hmap hall.2⟩
  | resLoan hs ht ha hb hp hc hf ihp ihc ihf =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_resLoan.mp hall
      exact BC.Value.AllValidLifetimes_resLoan.mpr
        ⟨lvToLift (BC.LftLiveOpt.endLft_of_map hmap (lvOfLift hall.1)),
          lvToLift (BC.LftLiveOpt.endLft_of_map hmap (lvOfLift hall.2.1)),
          ihp hmap hall.2.2.1, ihc hmap hall.2.2.2.1, ihf hmap hall.2.2.2.2⟩
  | resBorrow hs ht ha hb hp hf ihp ihf =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_resBorrow.mp hall
      exact BC.Value.AllValidLifetimes_resBorrow.mpr
        ⟨lvToLift (BC.LftLiveOpt.endLft_of_map hmap (lvOfLift hall.1)),
          lvToLift (BC.LftLiveOpt.endLft_of_map hmap (lvOfLift hall.2.1)),
          ihp hmap hall.2.2.1, ihf hmap hall.2.2.2⟩
  | lit hsource htarget =>
      subst_vars
      simp
  | @fnPtr Ξ₀ Ξ' _ _ τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΞ' hlen hlen' _ hτs' _
      hτ'₀ hCl hC ihτs ihτ₀ =>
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
      set X := BC.Value.fnPtr n (BC.LftOptConstraint.closeBody βs
          (BC.endConstraints (Ξ₀.addLives βs) (BC.LftVarConstraint.openFree (βs.map some) C)))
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
        refine BC.LftVarConstraint.allValid_map_toVar fun e he => ?_
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp he
        have hv := BC.LftVarConstraint.AllValid.openFree hC₁ c₀ hc₀
        exact ⟨BC.LftLiveOpt.endLft_of_map hmapβ hv.1, BC.LftLiveOpt.endLft_of_map hmapβ hv.2⟩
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
      simp
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i τs τs'
      subst_vars
      rw [BC.Value.AllValidLifetimes_tuple] at hall ⊢
      exact bcValues_allValid_of_get (fun i hiTarget => by
        have hiSource : i < τs.length := by omega
        exact ih i hiSource hmap
          (BC.Values.AllValidLifetimes.get hall i hiSource))
  | mutBorrowDead hsource htarget hmem hp hc ihp ihc =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_mutBorrow.mp hall
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨BC.LftLiveOptV_none, ihp hmap hall.2.1, ihc hmap hall.2.2⟩
  | mutBorrowLive hsource htarget hnot hp hc ihp ihc =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_mutBorrow.mp hall
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨lvToLift (BC.LftLiveOpt.of_map_nonempty hmap (lvOfLift hall.1) hnot),
          ihp hmap hall.2.1, ihc hmap hall.2.2⟩
  | shrBorrowDead hsource htarget hmem hinner ih =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_shrBorrow.mp hall
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨BC.LftLiveOptV_none, ih hmap hall.2⟩
  | shrBorrowLive hsource htarget hnot hinner ih =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_shrBorrow.mp hall
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr
        ⟨lvToLift (BC.LftLiveOpt.of_map_nonempty hmap (lvOfLift hall.1) hnot), ih hmap hall.2⟩
  | mutLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_mutLoan.mp hall
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨BC.LftLiveOptV_none, ih hmap hall.2⟩
  | mutLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_mutLoan.mp hall
      exact BC.Value.AllValidLifetimes_mutLoan.mpr
        ⟨lvToLift (BC.LftLiveOpt.of_map_nonempty hmap (lvOfLift hall.1) hnot), ih hmap hall.2⟩
  | shrLoanDead hsource htarget hmem hinner ih =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_shrLoan.mp hall
      exact BC.Value.AllValidLifetimes_shrLoan.mpr ⟨BC.LftLiveOptV_none, ih hmap hall.2⟩
  | shrLoanLive hsource htarget hnot hinner ih =>
      subst_vars
      have hall := BC.Value.AllValidLifetimes_shrLoan.mp hall
      exact BC.Value.AllValidLifetimes_shrLoan.mpr
        ⟨lvToLift (BC.LftLiveOpt.of_map_nonempty hmap (lvOfLift hall.1) hnot), ih hmap hall.2⟩
  | box hsource htarget hinner ih =>
      subst_vars
      rw [BC.Value.AllValidLifetimes_box] at hall ⊢
      exact ih hmap hall
  | bot hsource htarget =>
      subst_vars
      simp
  | cons hsource htarget hlenτ hτ hlenυ hυ ihυ =>
      rename_i υs υs'
      subst_vars
      rw [BC.Value.AllValidLifetimes_cons] at hall ⊢
      refine bcValues_allValid_of_get (fun k hkTarget => ?_)
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource hmap (BC.Values.AllValidLifetimes.get hall k hkSource)
  | adt hsource htarget hlenα hαs hlen hargs ih =>
      rename_i T αs αs' τs τs'
      subst_vars
      rw [BC.Value.AllValidLifetimes_adt] at hall ⊢
      refine ⟨fun α hα => ?_, bcValues_allValid_of_get (fun j hjTarget => ?_)⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        rw [hαs i (by omega)]
        exact BC.LftLiveOptV_ofOpt.mpr (BC.LftLiveOpt.endLft_of_map hmap
          (BC.LftLiveOptV_ofOpt.mp (hall.1 _ (List.mem_map_of_mem (List.getElem_mem _)))))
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
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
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
    {Ξ : LftCtx} {vs : List Value}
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
  | some a => exact hmap a (h _ hmem) hlive

private theorem foldl_union_subset {α : Type} (f : α → Finset Lifetime) {l : List α} {a : α}
    (ha : a ∈ l) (s : Finset Lifetime) : f a ⊆ l.foldl (fun acc x => acc ∪ f x) s := by
  have hmono : ∀ (l : List α) (t : Finset Lifetime), t ⊆ l.foldl (fun acc x => acc ∪ f x) t := by
    intro l
    induction l with
    | nil => intro t; exact subset_refl _
    | cons u us ihl => intro t; exact Finset.subset_union_left.trans (ihl _)
  induction l generalizing s with
  | nil => cases ha
  | cons w ws ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Finset.subset_union_right.trans (hmono ws _)
      · exact ih ha _

private theorem foldl_hiddenAdt_subset {vs : List Value} {v : Value} (hv : v ∈ vs)
    (s : Finset Lifetime) : v.hiddenAdt ⊆ vs.foldl (fun acc w => acc ∪ w.hiddenAdt) s :=
  foldl_union_subset Value.hiddenAdt hv s

/-- The hidden lifetimes of a binding are hidden in the environment. -/
private theorem Env.binding_hiddenAdt_subset {Ω : Env} {p : Binder × Value}
    (hp : p ∈ Ω.bindings) : p.2.hiddenAdt ⊆ Ω.hiddenAdt :=
  foldl_union_subset (fun bv : Binder × Value => bv.2.hiddenAdt) hp ∅

private theorem Value.AllValidLifetimes.endLifetimes
    {Γ Γ' : BC.LftCtx} {Ξ : LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    /- The hidden lists `η⃗` of the ADT values are never ended (`EndLifetimes-Adt` keeps them,
       `Reorg-EndLifetimes` requires `Α ∩ hidden(Ω) = ∅`): their validity carries over. -/
    {H : Finset Lifetime} (hmapH : ∀ η ∈ H, BC.LftLive Γ η → BC.LftLive Γ' η) :
    ∀ {v v' : Value},
      v.AllValidLifetimes Γ →
      v.noLifetimeFor Ξ →
      v.hiddenAdt ⊆ H →
      v.EndLifetimes D Ξ v' →
      v'.AllValidLifetimes Γ' := by
  intro v v' hall hnone hH hend
  induction hend with
  | ifThenElse hs ht hi hi₀ ho ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ⟨ih hall.1 hnone
          (by simpa only [Value.hiddenAdt] using hH), BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.1 hi₀,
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
        ih hall.2.2.2.2.1 hnone.2.2.2.2
          (by simpa only [Value.hiddenAdt] using hH),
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
        ih hall.2.2.2.1 hnone.2.2
          (by simpa only [Value.hiddenAdt] using hH),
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
        ih hall.2.2.1 hnone.2.2
          (by simpa only [Value.hiddenAdt] using hH),
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.1 hp,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.1 hc,
        BC.Value.AllValidLifetimes.endLifetimes hmap hall.2.2.2.2.2 hf⟩
  | ghost hs ht hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hall hnone
          (by simpa only [Value.hiddenAdt] using hH)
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
        ih hall.2.2.1 hnone.2.2
          (by simpa only [Value.hiddenAdt] using hH),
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
          (by simpa only [Value.hiddenAdt] using hH)
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i vs vs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact Values.AllValidLifetimes.of_get (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact ih i hiSource
          (Values.AllValidLifetimes.get hall i hiSource)
          (Values.noLifetimeFor_get hnone i hiSource)
          ((foldl_hiddenAdt_subset (List.getElem_mem hiSource) ∅).trans
            (by simpa only [Value.hiddenAdt] using hH)))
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
        ih hall.2.2.2.2 hnone.2.2
          (by simpa only [Value.hiddenAdt] using hH)⟩
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c ηs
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
        ih hall.2.2.2.2.2.2 hnone.2
          (by simpa only [Value.hiddenAdt] using hH)⟩
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      rename_i current current' α₀ α τ_f τ'_f τs τs'
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hα₀ :
          BC.LftLiveOpt Γ' α₀ := hmap _ hall.1 hnone.1
      have hα :
          BC.LftLiveOpt Γ' α := hmap _ hall.2.1 hnone.2.1
      exact ⟨hα₀, hα,
        ih hall.2.2.1 hnone.2.2
          (by simpa only [Value.hiddenAdt] using hH),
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
      exact ⟨hα, ih hall.2 hnone.2
          (by simpa only [Value.hiddenAdt] using hH)⟩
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
      exact ⟨hα, ih hall.2 hnone.2
          (by simpa only [Value.hiddenAdt] using hH)⟩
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
          (by simpa only [Value.hiddenAdt] using hH)
  | botNone hsource htarget =>
      subst_vars
      trivial
  | botSome hsource htarget hcurrent hcompat ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hall hnone
          (by simpa only [Value.hiddenAdt] using hH)
  | adt hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ ihυ =>
      rename_i T n? βs βs' τs' ρs' υs υs' ηs
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨fun α hα => ?_, ?_, ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
        rw [hαs i (by omega)]
        unfold BorrowCheck.BC.LftCtx.endLft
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
          (Values.AllValidLifetimes.get hall.2.2.1 k hkSource)
          (hnone _ (List.getElem_mem hkSource))
          (fun x hx => hH (by
            simp only [Value.hiddenAdt]
            exact Finset.mem_union_left _ (foldl_hiddenAdt_subset (List.getElem_mem hkSource) ∅ hx)))
      · exact fun η hη => hmapH η (hH (by
          simp only [Value.hiddenAdt]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr hη)))
          (hall.2.2.2 η hη)
  | cons hsource htarget hlenτ hcompat hlenυ hυ ihυ =>
      rename_i υs υs' ηs
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨Values.AllValidLifetimes.of_get (fun k hk => ?_), ?_⟩
      · have hkSource : k < υs.length := by omega
        exact ihυ k hkSource (Values.AllValidLifetimes.get hall.1 k hkSource)
          (hnone _ (List.getElem_mem hkSource))
          (fun x hx => hH (by
            simp only [Value.hiddenAdt]
            exact Finset.mem_union_left _ (foldl_hiddenAdt_subset (List.getElem_mem hkSource) ∅ hx)))
      · exact fun η hη => hmapH η (hH (by
          simp only [Value.hiddenAdt]
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr hη)))
          (hall.2 η hη)

mutual
/-- Erasing hidden-loan lifetimes keeps every lifetime clear of the ending set. -/
private theorem Value.noLifetimeFor.eraseHidden {Ξ : LftCtx} :
    ∀ {v : Value}, v.noLifetimeFor Ξ → v.eraseHiddenLoanLifetimes.noLifetimeFor Ξ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Value.noLifetimeFor.eraseHidden (v := c) h.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c _, h | .activatedResBorrow _ _ _ _ c, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseHidden (v := c) h.2.2⟩
  | .ghost c _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := c) h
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
  | .deadMutBorrow _ _ _ _ _ _, h => h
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
  | .adt _ _ _ _ _ vs _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseHidden (Ξ := Ξ) (vs := vs) h
  | .bot none _, h => h
  | .bot (some w) _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := w) h
  | .ifThenElse _ _ w _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseHidden (v := w) h
private theorem Values.noLifetimeFor.eraseHidden {Ξ : LftCtx} :
    ∀ {vs : List Value}, (∀ v ∈ vs, v.noLifetimeFor Ξ) →
      ∀ v ∈ Values.eraseHiddenLoanLifetimes vs, v.noLifetimeFor Ξ
  | [], _ => fun _ hv => absurd hv List.not_mem_nil
  | v :: vs, h => fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Value.noLifetimeFor.eraseHidden (v := v) (h v List.mem_cons_self)
      · exact Values.noLifetimeFor.eraseHidden (vs := vs)
          (fun u hu => h u (List.mem_cons_of_mem _ hu)) w hw
end

/-- The folds over a list of values of a quantity preserved pointwise agree. -/
private theorem foldl_congr_pointwise {β : Type} (g : β → β → β) (f : Value → β) (a : β)
    {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), f vs'[i] = f vs[i]) :
    vs'.foldl (fun acc v => g acc (f v)) a = vs.foldl (fun acc v => g acc (f v)) a := by
  have hmap : vs'.map f = vs.map f := by
    apply List.ext_getElem (by simp [hlen])
    intro i h₁ h₂
    simp only [List.getElem_map]
    exact h i (by simpa using h₂)
  have := congrArg (List.foldl g a) hmap
  simpa only [List.foldl_map] using this

/-- Ending lifetimes keeps the hidden lifetimes: the hidden lists of the ADT values
    (EndValue-Adt and EndValue-Cons) and the retained lists (dead mutable borrows, activated reserved
    loans, ghost holders) are untouched. -/
private theorem Value.EndLifetimes.hidden_eq {Ξ : LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') :
    v'.hiddenAdt = v.hiddenAdt ∧ v'.retained = v.retained := by
  induction hend with
  | lit h₁ h₂ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | var h₁ h₂ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | mutLoan h₁ h₂ _ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | cyclicMutLoan h₁ h₂ _ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | fakeMutLoan h₁ h₂ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | shrLoan h₁ h₂ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | shrBorrow h₁ h₂ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | deadShrBorrow h₁ h₂ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | resBorrow h₁ h₂ _ _ _ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | activatedResBorrow h₁ h₂ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | cyclicResBorrow h₁ h₂ _ _ _ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | resLoan h₁ h₂ _ _ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | activatedResLoan h₁ h₂ _ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ⟨ih.1, by rw [ih.2]⟩
  | ghost h₁ h₂ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ⟨ih.1, by rw [ih.2]⟩
  | cyclicResLoan h₁ h₂ _ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | box h₁ h₂ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | botNone h₁ h₂ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | botSome h₁ h₂ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | tuple h₁ h₂ hlen _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ⟨foldl_congr_pointwise (· ∪ ·) Value.hiddenAdt ∅ hlen (fun i hi => (ih i hi).1),
        foldl_congr_pointwise (· + ·) Value.retained 0 hlen (fun i hi => (ih i hi).2)⟩
  | mutBorrow h₁ h₂ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | deadMutBorrow h₁ h₂ _ _ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | cyclicMutBorrow h₁ h₂ _ _ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | virtualMutLoan h₁ h₂ _ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih
  | adt h₁ h₂ _ _ _ _ hlenυ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ⟨by rw [foldl_congr_pointwise (· ∪ ·) Value.hiddenAdt ∅ hlenυ
          (fun i hi => (ih i hi).1)],
        foldl_congr_pointwise (· + ·) Value.retained 0 hlenυ (fun i hi => (ih i hi).2)⟩
  | cons h₁ h₂ _ _ hlenυ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ⟨by rw [foldl_congr_pointwise (· ∪ ·) Value.hiddenAdt ∅ hlenυ
          (fun i hi => (ih i hi).1)],
        foldl_congr_pointwise (· + ·) Value.retained 0 hlenυ (fun i hi => (ih i hi).2)⟩
  | fnPtr h₁ h₂ _ _ _ _ =>
      subst_vars
      simp [Value.hiddenAdt, Value.retained]
  | ifThenElse h₁ h₂ _ _ _ ih =>
      subst_vars
      simp only [Value.hiddenAdt, Value.retained]
      exact ih

/-- Ending lifetimes keeps `hidden(v)`. -/
private theorem Value.EndLifetimes.hiddenOf_eq {Ξ : LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') : v'.hiddenOf = v.hiddenOf := by
  obtain ⟨h₁, h₂⟩ := hend.hidden_eq
  simp only [Value.hiddenOf, h₁, h₂]

/-- Metadata ending keeps `hidden(Ω)`. -/
theorem Env.EndLifetimes.hiddenOf_subset {Ξ : LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Ω'.hiddenOf.toFinset ⊆ Ω.hiddenOf.toFinset := by
  have key : ∀ {l l' : List (Binder × Value)},
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) l l' →
      ∀ q ∈ l', ∃ p ∈ l, q.2.hiddenOf = p.2.hiddenOf := by
    intro l l' h
    induction h with
    | nil => intro q hq; cases hq
    | cons hr _ ih =>
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨_, List.mem_cons_self, hr.2.hiddenOf_eq⟩
        · obtain ⟨p, hp, he⟩ := ih q hq
          exact ⟨p, List.mem_cons_of_mem _ hp, he⟩
  intro x hx
  obtain ⟨q, hq, hx⟩ := Env.mem_hiddenOf_bindings.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨p, hp, he⟩ := key hend.2 q hq
  rw [he] at hx
  exact Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨p, hp, hx⟩)

/-- Ending lifetimes commutes with erasing hidden-loan lifetimes: the
    shared-loan rule keeps the loan's lifetime unchanged. -/
private theorem Value.EndLifetimes.eraseHidden {Ξ : LftCtx} {v v' : Value}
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
  | ghost hv hv' _ ih =>
      subst hv hv'; exact .ghost rfl rfl ih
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
private theorem Value.noLifetimeFor.eraseCyclicSets {Ξ : LftCtx} :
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
  | .activatedResLoan _ _ _ _ _ c _, h | .activatedResBorrow _ _ _ _ c, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨h.1, h.2.1, Value.noLifetimeFor.eraseCyclicSets (v := c) h.2.2⟩
  | .ghost c _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := c) h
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
  | .deadMutBorrow _ _ _ _ _ _, h => h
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
  | .adt _ _ _ _ _ vs _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.eraseCyclicSets (Ξ := Ξ) (vs := vs) h
  | .bot none _, h => h
  | .bot (some w) _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := w) h
  | .ifThenElse _ _ w _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.eraseCyclicSets (v := w) h
private theorem Values.noLifetimeFor.eraseCyclicSets {Ξ : LftCtx} :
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
private theorem Value.EndLifetimes.eraseCyclicSets {Ξ : LftCtx} {v v' : Value}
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
  | ghost hv hv' _ ih =>
      subst hv hv'; exact .ghost rfl rfl ih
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
private theorem CyclicCover.endLifetimes {Ξ Γ' : LftCtx}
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
  · exact absurd hlive hdead.2.not_live
  · have hl := hctx.lftLe hle
    rw [BC.LftCtx.endLft_eq_self hlive, hfix x hx] at hl
    exact Or.inr ⟨x, hidx x hx hnd, hl, fun hd => hnd (hback x hd)⟩

private theorem Value.EndLifetimes.toBC
    {Ξ : LftCtx} :
    ∀ {v v' : Value}, v.EndLifetimes D Ξ v' →
      v.noLifetimeFor Ξ →
      BC.Value.EndLifetimes D Ξ v.toBC v'.toBC := by
  intro v v' hend hnone
  exact hend.toBC_clean hnone

private theorem Env.AllValidLifetimes.endLifetimes
    {Γ Γ' : BC.LftCtx} {Ξ : LftCtx}
    (hmap : ∀ α, BC.LftLive Γ α → BC.LftLive Ξ α → BC.LftLive Γ' α)
    {H : Finset Lifetime} (hmapH : ∀ η ∈ H, BC.LftLive Γ η → BC.LftLive Γ' η)
    {Ω Ω' : Env}
    (hall : Env.AllValidLifetimes Γ Ω)
    (hnone : Ω.noLifetimeFor Ξ)
    (hH : Ω.hiddenAdt ⊆ H)
    (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Env.AllValidLifetimes Γ' Ω' := by
  have hHb : ∀ p ∈ Ω.bindings, p.2.hiddenAdt ⊆ H :=
    fun p hp => (Env.binding_hiddenAdt_subset hp).trans hH
  unfold Env.AllValidLifetimes at hall ⊢
  unfold Env.noLifetimeFor at hnone
  unfold Env.EndLifetimes at hend
  obtain ⟨-, hend⟩ := hend
  generalize Ω.bindings = bindings at hall hnone hend hHb
  generalize Ω'.bindings = bindings' at hend ⊢
  intro p' hp'
  induction hend with
  | nil =>
      simp at hp'
  | @cons p p' ps ps' hhead htail ih =>
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact Value.AllValidLifetimes.endLifetimes hmap hmapH
          (hall p (by simp))
          (hnone p (by simp)) (hHb p (by simp)) hhead.2
      · exact ih
          (fun q hq => hall q (by simp [hq]))
          (fun q hq => hnone q (by simp [hq]))
          (fun q hq => hHb q (by simp [hq]))
          hp'

/-- `BC.Subtype.endLifetimesCtx_alpha` from a well-formed layout source. -/
private theorem Subtype.endLifetimesCtx_alphaRecL {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.Subtype D Δ Γ Α τ₀ τ₁)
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
    {inside : Bool} {τ τ' : BC.Value}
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
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.Subtype D Δ Γ Α τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.Subtype D Δ Γ' Α τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alphaRecL hD hctx hΑ h hw.toLayout h₀ h₁

/-- `Forgettable.endLifetimesCtx_alphaRecL` from a well-formed source. -/
private theorem Forgettable.endLifetimesCtx_alphaRec {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    BC.Forgettable D Δ Γ' Α inside τ' :=
  Forgettable.endLifetimesCtx_alphaRecL hD hctx hΑ h hw.toLayout hend

/-- The BC view of a value with well-formed embedded BC types is a well-formed layout. -/
private theorem bcwf {Δ : TyVarCtx} {v : Value} (h : v.BCWellFormed D Δ)
    (hD : D.WellFormed := by assumption) :
    v.toBC.WellFormedLayout D Δ.toBC :=
  BC.Value.WellFormedL.toLayout h.toBC h.toBC_closed

private theorem wfLatest {Δ : BC.TyVarCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture τ_f τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
  · rw [heq]; exact hf
  · exact hs _ hmem

/-- `BC.SharedSubtype.endLifetimesRec` from a well-formed source, whose
    closedness carries over to the target. -/
private theorem sharedEndWF {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  BC.SharedSubtype.endLifetimesRec hD hctx h hw.toL h₀ h₁ hw.closed
    ((h.closed_iff hD).mp hw.closed)

/-- `BC.Subtype.endLifetimesCtxRec` from a well-formed source. -/
private theorem subtypeEndWF {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.ExtSubtype D Δ (.ext Γ) ∅ .regular τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.ExtSubtype D Δ (.ext Γ') ∅ .regular τ'₀ τ'₁ := by
  have hc₁ : τ₁.Closed := (BC.ExtSubtype.closed_iff hD h).mp hw.closed
  have h₀' : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀ := by
    rw [BC.Value.sanitize_of_LC τ₀ [] hw.closed]; exact h₀
  have h₁' : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁ := by
    rw [BC.Value.sanitize_of_LC τ₁ [] hc₁]; exact h₁
  exact h.endLifetimesSan hD hctx hw.toL h₀' h₁' hw.closed hc₁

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
    ∀ (τ : BC.Value), BCValueAllFrozenDeep Γ τ →
      BCValueAllFrozenDeep Γ (τ.mapOptLifetimesNoLayout g) := by
  suffices H : ∀ (τ : BC.Value) (Γ : BC.LftCtx) (g : Option Lifetime → Option Lifetime),
      g none = none → (∀ α : Option Lifetime, BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ (g α)) →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ (τ.mapOptLifetimesNoLayout g) from
    fun τ => H τ Γ g hg0 hg
  refine BC.Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case var => intros; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case bot => intros; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case symbolic => intros; simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
  case tuple =>
    intro τs ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
    exact ih σ hσ Γ g hg0 hg (h σ hσ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ihp Γ g hg0 hg h.2.1, ihc Γ g hg0 hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, ih Γ g hg0 hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, frozenOpt_mapFree hg h.2.1, ihp Γ g hg0 hg h.2.2.1,
      ihc Γ g hg0 hg h.2.2.2.1, ihf Γ g hg0 hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨frozenOpt_mapFree hg h.1, frozenOpt_mapFree hg h.2.1, ihp Γ g hg0 hg h.2.2.1,
      ihf Γ g hg0 hg h.2.2.2⟩
  case box =>
    intro τ ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ih Γ g hg0 hg h
  case adt =>
    intro T αs τs ih Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact frozenOpt_mapFree hg (h.1 β hβ)
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ Γ g hg0 hg (h.2 σ hσ)
  case cons =>
    intro T n τs υs _ ihυ Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    intro υ hυ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
    exact ihυ σ hσ Γ g hg0 hg (h σ hσ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ g hg0 hg h
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep] at h ⊢
    exact ⟨ih₀ Γ g hg0 hg h.1, ih₁ Γ g hg0 hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ g hg0 hg h
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
      ((BC.Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes) n
    obtain ⟨hC, hfz, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono fun x hx => Finset.mem_union_left _ hx)
    have hfr' : BC.Fresh n βs (Γ.lifetimes ∪
        ((BC.Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes) :=
      hfr.mono fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx
    obtain ⟨hlC, hlτs, hlτ⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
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
    have hcomp : ∀ v : BC.Value,
        (∀ x ∈ v.allLifetimes, x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.openBody (βs.map some)).mapOptLifetimesNoLayout (BC.Lifetime.fixOn βs g)) →
        BCValueAllFrozenDeep (Γ.addFrozen βs)
          ((v.mapOptLifetimesNoLayout g).openBody (βs.map some)) := by
      intro v hv hval
      have hfix := BC.Value.mapOptLifetimesNoLayout_fixOn g (τ := v)
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, BC.Value.openBody,
        ← BC.Value.mapOptLifetimesNoLayout_openLft _ _ (BC.Lifetime.fixOn_map βs g)]
      exact hval
    have hCeq : BC.LftVarConstraint.openBody (βs.map some) (BC.LftVarConstraint.mapFree g C) =
        BC.LftVarConstraint.mapFree (BC.Lifetime.fixOn βs g)
          (BC.LftVarConstraint.openBody (βs.map some) C) := by
      rw [← BC.LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← BC.LftVarConstraint.mapFree_openBody _ (BC.Lifetime.fixOn_map βs g)]
    simp only [BC.Value.mapOptLifetimesNoLayout, BCValueAllFrozenDeep]
    refine ⟨βs, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [BC.Value.mapOptLifetimesNoLayout] using hfr'
    · rw [hCeq]
      exact BC.LftVarConstraint.LC_mapFree hC
    · intro α hα
      rw [hCeq, BC.LftVarConstraint.mem_lifetimes_iff] at hα
      obtain ⟨c, hc, hα⟩ := hα
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hend : ∀ e : Option BC.LftVar,
          (∀ a ∈ BC.LftVar.freeLifetimes e, a ∈ BC.LftVarConstraint.lifetimes
            (BC.LftVarConstraint.openBody (βs.map some) C)) →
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
  | @fnPtr Ξ Ξ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs hτ hτ' hfr hΞ' hlen hlen' hends hcl
      hend₀ hcl₀ hCcl hC' ihs ih₀ =>
      subst hτ hτ' hΞ' hcl₀ hC'
      intro Γ havoid h
      -- deep frozenness only depends on the frozen lifetimes: work in `Γ.frozenOnly`,
      -- whose lifetimes are frozen, hence live in `Ξ`
      have h₁ : BCValueAllFrozenDeep Γ.frozenOnly (.fnPtr n C τs τ₀) :=
        BCValueAllFrozenDeep.mono_core _ (Γ := Γ) (Γ' := Γ.frozenOnly) (fun x hx => hx) h
      refine BCValueAllFrozenDeep.mono_core _ (Γ := Γ.frozenOnly) (Γ' := Γ) (fun x hx => hx) ?_
      have hΓ₁ : ∀ x ∈ Γ.frozenOnly.lifetimes, x ∈ Ξ.lifetimes := by
        intro x hx
        have hxf : x ∈ Γ.frozen := by
          simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
            Finset.mem_image] at hx
          rcases hx with (hx | hx) | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
          · exact hx
          · exact hx
          · exact (Γ.frozenOnly.liveValid c hc).1
          · exact (Γ.frozenOnly.liveValid c hc).2
        simp only [BC.LftCtx.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (havoid x hxf))
      have hfrβ : BC.Fresh n βs (Γ.frozenOnly.lifetimes ∪ (BC.Value.fnPtr n C τs τ₀).allLifetimes) :=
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
      have hτs' : τs' = τs''.map (BC.Value.closeBody βs) := by
        apply List.ext_getElem (by simp; omega)
        intro k h₁ h₂
        simp only [List.getElem_map]
        exact hcl k (by omega)
      subst hτs'
      simp only [BCValueAllFrozenDeep]
      refine ⟨βs, ?_, ?_, ?_, ?_, ?_⟩
      · refine BC.Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hx => ?_
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hfr.not_mem hβ (Finset.mem_union_left _ (hΓ₁ β hx))
        · exact BC.Value.not_mem_allLifetimes_fnPtr_closeBody hβ n _ τs'' τ''₀ hx
      · rw [BC.LftOptConstraint.openBody_closeBody]
        exact BC.LftVarConstraint.closed_map_toVar _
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
    ∀ {τ τ' : BC.Value}, BC.Value.EndLifetimes D Ξ τ τ' →
      BCValueAllFrozenDeep Γ τ → BCValueAllFrozenDeep Γ τ' :=
  fun hend h => BCValueAllFrozenDeep.endLifetimes_core hend havoid h

/-- The LLBCα counterpart: lifetime ending preserves `frozen_value`. It is
    stated as a `Frozen`-preservation rather than a syntactic equality because
    `EndValue-Bottom-None` and `EndValue-Bottom-Some` let the bottom annotation
    be replaced by any compatible type. -/
private theorem Value.Frozen.endLifetimes
    {Γ : BC.LftCtx} {Ξ : LftCtx}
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
  | ghost hs ht hi ih =>
      subst_vars
      intro h
      simp only [Value.Frozen] at h ⊢
      exact ih h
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
        (if_pos BC.LftDead.empty) (fun α hα => ?_) _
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
      rename_i βs βs' τs' ρs' υs υs' ηs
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
          unfold BorrowCheck.BC.LftCtx.endLft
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

/-- Ending lifetimes transports extended subtyping in `ext(Γ)` at an enclosing
    shared-loan set fixed by the ending; the lifetime of a mode
    `shared-exists(ρ^?)` is ended with the types. -/
private theorem ExtSubtype.endLifetimesRec {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) {m : BC.ExtSubtypeMode}
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value}
    (h : BC.ExtSubtype D Δ (.ext Γ) Α m τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.ExtSubtype D Δ (.ext Γ') Α (m.endLft Ξ) τ'₀ τ'₁ := by
  have ht := BC.ExtSubtype.endLifetimesImage hD hctx h hw.toL h₀ h₁ hw.closed
  have hA : Α.image (BC.LftCtx.endLft Ξ) = Α := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hΑ y hy]
      exact hy
    · intro hx
      exact ⟨x, hx, hΑ x hx⟩
  rwa [hA] at ht

/-- `ExtSubtype.endLifetimesRec` in the regular mode. -/
private theorem ExtSubtype.endLifetimesCtx_alphaRec {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value}
    (h : BC.ExtSubtype D Δ (.ext Γ) Α .regular τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.ExtSubtype D Δ (.ext Γ') Α .regular τ'₀ τ'₁ :=
  ExtSubtype.endLifetimesRec hD hctx hΑ h hw h₀ h₁

/-- `ExtSubtype.endLifetimesRec` at the empty shared-loan set. -/
private theorem extSubtypeEndWF {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} (hctx : BC.EndCtx Γ Γ' Ξ) {m : BC.ExtSubtypeMode}
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.ExtSubtype D Δ (.ext Γ) ∅ m τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.ExtSubtype D Δ (.ext Γ') ∅ (m.endLft Ξ) τ'₀ τ'₁ :=
  ExtSubtype.endLifetimesRec hD hctx (fun _ hx => absurd hx (by simp)) h hw h₀ h₁

/-- Ending the lifetimes of a shared borrow whose lifetime is valid (empty or live)
    keeps that lifetime. -/
private theorem endLifetimes_shrBorrow_valid {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ τ' : BC.Value} (hα : BC.LftLiveOpt Ξ α) (h : BC.Value.EndLifetimes D Ξ τ τ') :
    BC.Value.EndLifetimes D Ξ (.shrBorrow α τ) (.shrBorrow α τ') := by
  cases α with
  | none => exact .shrBorrowDead rfl rfl .empty h
  | some a => exact .shrBorrowLive rfl rfl hα h

/-- An ending `τ'` (in `Ξ`) of a well-formed type `τ` is related to `τ` both ways by extended
    subtyping in `ext(Γ)` when the lifetimes dead in `Ξ` are dead in `Γ`: `τ'` is
    layout-equivalent to the canonical ending `τ.mapOptLifetimes end_Ξ`
    (`BC.ExtSubtype.of_layout`), whose lifetimes are equivalent in `Γ` to those of `τ`
    (`BC.ExtSubtype.of_mapOpt_equiv`, `end_Ξ(α^?) ≡ α^?`). -/
private theorem extSubtype_endLifetimes_self {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ Ξ : BC.LftCtx} (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ x) (Α : BC.LftSet)
    (m : BC.ExtSubtypeMode) {τ τ' : BC.Value} (hw : τ.WellFormed D Δ)
    (h : τ.EndLifetimes D Ξ τ') :
    BC.ExtSubtype D Δ (.ext Γ) Α m τ' τ ∧ BC.ExtSubtype D Δ (.ext Γ) Α m τ τ' := by
  have hcl : τ.Closed := hw.closed
  have hw' : τ'.WellFormed D Δ := h.wf_fwd hD hw
  have hwc : (τ.mapOptLifetimes Ξ.endLft).WellFormed D Δ :=
    BC.Value.wellFormed_mapOptLifetimes hD _ hw
  have hlay := BC.ExtSubtype.of_layout (Γ := .ext Γ) hD
    (h.layoutEquivalent_mapOpt hD (Δ := Δ) hw.toL hcl) hw'.closed hwc.closed hw'.toL hwc.toL
    Α m rfl (BC.ExtLftCtx.noForbidden_ext Γ _) (BC.ExtLftCtx.noForbidden_ext Γ _)
  have hequiv : ∀ g₁ g₂ : Option Lifetime → Option Lifetime,
      (∀ x, BC.LftEq Γ (g₁ x) (g₂ x)) →
      BC.ExtSubtype D Δ (.ext Γ) Α m (τ.mapOptLifetimes g₁) (τ.mapOptLifetimes g₂) :=
    fun g₁ g₂ hg => BC.ExtSubtype.of_mapOpt_equiv hD τ hw (.ext Γ) Α m g₁ g₂ rfl
      (fun x _ => ⟨hg x, BC.ExtLftCtx.notForbidden_ext Γ _, BC.ExtLftCtx.notForbidden_ext Γ _⟩)
  have heq : ∀ x, BC.LftEq Γ (Ξ.endLft x) x := by
    intro x
    by_cases hd : BC.LftDead Ξ x
    · rw [BC.LftCtx.endLft, if_pos hd]
      exact ⟨.deadLe .empty, .deadLe (hΞ x hd)⟩
    · rw [BC.LftCtx.endLft, if_neg hd]
      exact ⟨.refl rfl, .refl rfl⟩
  have hdown := hequiv Ξ.endLft (fun α => α) heq
  have hup := hequiv (fun α => α) Ξ.endLft (fun x => ⟨(heq x).2, (heq x).1⟩)
  rw [BC.Value.mapOptLifetimes_id] at hdown hup
  exact ⟨BC.ExtSubtype.trans_ext hlay.1 hdown, BC.ExtSubtype.trans_ext hup hlay.2⟩

/-- Ending lifetimes transports a pinned view (a chain with the budget `Lifetime`)
    of a dead or cyclic mutable borrow, the lifetimes being ended in the context `Γ` of the
    view itself (`Γ' = Ξ = Γ`, the case `kill(Γ, Α)` of Reorg-EndLifetimes): the ended
    endpoints are related to the original ones in `ext(Γ)`, around which the original chain
    is kept. -/
private theorem extSubtypePinnedEnd {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {m : BC.ExtSubtypeMode}
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value}
    (h : Pin D Δ (.ext Γ) ∅ m τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ.toBC)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀) (h₁ : τ₁.EndLifetimes D Γ τ'₁) :
    Pin D Δ (.ext Γ) ∅ m τ'₀ τ'₁ :=
  have hs₀ := (extSubtype_endLifetimes_self hD (fun _ hx => hx) ∅ m hw h₀).1
  Pin.cons hD (hs₀.wf_bwd hD hw) hs₀ (Pin.snoc hD (h.wf_fwd hD hw) h
    (extSubtype_endLifetimes_self hD (fun _ hx => hx) ∅ m (h.wf_fwd hD hw) h₁).2)

private theorem subtypeSequence.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : BC.LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) :
    ∀ {τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      subtypeSequence D Δ (.ext Γ) Α τ_f τs →
      BC.Value.WellFormed D Δ.toBC τ_f →
      τ_f.EndLifetimes D Ξ τ'_f →
      List.Forall₂ (BC.Value.EndLifetimes D Ξ) τs τs' →
      subtypeSequence D Δ (.ext Γ') Α τ'_f τs' := by
  intro τ_f τ'_f τs τs' hseq hwf hf hs
  induction hs generalizing τ_f τ'_f with
  | nil =>
      trivial
  | @cons τ τ' τs τs' hτ htail ih =>
      have hseq1 := hseq.1
      rw [BC.ExtLftCtx.seal_ext] at hseq1
      exact ⟨by
          rw [BC.ExtLftCtx.seal_ext]
          exact ExtSubtype.endLifetimesCtx_alphaRec hD hctx hΑ hseq1 hwf hf hτ,
        ih hseq.2 (hseq.1.wf_fwd hD hwf) hτ⟩

/-- Ending the lifetimes of a list of well-formed BC types yields well-formed
    BC types. -/
private theorem BCValues.wellFormed_endLifetimes {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Ξ : BC.LftCtx}
    {τs τs' : List BC.Value}
    (hs : List.Forall₂ (BC.Value.EndLifetimes D Ξ) τs τs')
    (hwf : ∀ τ ∈ τs, BC.Value.WellFormed D Δ τ) :
    ∀ τ ∈ τs', BC.Value.WellFormed D Δ τ := by
  induction hs with
  | nil => intro τ hτ; simp at hτ
  | @cons σ σ' σs σs' hσ _ ih =>
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hσ.wf_fwd hD (hwf σ (by simp))
      · exact ih (fun ρ hρ => hwf ρ (by simp [hρ])) τ hmem
private theorem BC.endLifetime_eq_self'
    {Ξ : BC.LftCtx} {α : Option Lifetime}
    (hα : BC.LftLiveOpt Ξ α) :
    BC.LftCtx.endLft Ξ α = α :=
  BorrowCheck.BC.LftCtx.endLft_eq_self hα

private theorem SharedEndCtx.terminal
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : BC.EndCtx (Γ.killSet Alpha)
      (Γ.killSet Alpha) (Γ.killSet Alpha)) :
    SharedEndCtx (Γ.killSet Alpha)
      (Γ.killSet Alpha) (Γ.killSet Alpha) where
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
    {ηs : List Lifetime}
    (h : (Value.adt T n b αs τs vs ηs).AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h.1
  | some αs => exact h.2.2.1

/-! ### Forgettability across a lifetime-ending step, in the context of the ending

The premises of LLBCα forgettability on BC types are chains (Forgettable-MutableBorrow,
-CyclicMutableBorrow, -ReservedLoan) and `chain_forget` leaves, both of which accept steps
binding nothing: an ending of a BC type is related to the type itself in `ext(Γ)` when the
lifetimes ended are dead in `Γ` (`extSubtype_endLifetimes_self`), so the ended premises are
the original ones padded by such steps. -/

/-- A `chain_forget` premise of a BC type gives one of its endings. -/
private theorem chainForget.endK {Δ : TyVarCtx} (hD : D.WellFormed) {Γ Ξ : BC.LftCtx}
    (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ x) {μ : Option Lifetime} {Α : BC.LftSet}
    {U : Multiset Lifetime} {inside : Bool} {τ τ' : BC.Value} (hw : τ.WellFormed D Δ.toBC)
    (he : τ.EndLifetimes D Ξ τ') (h : chainForget D Δ (.ext Γ) μ Α U inside τ) :
    chainForget D Δ (.ext Γ) μ Α U inside τ' := by
  obtain ⟨Y₁, X, τ'', hY, hc, hch, hf⟩ := h
  exact ⟨Y₁, X, τ'', hY, hc,
    Chain.cons (extSubtype_endLifetimes_self hD hΞ Α .regular hw he).1 hch, hf⟩

/-- A chain between BC types gives one between their endings. -/
private theorem Chain.endK {Δ : TyVarCtx} (hD : D.WellFormed) {Γ Ξ : BC.LftCtx}
    (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ x) {Y : Multiset Lifetime}
    {a b a' b' : BC.Value} (hw : a.WellFormed D Δ.toBC) (ha : a.EndLifetimes D Ξ a')
    (hb : b.EndLifetimes D Ξ b') (h : Chain D Δ (.ext Γ) Y ∅ .regular a b) :
    Chain D Δ (.ext Γ) Y ∅ .regular a' b' :=
  Chain.cons (extSubtype_endLifetimes_self hD hΞ ∅ .regular hw ha).1
    (h.snoc (extSubtype_endLifetimes_self hD hΞ ∅ .regular (h.wf_fwd hD hw) hb).2)

/-- Ending the latest future type of a sequence. -/
private theorem latestFuture_endLifetimes {Ξ : BC.LftCtx} :
    ∀ {τs τs' : List BC.Value} {τ_f τ'_f : BC.Value}, τ_f.EndLifetimes D Ξ τ'_f →
      (hlen : τs.length = τs'.length) →
      (∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Ξ τs[i] (τs'[i]'(hlen ▸ hi))) →
      (latestFuture τ_f τs).EndLifetimes D Ξ (latestFuture τ'_f τs')
  | [], [], _, _, hf, _, _ => hf
  | [], _ :: _, _, _, _, hlen, _ => absurd hlen (by simp)
  | _ :: _, [], _, _, _, hlen, _ => absurd hlen (by simp)
  | τ :: τs, τ' :: τs', _, _, _, hlen, h => by
      have hlen' : τs.length = τs'.length := by simpa using hlen
      exact latestFuture_endLifetimes (τs := τs) (τs' := τs') (h 0 (by simp)) hlen'
        (fun i hi => h (i + 1) (by simp; omega))

/-- The latest future type of well-formed types is well formed. -/
private theorem latestFuture_wellFormed {Δ : BC.TyVarCtx} :
    ∀ {τs : List BC.Value} {τ_f : BC.Value}, τ_f.WellFormed D Δ →
      (∀ τ ∈ τs, τ.WellFormed D Δ) → (latestFuture τ_f τs).WellFormed D Δ
  | [], _, hf, _ => hf
  | τ :: τs, _, _, h =>
      latestFuture_wellFormed (τs := τs) (τ_f := τ) (h τ (by simp))
        (fun t ht => h t (by simp [ht]))

/-- Ending a mutable loan whose lifetime is valid keeps that lifetime. -/
private theorem endLifetimes_mutLoan_valid {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ τ' : BC.Value} (hα : BC.LftLiveOpt Ξ α) (h : BC.Value.EndLifetimes D Ξ τ τ') :
    BC.Value.EndLifetimes D Ξ (.mutLoan α τ) (.mutLoan α τ') := by
  cases α with
  | none => exact .mutLoanDead rfl rfl .empty h
  | some a => exact .mutLoanLive rfl rfl hα h

/-- Ending a mutable borrow whose lifetime is valid keeps that lifetime. -/
private theorem endLifetimes_mutBorrow_valid {Ξ : BC.LftCtx} {α : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : BC.Value} (hα : BC.LftLiveOpt Ξ α)
    (hp : BC.Value.EndLifetimes D Ξ τ_p τ'_p) (hc : BC.Value.EndLifetimes D Ξ τ_c τ'_c) :
    BC.Value.EndLifetimes D Ξ (.mutBorrow α τ_p τ_c) (.mutBorrow α τ'_p τ'_c) := by
  cases α with
  | none => exact .mutBorrowDead rfl rfl .empty hp hc
  | some a => exact .mutBorrowLive rfl rfl hα hp hc

/-- Ending a reserved borrow whose lifetimes are valid keeps them. -/
private theorem endLifetimes_resBorrow_valid {Ξ : BC.LftCtx} {α β : Option Lifetime}
    {τ_p τ'_p τ_f τ'_f : BC.Value} (hα : BC.LftLiveOpt Ξ α) (hβ : BC.LftLiveOpt Ξ β)
    (hp : BC.Value.EndLifetimes D Ξ τ_p τ'_p) (hf : BC.Value.EndLifetimes D Ξ τ_f τ'_f) :
    BC.Value.EndLifetimes D Ξ (.resBorrow α τ_p β τ_f) (.resBorrow α τ'_p β τ'_f) :=
  .resBorrow rfl rfl (BC.LftCtx.endLft_eq_self hα).symm (BC.LftCtx.endLft_eq_self hβ).symm hp hf

/-- A mutable loan type of a well-formed type is well formed. -/
private theorem wellFormed_mutLoan {Δ : BC.TyVarCtx} {α : Option Lifetime} {τ : BC.Value}
    (h : τ.WellFormed D Δ) : (BC.Value.mutLoan α τ).WellFormed D Δ := by
  refine BC.Value.WellFormed.mutLoan_iff.mpr ⟨h, ?_⟩
  cases α with
  | none => simp [BC.LftVar.ClosedIn]
  | some a => simp [BC.LftVar.ClosedIn]

/-- Extending a context by constraints (no new lifetime) keeps its dead lifetimes dead. -/
private theorem lftDead_extend_nil {Γ : BC.LftCtx} {C : List BC.LftOptConstraint}
    {x : Option Lifetime} (h : BC.LftDead Γ x) : BC.LftDead (Γ.extend [] C) x := by
  cases h with
  | mem hn =>
      refine .mem fun hl => hn ?_
      rw [BC.LftCtx.extend_eq_killSet] at hl
      simp only [BC.LftCtx.killSet, Finset.mem_filter] at hl
      rcases BC.LftCtx.mem_extendPre_live.mp hl.1 with hm | hm
      · exact hm
      · exact absurd hm List.not_mem_nil
  | empty => exact .empty

/-- The context of the fields in Forgettable-Adt, from `ext(Γ)`. -/
private theorem ext_extendC_withConsumed (Γ : BC.LftCtx) (C : List BC.LftOptConstraint)
    (c : Bool) :
    ((BC.ExtLftCtx.ext Γ).extendC C).withConsumed
        (if c then ((BC.ExtLftCtx.ext Γ).extendC C).consumed else ∅) =
      .ext (Γ.extend [] C) := by
  cases c with
  | false =>
      simp [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend,
        BC.ExtLftCtx.ext]
  | true =>
      simp [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend,
        BC.ExtLftCtx.ext]

/-- **LLBCα forgettability across a lifetime-ending step, in a context where the ended
    lifetimes are dead.** Induction on the ending; `μ^?`, `Α` and the budgets are kept (the
    ending keeps the hidden lifetimes). -/
private theorem ForgettableU.endK {Δ : TyVarCtx} (hD : D.WellFormed) {Ξ : LftCtx} :
    ∀ {v v' : Value}, v.EndLifetimes D Ξ v' →
      ∀ {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
        {inside : Bool},
        (∀ x, BC.LftDead Ξ x → BC.LftDead Γ x) →
        ForgettableU D Δ (.ext Γ) μ Α Y U inside v →
        v.noLifetimeFor Ξ → v.WeakWellFormed D Δ →
        ForgettableU D Δ (.ext Γ) μ Α Y U inside v' := by
  intro v v' hend
  induction hend with
  | lit hv hv' =>
    intro Γ μ Α Y U inside _ _ _ _
    subst hv'
    exact .lit rfl
  | var hv hv' _ ih =>
    intro Γ μ Α Y U inside _ hf _ _
    subst hv hv'
    cases hf with
    | var he htf =>
        cases he
        exact .var rfl htf
    | _ => simp only [reduceCtorEq] at *
  | mutLoan hv hv' hτf hlen hτs =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | mutLoan he hcf =>
        cases he
        exact .mutLoan rfl (chainForget.endK hD hΞ
          (wellFormed_mutLoan (latestFuture_wellFormed hww.1 (fun t ht => (hww.2 t ht).1)))
          (endLifetimes_mutLoan_valid (α := some _) hnone.2
            (latestFuture_endLifetimes hτf hlen hτs)) hcf)
    | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv hv' hτf hlen hτs =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | cyclicMutLoan he hcf =>
        cases he
        exact .cyclicMutLoan rfl (chainForget.endK hD hΞ
          (wellFormed_mutLoan (latestFuture_wellFormed hww.1 (fun t ht => (hww.2 t ht).1)))
          (endLifetimes_mutLoan_valid hnone (latestFuture_endLifetimes hτf hlen hτs)) hcf)
    | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hv' _ ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | fakeMutLoan he hdead hin =>
        cases he
        exact .fakeMutLoan rfl hdead (ih hΞ hin hnone.2 hww)
    | _ => simp only [reduceCtorEq] at *
  | shrLoan hv hv' _ ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | shrLoan he hcond hin =>
        cases he
        exact .shrLoan rfl hcond (ih hΞ hin hnone.2 hww)
    | _ => simp only [reduceCtorEq] at *
  | shrBorrow hv hv' _ _ =>
    intro Γ μ Α Y U inside _ _ _ _
    subst hv'
    exact .shrBorrow rfl
  | deadShrBorrow hv hv' _ _ =>
    intro Γ μ Α Y U inside _ _ _ _
    subst hv'
    exact .deadShrBorrow rfl
  | @resBorrow _ _ res _ _ _ _ _ _ _ _ _ _ _ _ _ hv hv' hp hlen hτs h0 hτf =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    have hbc := (Value.EndLifetimes.resBorrow rfl rfl hp hlen hτs h0 hτf).toBC hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    cases hf with
    | resBorrow he hres hmut =>
        cases he
        cases res with
        | true =>
            simp only [Value.toBC] at hbc hwbc
            exact .resBorrow rfl (fun _ => chainForget.endK hD hΞ hwbc hbc (hres rfl)) nofun
        | false =>
            simp only [Value.toBC] at hbc hwbc
            exact .resBorrow rfl nofun (fun _ => chainForget.endK hD hΞ hwbc hbc (hmut rfl))
    | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hv' hp hτf hb ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    have hbc := (Value.EndLifetimes.activatedResBorrow rfl rfl hp hτf hb).toBC hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    simp only [Value.toBC] at hbc hwbc
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | activatedResBorrow he hcf hin =>
        cases he
        exact .activatedResBorrow rfl (chainForget.endK hD hΞ hwbc hbc hcf)
          (ih hΞ hin hnone.2.2 hww.2.1)
    | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv hv' hp hlen hτs h0 hτf =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    have hbc := (Value.EndLifetimes.cyclicResBorrow rfl rfl hp hlen hτs h0 hτf).toBC hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    simp only [Value.toBC] at hbc hwbc
    cases hf with
    | cyclicResBorrow he hcf =>
        cases he
        exact .cyclicResBorrow rfl (chainForget.endK hD hΞ hwbc hbc hcf)
    | _ => simp only [reduceCtorEq] at *
  | resLoan hv hv' hp hc hτf hlen hτs ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | resLoan he hY₁ hcons hchain _ hin hcf =>
        cases he
        rw [BC.ExtLftCtx.kill_ext] at hchain
        refine .resLoan rfl hY₁ hcons ?_ (by
            rw [BC.ExtLftCtx.kill_ext]
            exact BC.ExtLftCtx.noForbidden_ext _ _)
          (ih hΞ hin hnone.2.2.2.2 hww.1)
          (chainForget.endK hD hΞ
            (wellFormed_mutLoan (latestFuture_wellFormed hww.2.2.2.2.1
              (fun t ht => (hww.2.2.2.2.2 t ht).1)))
            (endLifetimes_mutLoan_valid hnone.2.2.2.1 (latestFuture_endLifetimes hτf hlen hτs))
            hcf)
        rw [BC.ExtLftCtx.kill_ext]
        exact Chain.endK hD (fun x hx => (hΞ x hx).kill_mono _)
          (Value.WeakWellFormed.toBCWF hww.1 hD) (hc.toBC hnone.2.2.2.2) hp hchain
    | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hv' hp hc hτf _ ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | activatedResLoan he hnf hcf hin =>
        cases he
        exact .activatedResLoan rfl (BC.ExtLftCtx.notForbidden_ext _ _)
          (chainForget.endK hD hΞ
            (wellFormed_mutLoan (BC.Value.WellFormed.resLoan_iff.mp hww.1).2.2.2.2.1)
            (endLifetimes_mutLoan_valid hnone.2.1 hτf) hcf)
          (ih hΞ hin hnone.2.2 hww.2.1)
    | _ => simp only [reduceCtorEq] at *
  | ghost hv hv' _ ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | ghost he hin =>
        cases he
        exact .ghost rfl (ih hΞ hin hnone hww)
    | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hv' hτf hlen hτs _ _ =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | cyclicResLoan he hcf =>
        cases he
        exact .cyclicResLoan rfl (chainForget.endK hD hΞ
          (wellFormed_mutLoan (latestFuture_wellFormed hww.2.1 (fun t ht => (hww.2.2 t ht).1)))
          (endLifetimes_mutLoan_valid (α := some _) hnone.2.1
            (latestFuture_endLifetimes hτf hlen hτs)) hcf)
    | _ => simp only [reduceCtorEq] at *
  | box hv hv' _ ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | box he hin =>
        cases he
        exact .box rfl (ih hΞ hin hnone hww)
    | _ => simp only [reduceCtorEq] at *
  | botNone hv hv' _ =>
    intro Γ μ Α Y U inside _ _ _ _
    subst hv'
    exact .bot rfl
  | botSome hv hv' _ _ _ =>
    intro Γ μ Α Y U inside _ _ _ _
    subst hv'
    exact .bot rfl
  | tuple hv hv' hlen hvs ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | tuple he hlenY hsumY hhid hlenU hsumU hUY hall =>
        cases he
        refine .tuple rfl (by omega) hsumY (fun i hi hi' => ?_) (by omega) hsumU hUY
          (fun i hi hi' hi'' => ?_)
        · rw [(hvs i (by omega)).hiddenOf_eq]
          exact hhid i (by omega) hi'
        · exact ih i (by omega) hΞ (hall i (by omega) hi' hi'')
            (hnone _ (List.getElem_mem _))
            (Values.WeakWellFormed.get hww (List.getElem?_eq_getElem (by omega)))
    | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hv' _ hp hc ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | mutBorrow he hY₁ hcons hchain _ hin =>
        cases he
        rw [BC.ExtLftCtx.kill_ext] at hchain
        refine .mutBorrow rfl hY₁ hcons ?_ (by
            rw [BC.ExtLftCtx.kill_ext]
            exact BC.ExtLftCtx.noForbidden_ext _ _)
          (ih hΞ hin hnone.2.2 hww.2.1)
        rw [BC.ExtLftCtx.kill_ext]
        exact Chain.endK hD (fun x hx => (hΞ x hx).kill_mono _)
          (Value.WeakWellFormed.toBCWF hww.2.1 hD) (hc.toBC hnone.2.2) hp hchain
    | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hv' _ _ _ _ =>
    intro Γ μ Α Y U inside _ _ _ _
    subst hv'
    exact .deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)
  | cyclicMutBorrow hv hv' _ hp _ hc hcc ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | cyclicMutBorrow he hY₁ hcons hchain hin =>
        cases he
        refine .cyclicMutBorrow rfl hY₁ hcons
          (Chain.endK hD hΞ hww.2.2.2.2.1 hc hp hchain) ?_
        rw [hcc.hiddenOf_eq]
        refine (ih hΞ hin hnone.2 hww.2.2.1).change_alpha_wc (fun β hβ => ?_)
        by_cases hl : BC.LftLiveOpt Ξ β
        · refine Or.inr (Or.inl ?_)
          simp only [BC.LftSet.validIn, Finset.mem_filter]
          exact ⟨hβ, hl⟩
        · refine Or.inl (hΞ β ?_)
          by_contra hd
          exact hl (BC.LftLiveOpt.of_not_dead hd)
    | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hv' _ hτf hlen hτs ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | virtualMutLoan he hcf hin =>
        cases he
        exact .virtualMutLoan rfl (chainForget.endK hD hΞ
          (wellFormed_mutLoan (latestFuture_wellFormed hww.2.2.1
            (fun t ht => (hww.2.2.2 t ht).1)))
          (endLifetimes_mutLoan_valid (α := some _) hnone.2.1
            (latestFuture_endLifetimes hτf hlen hτs)) hcf)
          (ih hΞ hin hnone.2.2 hww.1)
    | _ => simp only [reduceCtorEq] at *
  | @adt _ _ T _ αs _ τs _ υs _ _ hv hv' hlenα hαs hlenτ hτs hlenυ hυs ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | adt he hd _ hlenτd hn hlenvs hfold hnil hγ hγcs hΓ' hlenY hlenU _ hconsF hUY hall =>
        cases he
        subst hΓ'
        refine .adt rfl hd (by simp) (hlenτd.trans hlenτ) hn (by rw [← hlenυ]; exact hlenvs)
          (fun _ => ?_) hnil hγ hγcs rfl (hlenY.trans hlenυ) (hlenU.trans hlenυ) nofun
          (fun _ k hk hk' => ?_) hUY (fun k hk hk' hk'' => ?_)
        · obtain ⟨αs₁, hαs₁, hlα, hcf⟩ := hfold rfl
          cases hαs₁
          have hwbc : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC :=
            BC.Value.WellFormed.adt_iff.mpr ⟨⟨_, hd, by simpa using hlα, hlenτd⟩, hww.2.2,
              fun α hα => by
                obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
                exact BC.LftVar.closedIn_ofOpt [] a⟩
          exact ⟨_, rfl, hlα.trans hlenα, chainForget.endK hD hΞ hwbc
            (BC.Value.EndLifetimes.adt rfl rfl hlenα hαs hlenτ hτs) hcf⟩
        · rw [(hυs k (by omega)).hiddenOf_eq]
          exact hconsF rfl k (by omega) hk'
        · have hk₀ : k < υs.length := by omega
          have h₀ := hall k hk₀ hk' hk''
          rw [ext_extendC_withConsumed] at h₀ ⊢
          exact ih k hk₀ (fun x hx => lftDead_extend_nil (hΞ x hx)) h₀
            (hnone _ (List.getElem_mem _))
            (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hk₀))
    | _ => simp only [reduceCtorEq] at *
  | @cons _ _ _ _ _ _ υs _ _ hv hv' hlenτ _ hlenυ hυs ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | adt he hd hcons hlenτd hn hlenvs _ hnil hγ hγcs hΓ' hlenY hlenU hconsT _ hUY hall =>
        cases he
        subst hΓ'
        refine .adt rfl hd hcons (hlenτd.trans hlenτ) hn (by rw [← hlenυ]; exact hlenvs)
          nofun hnil hγ hγcs rfl (hlenY.trans hlenυ) (hlenU.trans hlenυ) (fun _ => ?_) nofun hUY
          (fun k hk hk' hk'' => ?_)
        · obtain ⟨hsY, hsU, hhid⟩ := hconsT rfl
          refine ⟨hsY, hsU, fun k hk hk' => ?_⟩
          rw [(hυs k (by omega)).hiddenOf_eq]
          exact hhid k (by omega) hk'
        · have hk₀ : k < υs.length := by omega
          have h₀ := hall k hk₀ hk' hk''
          rw [ext_extendC_withConsumed] at h₀ ⊢
          exact ih k hk₀ (fun x hx => lftDead_extend_nil (hΞ x hx)) h₀
            (hnone _ (List.getElem_mem _))
            (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hk₀))
    | _ => simp only [reduceCtorEq] at *
  | fnPtr hv hv' _ _ _ _ =>
    intro Γ μ Α Y U inside _ _ _ _
    subst hv'
    exact .fnPtr rfl
  | ifThenElse hv hv' _ _ hτ ih =>
    intro Γ μ Α Y U inside hΞ hf hnone hww
    subst hv hv'
    simp only [Value.noLifetimeFor] at hnone
    cases hf with
    | ifThenElse he hin hcf =>
        cases he
        exact .ifThenElse rfl (ih hΞ hin hnone hww.1) (chainForget.endK hD hΞ hww.2.1 hτ hcf)
    | _ => simp only [reduceCtorEq] at *

set_option hygiene false in
/-- The weak well-formedness of a sub-value, read from the unfolded `hww`. -/
local macro "ww_close" : tactic => `(tactic| first
  | assumption
  | exact hww
  | exact hww.1
  | exact hww.2.1
  | exact hww.2.2.1
  | exact hww.2.2.2.1)

/-- **Structural transport of LLBCα forgettability across a lifetime-ending
    step**, the lifetimes being ended in the context of the forgettability itself
    (`Γ' = Ξ = Γ`, the case `kill(Γ, Α)` of Reorg-EndLifetimes: `ForgettableU.endK`).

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
private theorem Forgettable.endLifetimesStructural {Δ : TyVarCtx} {Ξ : LftCtx}
    (hD : D.WellFormed) :
    ∀ {v v' : Value},
      v.EndLifetimes D Ξ v' →
      ∀ {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
        Forgettable D Δ (.ext Ξ) μ Α Y inside v →
        v.noLifetimeFor Ξ → v.WeakWellFormed D Δ →
        Forgettable D Δ (.ext Ξ) (BC.LftCtx.endLft Ξ μ) Α Y inside v' := by
  intro v v' hend μ Α Y inside hforget hnone hww
  have h := ForgettableU.endK hD hend (fun _ hx => hx) hforget hnone hww
  by_cases hd : BC.LftDead Ξ μ
  · rw [BC.LftCtx.endLft, if_pos hd]
    exact h.mu_dead_none hd
  · rw [BC.LftCtx.endLft, if_neg hd]
    exact h

/-- `Forgettable.endLifetimesStructural` at `μ^? = ∅`. -/
private theorem Forgettable.endLifetimesStructural₀ {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γv : BC.LftCtx}
    (hD : D.WellFormed)
    (_hctx : BC.EndCtx Ξ Ξ Ξ) {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') {Α : BC.LftSet} {inside : Bool}
    (hforget : Forgettable₀ D Δ (.ext Ξ) Α inside v)
    (hnone : v.noLifetimeFor Ξ)
    (_hwf : v.BCWellFormed D Δ) (hww : v.WeakWellFormed D Δ)
    (_hvv : v.AllValidLifetimes Γv)
    (_hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) :
    Forgettable₀ D Δ (.ext Ξ) Α inside v' := by
  have h := Forgettable.endLifetimesStructural hD hend hforget hnone hww
  rw [BC.LftCtx.endLft_none] at h
  have hhid : v'.hiddenOf = v.hiddenOf := hend.hiddenOf_eq
  exact h.of_hiddenOf_eq hhid

/-! ### Positional typing across a lifetime-ending step, in the context of the ending

The padding helpers (`EndPad.extSubtype_endLifetimes_selfC`, `EndPad.bcEnd_lifetimes_subset`,
`HasTypeY.noForbidden_target`, `HasTypeY.reEnd`, the BC ending inversions) are in
`LLBCA.Proofs.Typing.EndPadding`. -/

/-- Ending lifetimes keeps `own(v)`. -/
private theorem Value.EndLifetimes.own_eq {Ξ : LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') : v'.own = v.own := by
  cases hend with
  | cyclicMutBorrow h1 h2 _ _ _ _ hc =>
    subst h1 h2
    simp only [Value.own, hc.hiddenOf_eq]
  | lit h1 h2 | var h1 h2 _ | mutLoan h1 h2 _ _ _ | cyclicMutLoan h1 h2 _ _ _
  | fakeMutLoan h1 h2 _ | shrLoan h1 h2 _ | shrBorrow h1 h2 _ _ | deadShrBorrow h1 h2 _ _
  | resBorrow h1 h2 _ _ _ _ _ | activatedResBorrow h1 h2 _ _ _
  | cyclicResBorrow h1 h2 _ _ _ _ _ | resLoan h1 h2 _ _ _ _ _
  | activatedResLoan h1 h2 _ _ _ _ | ghost h1 h2 _ | cyclicResLoan h1 h2 _ _ _ _
  | box h1 h2 _ | botNone h1 h2 _ | botSome h1 h2 _ _ | tuple h1 h2 _ _
  | mutBorrow h1 h2 _ _ _ | deadMutBorrow h1 h2 _ _ _ _ | virtualMutLoan h1 h2 _ _ _ _
  | adt h1 h2 _ _ _ _ _ _ | cons h1 h2 _ _ _ _ | fnPtr h1 h2 _ _ _ _
  | ifThenElse h1 h2 _ _ _ =>
    subst h1 h2
    rfl

private theorem llEnd_tuple_inv {Ξ : LftCtx} {vs : List Value} {out : Value}
    (h : (Value.tuple vs).EndLifetimes D Ξ out) :
    ∃ vs' : List Value, out = .tuple vs' ∧ ∃ hlen : vs.length = vs'.length,
      ∀ i (hi : i < vs.length), Value.EndLifetimes D Ξ vs[i] (vs'[i]'(hlen ▸ hi)) := by
  cases h with
  | tuple hs ho hlen hall =>
    cases hs
    exact ⟨_, ho, hlen, hall⟩
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_cons_inv {Ξ : LftCtx} {T : String} {n : Nat}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {out : Value}
    (h : (Value.adt T n true αs? τs υs ηs).EndLifetimes D Ξ out) :
    αs? = none ∧ ∃ (ρs : List BC.Value) (υs' : List Value),
      out = .adt T n true none ρs υs' ηs ∧
      (∃ hlenτ : τs.length = ρs.length,
        ∀ j (hj : j < τs.length), BC.Compat D τs[j] (ρs[j]'(hlenτ ▸ hj))) ∧
      ∃ hlen : υs.length = υs'.length,
        ∀ k (hk : k < υs.length), Value.EndLifetimes D Ξ υs[k] (υs'[k]'(hlen ▸ hk)) := by
  cases h with
  | cons hs ho hlenτ hcomp hlen hall =>
    cases hs
    exact ⟨rfl, _, _, ho, ⟨hlenτ, hcomp⟩, hlen, hall⟩
  | adt hs =>
    cases hs
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_mutBorrow_inv {Ξ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c out : Value}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).EndLifetimes D Ξ out) :
    ∃ τ'_p_0 τ'_p v'_c, out = .mutBorrow ℓ α₀ α τ'_p_0 τ'_p v'_c ∧
      τ_p_0.EndLifetimes D Ξ τ'_p_0 ∧ τ_p.EndLifetimes D Ξ τ'_p ∧
      Value.EndLifetimes D Ξ v_c v'_c := by
  cases h with
  | mutBorrow hs ho h₀ hp hc =>
    cases hs
    exact ⟨_, _, _, ho, h₀, hp, hc⟩
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_cyclicMutBorrow_inv {Ξ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c out : Value}
    (h : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).EndLifetimes D Ξ out) :
    ∃ τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
      out = .cyclicMutBorrow ℓ (BC.LftSet.validIn Ξ Α_c) α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c ∧
      τ_p.EndLifetimes D Ξ τ'_p ∧ τ_c.EndLifetimes D Ξ τ'_c ∧
      Value.EndLifetimes D Ξ v_c v'_c := by
  cases h with
  | cyclicMutBorrow hs ho _ hp _ hc hv =>
    cases hs
    exact ⟨_, _, _, _, _, ho, hp, hc, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_resLoan_inv {Ξ : LftCtx} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
    {v_c out : Value}
    (h : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).EndLifetimes D Ξ out) :
    ∃ τ'_p v'_c τ'_f τs', out = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs' ∧
      τ_p.EndLifetimes D Ξ τ'_p ∧ Value.EndLifetimes D Ξ v_c v'_c ∧
      τ_f.EndLifetimes D Ξ τ'_f ∧ ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Ξ τs[i] (τs'[i]'(hlen ▸ hi)) := by
  cases h with
  | resLoan hs ho hp hc hf hlen hall =>
    cases hs
    exact ⟨_, _, _, _, ho, hp, hc, hf, hlen, hall⟩
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_shrLoan_inv {Ξ : LftCtx} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v out : Value}
    (h : (Value.shrLoan vis ℓ α v).EndLifetimes D Ξ out) :
    ∃ v', out = .shrLoan vis ℓ α v' ∧ Value.EndLifetimes D Ξ v v' := by
  cases h with
  | shrLoan hs ho h =>
    cases hs
    exact ⟨_, ho, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_ghost_inv {Ξ : LftCtx} {ηs : List Lifetime} {v out : Value}
    (h : (Value.ghost v ηs).EndLifetimes D Ξ out) :
    ∃ v', out = .ghost v' ηs ∧ Value.EndLifetimes D Ξ v v' := by
  cases h with
  | ghost hs ho h =>
    cases hs
    exact ⟨_, ho, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_box_inv {Ξ : LftCtx} {v out : Value}
    (h : (Value.box v).EndLifetimes D Ξ out) :
    ∃ v', out = .box v' ∧ Value.EndLifetimes D Ξ v v' := by
  cases h with
  | box hs ho h =>
    cases hs
    exact ⟨_, ho, h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem llEnd_ifThenElse_inv {Ξ : LftCtx} {s : SymbolId} {b : Bool} {v out : Value}
    {τ_i_0 τ : BC.Value} (h : (Value.ifThenElse s b v τ_i_0 τ).EndLifetimes D Ξ out) :
    ∃ v' τ'_i_0 τ', out = .ifThenElse s b v' τ'_i_0 τ' ∧ Value.EndLifetimes D Ξ v v' ∧
      τ_i_0.EndLifetimes D Ξ τ'_i_0 ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | ifThenElse hs ho h h₀ h₁ =>
    cases hs
    exact ⟨_, _, _, ho, h, h₀, h₁⟩
  | _ => simp only [reduceCtorEq] at *

/-- Ending lifetimes keeps the list held by a dead mutable borrow or an activated reserved
    loan. -/
private theorem Value.Bindable.endLifetimes {Ξ : LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') {ηs : List Lifetime} (hb : v.Bindable ηs) :
    v'.Bindable ηs := by
  cases hb with
  | deadMutBorrow hv =>
    subst hv
    cases hend with
    | deadMutBorrow hs ho _ _ _ _ =>
      cases hs
      exact .deadMutBorrow ho
    | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv =>
    subst hv
    cases hend with
    | activatedResLoan hs ho _ _ _ _ =>
      cases hs
      exact .activatedResLoan ho
    | _ => simp only [reduceCtorEq] at *

/-- **Positional typing across a lifetime-ending step, in the context of the ending.**
    Induction on the typing, in contexts `⟨Ξ, ∅, C⟩` (the components of HasType-Tuple and
    HasType-Cons consume their siblings' binding budgets); `Α` and the budgets are kept (an
    ending keeps `hidden(v)` and `own(v)`). The BC types are padded by steps relating an ending
    of a type to the type itself; a rule whose target is not built from the endings of its
    parts (HasType-Exact, -Cons, -IfThenElse: their target shares a layout annotation or a type
    with the value) is retyped at the given ending by `HasTypeY.reEnd`. -/
private theorem HasTypeY.endK {Δ : TyVarCtx} (hD : D.WellFormed) {Ξ : LftCtx} :
    ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value}
      {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U v τ →
      Γ.exists = ∅ → (∀ x, BC.LftDead Ξ x → BC.LftDead Γ.ctx x) → U ≤ Y → v.WeakWellFormed D Δ → v.noLifetimeFor Ξ →
      ∀ {v' : Value} {τ' : BC.Value}, v.EndLifetimes D Ξ v' → τ.EndLifetimes D Ξ τ' →
        HasTypeY D Δ Γ Α Y U v' τ' := by
  intro Γ Α Y U v τ h
  induction h with
  | exact ht hY hnf =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have hbc := hendv.toBC hnone
    refine HasTypeY.reEnd hD (.exact rfl ?_ ?_) hΞ hUY hwbc hnf hbc hend
    · rw [hendv.own_eq, hendv.hiddenOf_eq]
      exact hY
    · exact hnf.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hbc hwbc hx
  | tail hsub hch hY hU hU₁ hbind hcons hnf ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have hwτ := (hsub.toChain hX).wf_fwd hD hwbc
    have hwτ' := hch.wf_fwd hD hwτ
    obtain ⟨τe, hτe⟩ := BC.Value.exists_endLifetimes hD Ξ _ hwτ
    exact .tail (ih hX hΞ hU₁ hww hnone hendv hτe)
      (Chain.cons (EndPad.extSubtype_endLifetimes_selfC hD hΞ _ .regular hwτ
          hsub.noForbidden_target hτe).1
        (hch.snoc (EndPad.extSubtype_endLifetimes_selfC hD hΞ _ .regular hwτ' hnf
          hend).2))
      hY hU hU₁ (fun hne => by
        obtain ⟨ηs, hb, hle⟩ := hbind hne
        exact ⟨ηs, hb.endLifetimes hendv, hle⟩) hcons
      (hnf.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hend hwτ' hx)
  | tuple hs ht hlen hlenY hsum hfund hlenU hsumU hUs hall ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    obtain ⟨vs', rfl, hlenv, hallv⟩ := llEnd_tuple_inv hendv
    obtain ⟨τs', rfl, hlenτ, hallτ⟩ := EndPad.bcEnd_tuple_inv hend
    refine .tuple rfl rfl (by omega) (by omega) hsum (fun i hi hi' => ?_) (by omega) hsumU hUs
      (fun i hi hi' hi'' hi''' => ?_)
    · rw [(hallv i (by omega)).hiddenOf_eq]
      exact hfund i (by omega) hi'
    · exact ih i (by omega) (by omega) hi'' hi''' hX hΞ (hUs i hi''' hi'')
        (Values.WeakWellFormed.get hww (List.getElem?_eq_getElem (by omega)))
        (hnone _ (List.getElem_mem (by omega))) (hallv i (by omega)) (hallτ i (by omega))
  | @cons Γ Α Y U _ _ T n αs? τs υs ηs τs' Ys Us hs ht hlen hlenY hsum hfund hlenU hsumU
      hUs hall ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.adt T n true αs? τs υs ηs) (.cons T n τs τs') :=
      .cons rfl rfl hlen hlenY hsum hfund hlenU hsumU hUs hall
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    obtain ⟨rfl, ρs, υs', rfl, ⟨hlenρ, hcompρ⟩, hlenυ, hallυ⟩ := llEnd_cons_inv hendv
    obtain ⟨τs₂, τs'', rfl, ⟨hlenτ₂, hcompτ₂⟩, hlenf, hallf⟩ := EndPad.bcEnd_cons_inv hend
    have hnew : HasTypeY D Δ Γ Α Y U (.adt T n true none ρs υs' ηs) (.cons T n ρs τs'') :=
      .cons rfl rfl (by omega) (by omega) hsum (fun k hk hk' => ?_) (by omega) hsumU hUs
        (fun k hk hk' hk'' hk''' => ?_)
    · exact HasTypeY.reEnd hD hnew hΞ hUY hwT horig.noForbidden_target
        (.cons rfl rfl hlenρ hcompρ hlenf hallf) (.cons rfl rfl hlenτ₂ hcompτ₂ hlenf hallf)
    · rw [(hallυ k (by omega)).hiddenOf_eq]
      exact hfund k (by omega) hk'
    · exact ih k (by omega) (by omega) hk'' hk''' hX hΞ (hUs k hk''' hk'')
        (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem (by omega)))
        (hnone _ (List.getElem_mem (by omega))) (hallυ k (by omega)) (hallf k (by omega))
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hs ht hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum hfund hlenU hsumU hUs hdisjU hall ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht hσ
    simp only [Value.noLifetimeFor] at hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.adt T n true αs? τs υs ηs)
        (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
      .fold rfl rfl hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd rfl hlenυ hlenY hsum
        hfund hlenU hsumU hUs hdisjU hall
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwτ' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ.toBC :=
      fun j hj => (BC.Value.WellFormed.adt_iff.mp hwT).2.1 _ (List.getElem_mem hj)
    obtain ⟨rfl, ρs, υs', rfl, ⟨hlenρ, hcompρ⟩, hlenυ', hallυ⟩ := llEnd_cons_inv hendv
    obtain ⟨τs'_e, rfl, hlenτe, hends⟩ := hend.adt_inv
    refine .fold rfl rfl hd hn (by simpa [BC.endLftArgs_eq_map] using hlenα)
      (hlenρ.symm.trans (hlenτ.trans hlenτe))
      (fun j hj => BC.Compat.trans (BC.Compat.symm (hcompρ j (by omega)))
        (BC.Compat.trans (hcompat j (by omega))
          (((hends j (by omega)).wellFormedL_compat hD (hwτ' j (by omega)).closed).2
            (hwτ' j (by omega)).toL)))
      hlenη hnodup hcs
      (fun i hi => by
        simp only [BC.endLftArgs_eq_map, List.getElem_map]
        exact EndPad.notForbidden_endLft (hnfα i (by simpa [BC.endLftArgs_eq_map] using hi)))
      (fun j hj => (hnfτ j (by omega)).of_subset fun _ hx =>
        EndPad.bcEnd_lifetimes_subset hD (hends j (by omega)) (hwτ' j (by omega)) hx)
      (EndPad.inter_eq_empty_of_subset hηd (Finset.union_subset_union
        (EndPad.optLftSet_subset fun a ha => by
          simp only [BC.endLftArgs_eq_map, List.mem_map] at ha
          obtain ⟨x, hx, hxa⟩ := ha
          rw [EndPad.endLft_eq_some hxa] at hx
          exact hx)
        (fun γ hγ => by
          obtain ⟨τ, hτ, hγτ⟩ := mem_tyLftsUnion.mp hγ
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
          exact mem_tyLftsUnion.mpr ⟨_, List.getElem_mem (by omega),
            EndPad.bcEnd_lifetimes_subset hD (hends j (by omega)) (hwτ' j (by omega)) hγτ⟩)))
      rfl (by omega) (by omega) hsum (fun k hk hk' => ?_) (by omega) hsumU hUs hdisjU
      (fun k hk hk' hk'' hk''' => ?_)
    · rw [(hallυ k (by omega)).hiddenOf_eq]
      exact hfund k (by omega) hk'
    have hkf : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by
      simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk' ⊢
      exact hk'
    have hchild := hall k (by omega) hkf hk'' hk'''
    have hwf : (T_d.fieldTypes n αs' τs' (ηs.map some))[k].WellFormed D Δ.toBC :=
      BC.TypeDecl.fieldTypes_wellFormed hD hd hwT k hkf
    obtain ⟨_, τe, hτe, hstep, -, hnfρ⟩ := EndPad.fold_field_step hD
      (Γ := Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us k).toFinset)) hΞ Α hd hwT
      hlenτe hends k hkf hchild.noForbidden_target
    exact .tail (Y₂ := 0)
      (ih k (by omega) hkf hk'' hk''' hX hΞ (hUs k hk''' hk'')
        (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem (by omega)))
        (hnone _ (List.getElem_mem (by omega))) (hallυ k (by omega)) hτe)
      (Chain.of_ext hstep) (by simp) (by simp) (hUs k hk''' hk'') (by simp) (by simp) hnfρ
  | @cyclicMutBorrow Γ Α Y U Y₂ _ _ ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hs ht hge hnfαβ
      hsub hnfp hnfp' hY₂ hY₂U hcs hdisj hch hnfc_c hnfc hchild ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
        (.mutBorrow β τ'_p τ'_c) :=
      .cyclicMutBorrow rfl rfl hge hnfαβ hsub hnfp hnfp' hY₂ hY₂U hcs hdisj hch hnfc_c hnfc hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwp : BC.Value.WellFormed D Δ.toBC τ_p := hww.2.2.2.1
    have hwc : BC.Value.WellFormed D Δ.toBC τ_c := hww.2.2.2.2.1
    have hwp' := (BC.Value.WellFormed.mutBorrow_iff.mp hwT).2.1
    have hwc' := hch.wf_fwd hD hwc
    obtain ⟨_, τ_pe, _, τ_ce, v_c', rfl, hpe, hce, hve⟩ := llEnd_cyclicMutBorrow_inv hendv
    obtain ⟨τ'_pe, τ'_ce, rfl, hpe', hce'⟩ := EndPad.bcEnd_mutBorrow_inv hend
    have hα := BC.LftCtx.endLft_eq_self hnone.1
    have hge' := EndPad.lftLe_endLft hΞ hge
    rw [hα] at hge'
    refine .cyclicMutBorrow rfl rfl hge' ⟨hnfαβ.1, EndPad.notForbidden_endLft hnfαβ.2⟩
      (BC.ExtSubtype.trans_seal
        (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ ∅ .regular hwp'
          (EndPad.noForbidden_seal hnfp') hpe').1
        (BC.ExtSubtype.trans_seal hsub
          (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ ∅ .regular hwp
            (EndPad.noForbidden_seal hnfp) hpe).2))
      (hnfp.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe hwp hx)
      (hnfp'.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe' hwp' hx)
      (by rw [hve.hiddenOf_eq]; exact hY₂) hY₂U hcs (EndPad.inter_eq_empty_of_subset hdisj ?_)
      (Chain.cons (EndPad.extSubtype_endLifetimes_selfC hD hΞ _ .regular hwc hnfc_c hce).1
        (hch.snoc (EndPad.extSubtype_endLifetimes_selfC hD hΞ _ .regular hwc' hnfc hce').2))
      (hnfc_c.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hce hwc hx)
      (hnfc.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hce' hwc' hx) ?_
    · refine Finset.union_subset_union (Finset.union_subset_union ?_
        (EndPad.bcEnd_lifetimes_subset hD hpe hwp)) (EndPad.bcEnd_lifetimes_subset hD hpe' hwp')
      refine EndPad.optLftSet_subset fun a ha => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (EndPad.endLft_eq_some ha.symm).symm
    · rw [hve.hiddenOf_eq]
      exact ih rfl hΞ le_rfl hww.2.2.1 hnone.2 hve hce'
  | @mutBorrow Γ Α Y U Y_c U_c _ _ ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c hs ht hge hnfαβ hsub hnfp
      hnfp' hYc hUc hUcY hdisj hchild ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) (.mutBorrow β τ'_p τ'_c) :=
      .mutBorrow rfl rfl hge hnfαβ hsub hnfp hnfp' hYc hUc hUcY hdisj hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwp : BC.Value.WellFormed D Δ.toBC _ := hww.2.2.1
    have hwp' := (BC.Value.WellFormed.mutBorrow_iff.mp hwT).2.1
    obtain ⟨_, τ_pe, v_c', rfl, _, hpe, hce⟩ := llEnd_mutBorrow_inv hendv
    obtain ⟨τ'_pe, τ'_ce, rfl, hpe', hce'⟩ := EndPad.bcEnd_mutBorrow_inv hend
    have hα := BC.LftCtx.endLft_eq_self hnone.2.1
    have hge' := EndPad.lftLe_endLft hΞ hge
    rw [hα] at hge'
    refine .mutBorrow rfl rfl hge' ⟨hnfαβ.1, EndPad.notForbidden_endLft hnfαβ.2⟩
      (BC.ExtSubtype.trans_seal
        (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ ∅ .regular hwp'
          (EndPad.noForbidden_seal hnfp') hpe').1
        (BC.ExtSubtype.trans_seal hsub
          (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ ∅ .regular hwp
            (EndPad.noForbidden_seal hnfp) hpe).2))
      (hnfp.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe hwp hx)
      (hnfp'.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe' hwp' hx)
      hYc hUc hUcY (EndPad.inter_eq_empty_of_subset hdisj ?_)
      (ih hX hΞ hUcY hww.2.1 hnone.2.2 hce hce')
    refine Finset.union_subset_union (Finset.union_subset_union ?_
      (EndPad.bcEnd_lifetimes_subset hD hpe hwp)) (EndPad.bcEnd_lifetimes_subset hD hpe' hwp')
    refine EndPad.optLftSet_subset fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (EndPad.endLft_eq_some ha.symm).symm
  | @resLoan Γ Α Y U Y_c U_c _ _ ℓ α₀ β₀ α α' β β' vis τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c hs ht hge
      hle hnf4 hsubp hsubf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hchild ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s)
        (.resLoan α' τ'_p τ'_c β' τ'_f) :=
      .resLoan rfl rfl hge hle hnf4 hsubp hsubf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwT' := BC.Value.WellFormed.resLoan_iff.mp hwT
    have hwp : BC.Value.WellFormed D Δ.toBC _ := hww.2.2.2.1
    have hwlf := latestFuture_wellFormed hww.2.2.2.2.1 (fun t ht => (hww.2.2.2.2.2 t ht).1)
    obtain ⟨τ_pe, v_c', τ_fe, τs', rfl, hpe, hce, hfe, hlens, hτs⟩ := llEnd_resLoan_inv hendv
    obtain ⟨τ'_pe, τ'_ce, τ'_fe, rfl, hpe', hce', hfe'⟩ := EndPad.bcEnd_resLoan_inv hend
    have hlfe := latestFuture_endLifetimes hfe hlens hτs
    have hα := BC.LftCtx.endLft_eq_self hnone.2.1
    have hβ := BC.LftCtx.endLft_eq_self hnone.2.2.2.1
    have hge' := EndPad.lftLe_endLft hΞ hge
    have hle' := EndPad.lftLe_endLft hΞ hle
    rw [hα] at hge'
    rw [hβ] at hle'
    refine .resLoan rfl rfl hge' hle'
      ⟨hnf4.1, EndPad.notForbidden_endLft hnf4.2.1, hnf4.2.2.1, EndPad.notForbidden_endLft hnf4.2.2.2⟩
      (BC.ExtSubtype.trans_seal
        (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ ∅ .regular hwT'.2.2.1
          (EndPad.noForbidden_seal hnfp') hpe').1
        (BC.ExtSubtype.trans_seal hsubp
          (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ ∅ .regular hwp
            (EndPad.noForbidden_seal hnfp) hpe).2))
      (BC.ExtSubtype.trans_seal
        (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ _ .regular hwlf
          (EndPad.noForbidden_seal hnff) hlfe).1
        (BC.ExtSubtype.trans_seal hsubf
          (EndPad.extSubtype_endLifetimes_selfC hD (Γ := Γ.seal) hΞ _ .regular hwT'.2.2.2.2.1
            (EndPad.noForbidden_seal hnff') hfe').2))
      (hnfp.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe hwp hx)
      (hnfp'.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hpe' hwT'.2.2.1 hx)
      (hnff.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hlfe hwlf hx)
      (hnff'.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hfe' hwT'.2.2.2.2.1 hx)
      hYc hUc hUcY (EndPad.inter_eq_empty_of_subset hdisj ?_)
      (ih hX hΞ hUcY hww.1 hnone.2.2.2.2 hce hce')
    refine Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union ?_ (EndPad.bcEnd_lifetimes_subset hD hpe hwp))
      (EndPad.bcEnd_lifetimes_subset hD hpe' hwT'.2.2.1)) (EndPad.bcEnd_lifetimes_subset hD hlfe hwlf))
      (EndPad.bcEnd_lifetimes_subset hD hfe' hwT'.2.2.2.2.1)
    refine EndPad.optLftSet_subset fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl (EndPad.endLft_eq_some ha.symm).symm)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr (EndPad.endLft_eq_some ha.symm).symm))
  | shrLoanHidden hs hchild ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs
    simp only [Value.noLifetimeFor] at hnone
    obtain ⟨v'', rfl, hend'⟩ := llEnd_shrLoan_inv hendv
    exact .shrLoanHidden rfl (ih hX hΞ hUY hww hnone.2 hend' hend)
  | ghost hs hchild ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs
    simp only [Value.noLifetimeFor] at hnone
    obtain ⟨v'', rfl, hend'⟩ := llEnd_ghost_inv hendv
    exact .ghost rfl (ih hX hΞ hUY hww hnone hend' hend)
  | box hs ht hchild ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    obtain ⟨v'', rfl, hend'⟩ := llEnd_box_inv hendv
    obtain ⟨τ'', rfl, hendτ⟩ := EndPad.bcEnd_box_inv hend
    exact .box rfl rfl (ih hX hΞ hUY hww hnone hend' hendτ)
  | bot ht hYX hYh hcons hch hforg hcompat hforgU hct hnf =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst ht
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have hbc := hendv.toBC hnone
    obtain ⟨τ_b', rfl, hbb'⟩ := EndPad.bcEnd_bot_inv hend
    have hvv' : BC.Compat D _ _ := (hbc.wellFormedL_compat hD hwbc.closed).2 hwbc.toL
    have hf' := ForgettableU.endK hD hendv hΞ hforgU hnone hww
    rw [← hendv.hiddenOf_eq] at hf'
    exact .bot rfl hYX (by rw [hendv.hiddenOf_eq]; exact hYh) hcons
      (Chain.cons (EndPad.extSubtype_endLifetimes_selfC hD hΞ _ .regular hwbc hnf
        hbc).1 hch)
      hforg (hcompat.trans hbb') hf'
      (hvv'.symm.trans (hct.trans hbb'))
      (hnf.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hbc hwbc hx)
  | @ifThenElseTrue Γ Α Y U Y_v U_v _ v _ τ_i_0 τ τ'' s hs ht hYv hUv hUvY hdisj hnfτ hchild
      ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.ifThenElse s true v τ_i_0 τ) (.ifThenElse s τ'' τ) :=
      .ifThenElseTrue rfl rfl hYv hUv hUvY hdisj hnfτ hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwτ : BC.Value.WellFormed D Δ.toBC _ := hww.2.1
    obtain ⟨v'', τ'_i_0, τe, rfl, hend', _, hτe⟩ := llEnd_ifThenElse_inv hendv
    obtain ⟨τ''e, τe₂, rfl, hend'', hτe₂⟩ := EndPad.bcEnd_ifThenElse_inv hend
    exact HasTypeY.reEnd hD
      (.ifThenElseTrue rfl rfl hYv hUv hUvY
        (EndPad.inter_eq_empty_of_subset hdisj (EndPad.bcEnd_lifetimes_subset hD hτe hwτ))
        (hnfτ.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hτe hwτ hx)
        (ih hX hΞ hUvY hww.1 hnone hend' hend''))
      hΞ hUY hwT horig.noForbidden_target (.ifThenElse rfl rfl hend'' hτe)
      (.ifThenElse rfl rfl hend'' hτe₂)
  | @ifThenElseFalse Γ Α Y U Y_v U_v _ v _ τ_i_0 τ τ'' s hs ht hYv hUv hUvY hdisj hnfτ hchild
      ih =>
    intro hX hΞ hUY hww hnone v' τ' hendv hend
    subst hs ht
    simp only [Value.noLifetimeFor] at hnone
    have hwbc := Value.WeakWellFormed.toBCWF hww hD
    have horig : HasTypeY D Δ Γ Α Y U (.ifThenElse s false v τ_i_0 τ) (.ifThenElse s τ τ'') :=
      .ifThenElseFalse rfl rfl hYv hUv hUvY hdisj hnfτ hchild
    have hwT := (horig.toChain hX).wf_fwd hD hwbc
    have hwτ : BC.Value.WellFormed D Δ.toBC _ := hww.2.1
    obtain ⟨v'', τ'_i_0, τe, rfl, hend', _, hτe⟩ := llEnd_ifThenElse_inv hendv
    obtain ⟨τe₂, τ''e, rfl, hτe₂, hend''⟩ := EndPad.bcEnd_ifThenElse_inv hend
    exact HasTypeY.reEnd hD
      (.ifThenElseFalse rfl rfl hYv hUv hUvY
        (EndPad.inter_eq_empty_of_subset hdisj (EndPad.bcEnd_lifetimes_subset hD hτe hwτ))
        (hnfτ.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD hτe hwτ hx)
        (ih hX hΞ hUvY hww.1 hnone hend' hend''))
      hΞ hUY hwT horig.noForbidden_target (.ifThenElse rfl rfl hτe hend'')
      (.ifThenElse rfl rfl hτe₂ hend'')

/-- **Typing across a lifetime-ending step, in a context where the ended lifetimes are dead**
    (the contexts `kill(Γ, Α)` and `kill(kill(Γ, Α), α₀)` of Reorg-EndLifetimes):
    `HasTypeY.endK` in `ext(Γ)`, the ending keeping `hidden(v)`. -/
private theorem HasType.endLifetimesCtx {Δ : TyVarCtx} (hD : D.WellFormed) {Ξ : LftCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v v' : Value} {τ τ' : BC.Value}
    (hty : HasType D Δ Γ Α v τ) (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ x)
    (hww : v.WeakWellFormed D Δ) (hnone : v.noLifetimeFor Ξ)
    (hendv : v.EndLifetimes D Ξ v') (hend : τ.EndLifetimes D Ξ τ') :
    HasType D Δ Γ Α v' τ' := by
  have h := HasTypeY.endK hD hty rfl hΞ le_rfl hww hnone hendv hend
  unfold HasType
  rw [hendv.hiddenOf_eq]
  exact h

private theorem Forgettable.endLifetimesTerminal {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    {inside : Bool}
    {v v' : Value}
    {Α : BC.LftSet}
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft (Γ.killSet Alpha) β = β)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hnone : v.noLifetimeFor (Γ.killSet Alpha))
    (hforget : Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) Α
      inside v)
    (hend : v.EndLifetimes D (Γ.killSet Alpha) v') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) Α
      inside v' := by
  exact Forgettable.endLifetimesStructural₀ (Ξ := Γ.killSet Alpha) hD
    (LftCtxWellFormed.endLifetimesCtx (Γ := Γ.toLftCtx) (Alpha := Alpha))
    hend hforget hnone hwfv hwwv hvv hΑ

/-- Final metadata normalization keeps the already killed context exactly. -/
private theorem BC.Ctx.Le.endLifetimes_killSet {Γ : LftCtx}
    {Alpha : Finset Lifetime} :
    BC.Ctx.Le (Γ.killSet Alpha) (Γ.killSet Alpha) :=
  BC.Ctx.Le.refl (Γ.killSet Alpha)

/-- Ending lifetimes preserves the well-formedness of a function pointer: the
    context is unchanged (`Γ.killSet Alpha` is `Γ.killSet Alpha`), and the
    clause is transported by `Value.WellFormed.fnPtr_endDead` (`FnPtrEnd.lean`). -/
private theorem Value.WellFormed.fnPtr_endLifetimes {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 τ'_fn_0 : BC.Value}
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hτ : BC.Value.EndLifetimes D (Γ.killSet Alpha) τ_fn τ'_fn)
    (hτ₀ : BC.Value.EndLifetimes D (Γ.killSet Alpha) τ_fn_0 τ'_fn_0) :
    (Value.fnPtr f (τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha))) τ'_fn
      τ'_fn_0).WellFormed D Δ (Γ.killSet Alpha) Α allowDead :=
  Value.WellFormed.fnPtr_endDead hD hwf hτ hτ₀

/-- The lifetimes (outside the layout annotations) of an all-frozen type are frozen. -/
private theorem BC.endLifetime_free_eq_self
    {Ξ : BC.LftCtx} {a : Lifetime} (h : BC.LftLive Ξ a) :
    BC.LftCtx.endLft Ξ (some a) = some a :=
  BorrowCheck.BC.LftCtx.endLft_eq_self h

private theorem BC.endLifetime_ofOpt_eq_self
    {Ξ : BC.LftCtx} {α : Option Lifetime} (h : BC.LftLiveOpt Ξ α) :
    BC.LftCtx.endLft Ξ α = α :=
  BorrowCheck.BC.LftCtx.endLft_eq_self h

/-- `BC.TypeDecl.fieldTypes_endLifetimes` with the ended existential
    instantiation given by an equation. -/
private theorem fieldTypes_endLifetimes_eq {Δ : BC.TyVarCtx} {T_d : BC.TypeDecl}
    {Γ : BC.LftCtx} {n : Nat}
    {αs γs γs' : List (Option Lifetime)} {τs τs' τf : List BC.Value}
    (hctors : T_d.WellFormedCtors D) (hok : BC.SubstWfOk D T_d Δ τs τs')
    (hann : BC.AnnOk D T_d T_d.tyVarCtx Δ τs')
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      BC.Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega)))
    (h : T_d.fieldTypes n αs τs γs = τf)
    (hγ : BC.endLftArgs Γ γs = γs') :
    ∃ _hlenf : τf.length =
        (T_d.fieldTypes n (BC.endLftArgs Γ αs) τs' γs').length,
      ∀ k (hk : k < τf.length),
        BC.Value.EndLifetimes D Γ τf[k]
          ((T_d.fieldTypes n (BC.endLftArgs Γ αs) τs' γs')[k]'(by omega)) := by
  subst hγ
  exact BC.TypeDecl.fieldTypes_endLifetimes hctors hok hann hlen hends h

private theorem Value.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ : LftCtx} {Γ₀ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    (htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ →
      τ.AllFrozen (Γ.killSet Alpha))
    /- The hidden lists `η⃗` of the ADT values are never ended (`Reorg-EndLifetimes` requires
       `Α ∩ hidden(Ω) = ∅`): they are live in the killed context. -/
    {H : Finset Lifetime} (hHlive : ∀ η ∈ H, BC.LftLive (Γ.killSet Alpha) η) :
    ∀ {v v' : Value} {Α : BC.LftSet} {allowDead : Bool},
      (∀ β ∈ Α, BC.LftCtx.endLft (Γ.killSet Alpha) β = β) →
      v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead →
      v.noLifetimeFor (Γ.killSet Alpha) →
      v.AllValidLifetimes Γ₀ →
      v.hiddenAdt ⊆ H →
      v.EndLifetimes D (Γ.killSet Alpha) v' →
      v'.WellFormed D Δ (Γ.killSet Alpha) Α allowDead := by
  intro v v' Α allowDead hΑ hwf hnone hvalid hH hend
  have hctx : BC.EndCtx (Γ.killSet Alpha) (Γ.killSet Alpha) (Γ.killSet Alpha) :=
    LftCtxWellFormed.endLifetimesCtx (Γ := Γ.toLftCtx) (Alpha := Alpha)
  have hΑempty :
      ∀ β ∈ (∅ : BC.LftSet), BC.LftCtx.endLft (Γ.killSet Alpha) β = β :=
    fun _ hβ => absurd hβ (by simp)
  have hΑfilter : ∀ (μ : Option Lifetime) (Α' : BC.LftSet),
      ∀ β ∈ BC.LftSet.filterLe (Γ.killSet Alpha) μ Α', BC.LftCtx.endLft (Γ.killSet Alpha) β = β :=
    fun _ _ _ hβ => BorrowCheck.BC.LftCtx.endLft_eq_self (BC.LftSet.mem_filterLe.mp hβ).1.valid
  have hΑvalid : ∀ (Α' : BC.LftSet),
      ∀ β ∈ BC.LftSet.validIn (Γ.killSet Alpha) Α', BC.LftCtx.endLft (Γ.killSet Alpha) β = β :=
    fun _ _ hβ => BorrowCheck.BC.LftCtx.endLft_eq_self (BC.LftSet.liveOpt_of_mem_validIn hβ)
  have htoValid : ∀ {w : Value} {Α' : BC.LftSet} {ad : Bool},
      (∀ γ ∈ Α', BC.LftLiveOpt Γ₀ γ) →
      w.WellFormed D Δ (Γ.killSet Alpha) Α' ad →
      w.WellFormed D Δ (Γ.killSet Alpha) (BC.LftSet.validIn (Γ.killSet Alpha) Α') ad :=
    fun hl h => h.change_alpha_core (.of_kept fun β hβ => by
      by_cases hlβ : BC.LftLiveOpt (Γ.killSet Alpha) β
      case pos => exact .inr (BC.LftSet.mem_validIn.mpr ⟨hβ, hlβ⟩)
      case neg =>
        rcases β with _ | b
        · exact absurd trivial hlβ
        · exact .inl (.mem hlβ))
  have fgToValid : ∀ {w : Value} {Α' : BC.LftSet} {ins : Bool},
      Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) Α' ins w →
      Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) (BC.LftSet.validIn (Γ.killSet Alpha) Α') ins w :=
    fun h => h.change_alpha_core (.of_kept fun β hβ => by
        by_cases hlβ : BC.LftLiveOpt (Γ.killSet Alpha) β
        case pos => exact .inr (BC.LftSet.mem_validIn.mpr ⟨hβ, hlβ⟩)
        case neg =>
          rcases β with _ | b
          · exact absurd trivial hlβ
          · exact .inl (.mem hlβ))
      (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
      (fun _ ha => Multiset.mem_toFinset.mpr ha) (fun _ ha => Multiset.mem_toFinset.mpr ha)
  induction hend generalizing Α allowDead with
    | ifThenElse hs ht hi hi₀ ho ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ⟨ih hΑ hwf.1 hnone hvalid.1 (by simpa only [Value.hiddenAdt] using hH), ho.wf_fwd hD hwf.2.1,
          hwf.2.2.1.endLifetimes hD (hwf.1.weak hD).toBCWF hi ho,
          extSubtypePinnedEnd hD hwf.2.2.2.1 hwf.2.2.2.2 hi₀ ho,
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
        refine ⟨ha', hb', hab', ih (hΑfilter _ _) hcWf hnone.2.2.2.2 hvalid.2.2.2.2.1 (by simpa only [Value.hiddenAdt] using hH),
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
            HasType.endLifetimesCtx hD htype (fun _ hx => hx) (hcWf.weak hD) hnone.2.2.2.2 hc hp,
            Forgettable.endLifetimesStructural₀ hD hctx hc hforget hnone.2.2.2.2 hcWf.bcWellFormed ((hcWf).weak hD)
              hvalid.2.2.2.2.1 (hΑfilter _ _)⟩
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
        have hlw := BC.Value.WellFormedL.latestFuture hpWf.toL (fun t h => (hseqWf t h).toL)
        refine ⟨ha', hb', hab', ?_,
          subtypeSequence.endLifetimesCtx hD hctx (hΑfilter _ _) hpromise hpWf hp (List.Forall₂.of_get hn hseq),
          hcomp.endLifetimesRec hD hlw (latestFuture.endLifetimes hp hn hseq) hf,
          extSubtypeEndWF hD hctx hpin hfWf hf hf₀,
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
          ih (hΑvalid _) (htoValid hvalid.2.2.1 hcWf) hnone.2.2 hvalid.2.2.2.1 (by simpa only [Value.hiddenAdt] using hH),
          Forgettable.endLifetimesTerminal hD (hΑvalid _) hcWf.bcWellFormed ((hcWf).weak hD) hnone.2.2
            (fgToValid hforget) hc
            hvalid.2.2.2.1,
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
        have hAimg : Α.image (BC.LftCtx.endLft (Γ.killSet Alpha)) = Α := by
          rw [Finset.image_congr (g := id) (fun b hb => hΑ b hb), Finset.image_id]
        have hidx : ∀ x ∈ BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) Α,
            ¬ BC.LftDead (Γ.killSet Alpha) x →
            x ∈ BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) Α := by
          intro x hx hnd
          have himg : x ∈ (BC.LftSet.filterLe (Γ.killSet Alpha) (some β₀) Α).image
              (BC.LftCtx.endLft (Γ.killSet Alpha)) :=
            Finset.mem_image.mpr ⟨x, hx, hΑfilter _ _ x hx⟩
          rcases hctx.filterLe x himg with hmem | hdead
          · rwa [BC.endLifetime_free_eq_self hnone.1, hAimg] at hmem
          · exact absurd (BC.Ctx.Le.lftDead BC.Ctx.Le.endLifetimes_killSet hdead) hnd
        exact ⟨hb', CyclicCover.endLifetimes hctx
            (fun _ hd => BC.Ctx.Le.lftDead BC.Ctx.Le.endLifetimes_killSet hd)
            (hΑfilter _ _) hidx hcov,
          hcomp.endLifetimesRec hD hfWf.toL hf (latestFuture.endLifetimes hp hn hseq),
          extSubtypeEndWF hD hctx hpin hfWf hf hf₀,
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
        have hmend := BC.Value.EndLifetimes.resLoan rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hc hf
        exact ⟨hd', hmend.wf_fwd hD hm, ih hΑ hw hnone.2.2 hvalid.2.2.1 (by simpa only [Value.hiddenAdt] using hH),
          HasType.endLifetimesCtx hD htype (fun _ hx => hx) (hw.weak hD) hnone.2.2 hi
            (.mutLoan_valid hnone.2.1 hf)⟩
    | ghost hs ht hi ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hΑ hwf hnone hvalid (by simpa only [Value.hiddenAdt] using hH)
    | activatedResBorrow hs ht hp hf hi ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hm, hw, htype⟩ := hwf
        have hmend := BC.Value.EndLifetimes.resBorrow rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hf
        exact ⟨hmend.wf_fwd hD hm, ih hΑ hw hnone.2.2 hvalid.2.2.1 (by simpa only [Value.hiddenAdt] using hH),
          HasType.endLifetimesCtx hD htype (fun _ hx => hx) (hw.weak hD) hnone.2.2 hi
            (.mutBorrow_valid hnone.2.1 hf hp)⟩
    | lit hsource htarget =>
        subst_vars
        trivial
    | @fnPtr v₀ v₁ f τs τs' τ_fn τ'_fn τ_fn_0 τ'_fn_0 hsource htarget hlen hτs hτ hτ₀ =>
        subst_vars
        have hτs' : τs' = τs.map (BC.Value.endDeadLifetimes (Γ.killSet Alpha)) := by
          apply List.ext_getElem (by simp [hlen])
          intro j h₁ h₂
          simp only [List.getElem_map]
          exact hτs j (by omega)
        subst hτs'
        exact Value.WellFormed.fnPtr_endLifetimes hD hwf hτ hτ₀
    | var hsource htarget hinner ih =>
        rename_i source target vInner vInner' name
        subst_vars
        obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
        have hfrozen' : vInner'.FrozenValue (Γ.killSet Alpha) :=
          Value.Frozen.endLifetimes (Γ := (Γ.killSet Alpha).hiddenAsFrozen)
            (fun _ hmem => (Γ.killSet Alpha).hiddenAsFrozen.frozenLive hmem)
            hinner hfrozen
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hwfInner' :=
          ih hΑ hwfInner hnone hvalid (by simpa only [Value.hiddenAdt] using hH)
        have htype' : HasType D Δ (Γ.killSet Alpha) Α vInner' τ := by
          /- The type of a type variable has frozen, hence live, lifetimes, so it is its
             own ending. -/
          have hnoneτ : τ.noLifetimeFor (Γ.killSet Alpha) :=
            (BC.Value.allLive_of_lifetimes τ hwfτ.closed (fun α hα =>
              (Γ.killSet Alpha).frozenLive
                (BC.Value.AllFrozen.lifetimes_frozen (htyFrozen hlookup) α hα))).noLifetimeFor
          exact HasType.endLifetimesCtx hD htype (fun _ hx => hx) (hwfInner.weak hD) hnone hinner
            (BC.Value.EndLifetimes.refl_of_noLifetime hD hnoneτ hwfτ)
        exact ⟨τ, hlookup, hwfInner', htype', hfrozen', hwfτ,
          /- The clause's forgettability index is the fixed `∅`, while the
             ambient well-formedness index is `Α`; the structural transport is
             what keeps the two apart. -/
          fun hconstraint =>
            Forgettable.endLifetimesStructural₀ hD hctx hinner
              (hforget hconstraint) hnone hwfInner.bcWellFormed ((hwfInner).weak hD) hvalid hΑempty⟩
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
            (Values.AllValidLifetimes.get hvalid i hiSource)
            ((foldl_hiddenAdt_subset (List.getElem_mem hiSource) ∅).trans
              (by simpa only [Value.hiddenAdt] using hH)))
    | mutLoan hsource htarget hf hlen hs =>
        rename_i vis ℓ α₀ α τ_f τ'_f τs τs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hle :=
          hctx.lftLe hwf.1
        have hle' :
            BC.LftLe (Γ.killSet Alpha)
              (some α₀) (some α) := by
          rw [BC.endLifetime_free_eq_self hnone.1,
            BC.endLifetime_free_eq_self hnone.2] at hle
          exact hle
        have hαLive : BC.LftLiveOpt (Γ.killSet Alpha) (some α) := hnone.2
        /- The loan's runtime fields are already target-valid, so a hidden loan's dead
           current lifetime is carried over unchanged by the ending step. -/
        have hhidden : vis = false →
            BC.LftDead (Γ.killSet Alpha) (some α) := by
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
            BC.LftLe (Γ.killSet Alpha)
              α (some α₀) := by
          have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
          rw [BC.endLifetime_eq_self' hnone.2.1,
            BorrowCheck.BC.LftCtx.endLft_eq_self hα₀] at hle
          exact hle
        have hcurrentWf :=
          ih (hΑfilter _ _) hwf.2.2.2.1 hnone.2.2 hvalid.2.2.2.2 (by simpa only [Value.hiddenAdt] using hH)
        exact ⟨hle',
          hwf.2.1.endLifetimes hD (hwf.2.2.2.1.weak hD).toBCWF hcurrent hp,
          extSubtypeEndWF hD hctx hwf.2.2.1 hwf.2.2.2.2 hp hpin,
          hcurrentWf,
          hp.wf_fwd hD hwf.2.2.2.2⟩
    | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
            rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c ηs
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.2.1
            have hdead' :
                BC.LftDead (Γ.killSet Alpha) α := by
              rwa [BC.endLifetime_ofOpt_eq_self hnone] at hdead
            exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.1.toL hp hc, hdead',
              hp.wf_fwd hD hwf.2.2.1,
              hc.wf_fwd hD hwf.2.2.2.1,
              extSubtypeEndWF hD hctx hwf.2.2.2.2.1 hwf.2.2.1 hp hp₀,
              extSubtypePinnedEnd hD hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2 hc₀ hc,
              hc₀.wf_fwd hD hwf.2.2.2.2.2.2⟩
    | cyclicMutLoan hsource htarget hf hlen hs =>
        rename_i vis ℓ Α_c α τ_f τ'_f τs τs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        /- A cyclic loan has no initial lifetime; only the hidden-loan side
           condition on its (optional) current lifetime has to be carried. -/
        have hhidden : vis = false →
            BC.LftDead (Γ.killSet Alpha) α := by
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
            BC.LftDead (Γ.killSet Alpha) β := by
          rwa [BC.endLifetime_ofOpt_eq_self hnone.1] at hdead
        have hcurrentWf :=
          ih (hΑvalid _) (htoValid hvalid.2.1 hwf.2.2.2.1) hnone.2 hvalid.2.2.2.2.2.2 (by simpa only [Value.hiddenAdt] using hH)
        /- A cyclic mutable borrow is a dead borrow whose retained value is
           typed at `τ_c`, so the typing is transported along `hc`. -/
        have htype :=
          HasType.endLifetimesCtx hD hwf.2.2.1 (fun _ hx => hx)
            (hwf.2.2.2.1.weak hD) hnone.2 hcurrent hc
        exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.2.2.1.toL hp hc, hdead',
          htype, hcurrentWf,
          hp.wf_fwd hD hwf.2.2.2.2.1,
          hc.wf_fwd hD hwf.2.2.2.2.2.1,
          extSubtypeEndWF hD hctx hwf.2.2.2.2.2.2.1 hwf.2.2.2.2.1 hp hp₀,
          extSubtypePinnedEnd hD hwf.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2 hc₀ hc,
          hc₀.wf_fwd hD hwf.2.2.2.2.2.2.2.2⟩
    | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
        rename_i current current' α₀ α τ_f τ'_f τs τs'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hcurrentWf :=
          ih hΑ hwf.1 hnone.2.2 hvalid.2.2.1 (by simpa only [Value.hiddenAdt] using hH)
        have hle :=
          hctx.lftLe hwf.2.1
        have hle' :
            BC.LftLe (Γ.killSet Alpha)
              (some α₀) (some α) := by
          rw [BC.endLifetime_free_eq_self hnone.1,
            BC.endLifetime_free_eq_self hnone.2.1] at hle
          exact hle
        have htype' :
            HasType D Δ ((Γ.killSet Alpha).kill (some α₀)) Α
              current' τ'_f :=
          HasType.endLifetimesCtx hD hwf.2.2.1
            (fun _ hx => by rw [LftCtx.kill_toLftCtx]; exact hx.kill_mono _)
            ((hwf.1).weak hD) hnone.2.2 hcurrent hf
        have hforget :=
          Forgettable.endLifetimesTerminal hD hΑ
            hwf.1.bcWellFormed ((hwf.1).weak hD) hnone.2.2
            hwf.2.2.2.2.1 hcurrent hvalid.2.2.1
        exact ⟨hcurrentWf, hle', htype',
          subtypeSequence.endLifetimesCtx hD
            hctx hΑ hwf.2.2.2.1 hwf.2.2.2.2.2.1 hf (List.Forall₂.of_get hlen hs),
          hforget,
          hf.wf_fwd hD hwf.2.2.2.2.2.1,
          BCValues.wellFormed_endLifetimes hD
            (List.Forall₂.of_get hlen hs) hwf.2.2.2.2.2.2⟩
    | fakeMutLoan hsource htarget hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hΑ hwf hnone.2 hvalid.2 (by simpa only [Value.hiddenAdt] using hH)
    | shrLoan hsource htarget hcurrent ih =>
        rename_i v₀ v'₀ vis ℓ α
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        /- The only rule that *moves* the well-formedness index: a visible
           shared loan grows it by the loan's own lifetime, which the ending map
           fixes because the runtime lifetime is already target-valid. -/
        have hαSelf : BC.LftCtx.endLft (Γ.killSet Alpha) α = α :=
          BC.endLifetime_ofOpt_eq_self hnone.1
        have hαSelf' := BC.endLifetime_eq_self' hnone.1
        cases vis with
        | true =>
            refine ⟨fun hvis => absurd hvis (by simp), ?_⟩
            have hΑ' : ∀ β ∈ insert α Α,
                BC.LftCtx.endLft (Γ.killSet Alpha) β = β := by
              intro β hβ
              rcases Finset.mem_insert.mp hβ with rfl | hβ
              · exact hαSelf
              · exact hΑ β hβ
            exact ih hΑ' hwf.2 hnone.2 hvalid.2 (by simpa only [Value.hiddenAdt] using hH)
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
            · exact ih hΑ hwf.2 hnone.2 hvalid.2 (by simpa only [Value.hiddenAdt] using hH)
    | shrBorrow hsource htarget h₀ hτ =>
        rename_i ℓ α₀ α τ₀ τ'₀ τ τ'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hle :=
          hctx.lftLe hwf.2.1
        have hle' :
            BC.LftLe (Γ.killSet Alpha)
              α (some α₀) := by
          have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
          rw [BC.endLifetime_eq_self' hnone.2,
            BorrowCheck.BC.LftCtx.endLft_eq_self hα₀] at hle
          exact hle
        exact ⟨extSubtypeEndWF hD hctx hwf.1 (.shrBorrow (α := some α₀) rfl hwf.2.2.1)
            (endLifetimes_shrBorrow_valid (α := some α₀) hnone.1 h₀)
            (endLifetimes_shrBorrow_valid hnone.2 hτ),
          hle',
          h₀.wf_fwd hD hwf.2.2.1,
          hτ.wf_fwd hD hwf.2.2.2⟩
    | deadShrBorrow hsource htarget hτ₀ hτ =>
            rename_i α τ₀ τ'₀ τ τ'
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.2.1
            refine ⟨extSubtypeEndWF hD hctx hwf.1 (.shrBorrow rfl hwf.2.2.2)
                (endLifetimes_shrBorrow_valid hnone hτ₀) (endLifetimes_shrBorrow_valid hnone hτ),
              ?_, hτ.wf_fwd hD hwf.2.2.1, hτ₀.wf_fwd hD hwf.2.2.2⟩
            rwa [BC.endLifetime_ofOpt_eq_self hnone] at hdead
    | box hsource htarget hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hΑ hwf hnone hvalid (by simpa only [Value.hiddenAdt] using hH)
    | botNone hsource htarget hcompatτ =>
        subst_vars
        exact hcompatτ.wf_fwd hD hwf
    | botSome hsource htarget hcurrent hcompatτ ih =>
        rename_i current current' τ τ'
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hcurrentWf :=
          ih hΑ hwf.2.2.1 hnone hvalid (by simpa only [Value.hiddenAdt] using hH)
        have hforget :=
          Forgettable.endLifetimesTerminal hD
            (v := current) (v' := current')
            hΑ hwf.2.2.1.bcWellFormed ((hwf.2.2.1).weak hD) hnone
            hwf.1 hcurrent hvalid
        have hshape :
            current'.toBC.shape = τ'.shape := by
          have hsourceShape :=
            CompatType.toBC_shape hwf.2.1
          have hendBC := hcurrent.toBC hnone
          exact hendBC.shape.trans
            (hsourceShape.trans hcompatτ.toShape)
        have hwfτ' : BC.Value.WellFormed D Δ.toBC τ' := hcompatτ.wf_fwd hD hwf.2.2.2
        have hcompat : CompatType D current' τ' :=
          BC.Compat.ofShapeRec hcurrentWf.toBC hwfτ'.toL (hcurrentWf.weak hD).toBC_closed
            hwfτ'.closed hshape
        exact ⟨hforget, hcompat, hcurrentWf, hwfτ'⟩

    | @adt v v' T nn αs αs' τs ρs υs υs' ηs
        hsource htarget hlenα hαs hlenτ hends hlenυ hendυ ih =>
        /- `End-Adt` preserves arities and transports declared field types:
           instantiating the declared fields commutes with ending. -/
        subst_vars
        obtain ⟨⟨T_d, hd, hshape, hα, hlenτs, hnnlt, hηs, hmatch⟩,
          hwfυs, hwfArgs⟩ := hwf
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hαs' : αs' = BC.endLftArgs (Γ.killSet Alpha) αs := by
          rw [BC.endLftArgs_eq_map]
          apply List.ext_getElem (by simp [hlenα])
          intro i h₁ h₂
          simp only [List.getElem_map]
          exact hαs i (by simpa using h₂)
        subst hαs'
        have hargsρ : ∀ σ ∈ ρs, BC.Value.WellFormed D Δ.toBC σ :=
          BCValues.wellFormed_endLifetimes hD (List.Forall₂.of_get hlenτ hends) hwfArgs
        have hfieldsWf :
            Values.WellFormed D Δ (Γ.killSet Alpha) Α υs' allowDead :=
          Values.WellFormed.of_get fun k hk => by
            have hk' : k < υs.length := by omega
            exact ih k hk' hΑ (Values.WellFormed.get hwfυs k hk')
              (hnone υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.2.2.1 k hk')
              ((foldl_hiddenAdt_subset (List.getElem_mem hk') ∅).trans
                (Finset.subset_union_left.trans (by simpa only [Value.hiddenAdt] using hH)))
        refine ⟨⟨T_d, hd, by simp, ?_, by omega, hnnlt, hηs, ?_⟩, hfieldsWf, hargsρ⟩
        · intro lfts he
          have he' := Option.some.inj he
          subst lfts
          simpa only [BC.endLftArgs_eq_map, List.length_map] using hα αs rfl
        · dsimp only [Option.getD] at hmatch ⊢
          rintro τf' rfl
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
          have hηlive : BC.endLftArgs (Γ.killSet Alpha) (ηs.map some) = ηs.map some := by
            rw [BC.endLftArgs_eq_map, List.map_map]
            refine List.map_congr_left fun η hη => ?_
            exact BorrowCheck.BC.LftCtx.endLft_eq_self
              (hHlive η (hH (by
                simp only [Value.hiddenAdt]
                exact Finset.mem_union_right _ (List.mem_toFinset.mpr hη))))
          obtain ⟨hlenf, hendf⟩ := fieldTypes_endLifetimes_eq (D := D) (T_d := T_d)
              (n := nn) (αs := αs) (γs := ηs.map some) (Γ := Γ.killSet Alpha)
              (hD.wellFormedCtors hd) hok
              (BC.AnnOk.of_ends hD hlenτs.symm hlenτ
                (fun j hj => hwfArgs _ (List.getElem_mem hj)) hends)
              hlenτ hends rfl hηlive
          obtain ⟨hlenυf, hcompat, hhas⟩ := hmatch _ rfl
          refine ⟨by omega, fun k hk hk' => ?_,
            fun hcons => ⟨⟨_, rfl⟩, (hhas hcons).2.1, fun k hk hk' => ?_⟩⟩
          · exact CompatType.endLifetimes hD
              (hcompat k (by omega) (by omega))
              ((Values.WellFormed.get hwfυs k (by omega)).weak hD).toBCWF
              (hendυ k (by omega)) (hendf k (by omega))
          · exact HasType.endLifetimesCtx hD
              ((hhas hcons).2.2 k (by omega) (by omega)) (fun _ hx => hx)
              ((Values.WellFormed.get hwfυs k (by omega)).weak hD)
              (hnone υs[k] (List.getElem_mem (by omega)))
              (hendυ k (by omega)) (hendf k (by omega))
    | @cons v v' T nn τs ρs υs υs' ηs
        hsource htarget hlenτ hcompatτ hlenυ hendυ ih =>
        subst_vars
        obtain ⟨⟨T_d, hd, hshape, hα, hlenArgs, hnnlt, hηs, hmatch⟩,
          hwfυs, hwfArgs⟩ := hwf
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        have hargsρ : ∀ σ ∈ ρs, BC.Value.WellFormed D Δ.toBC σ := by
          intro σ hσ
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hσ
          have hjSource : j < τs.length := by omega
          exact (hcompatτ j hjSource).wf_fwd hD (hwfArgs _ (List.getElem_mem hjSource))
        have hfieldsWf :
            Values.WellFormed D Δ (Γ.killSet Alpha) Α υs' allowDead :=
          Values.WellFormed.of_get fun k hk => by
            have hk' : k < υs.length := by omega
            exact ih k hk' hΑ (Values.WellFormed.get hwfυs k hk')
              (hnone υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.1 k hk')
              ((foldl_hiddenAdt_subset (List.getElem_mem hk') ∅).trans
                (Finset.subset_union_left.trans (by simpa only [Value.hiddenAdt] using hH)))
        have hargsShape : τs.map BC.Value.shape = ρs.map BC.Value.shape := by
          refine List.ext_getElem (by simpa using hlenτ) ?_
          intro j hj hj'
          simpa only [List.getElem_map] using
            (hcompatτ j (by simpa using hj)).toShape
        have hwfHeader : BC.Value.WellFormedL D Δ.toBC
            (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs) :=
          BC.Value.WellFormedL.adt_iff.mpr
            ⟨⟨T_d, hd, by simp, hlenArgs.symm⟩, (fun _x _h => (hwfArgs _x _h).toL)⟩
        have hwfHeader' : BC.Value.WellFormedL D Δ.toBC
            (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) ρs) :=
          BC.Value.WellFormedL.adt_iff.mpr
            ⟨⟨T_d, hd, by simp, by omega⟩, fun t h => (hargsρ t h).toL⟩
        refine ⟨⟨T_d, hd, by simp, ?_, by omega, hnnlt, hηs, ?_⟩, hfieldsWf, hargsρ⟩
        · intro lfts he
          cases he
        · dsimp only [Option.getD] at hmatch ⊢
          rintro τf' rfl
          obtain ⟨hlenf, hcompat, _⟩ :=
            hmatch (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs (ηs.map some)) rfl
          have hlenFields :
              (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs (ηs.map some)).length =
              (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) ρs (ηs.map some)).length := by
            simp only [BC.TypeDecl.fieldTypes, List.length_map]
          refine ⟨by omega, ?_, ?_⟩
          · intro k hk hk'
            have hkSource : k < υs.length := by omega
            have hkField :
                k < (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs (ηs.map some)).length := by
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
          · intro hfalse
            cases hfalse

private theorem Value.EndLifetimes.mutLoan_right_inv
    {Ξ : LftCtx} {v : Value}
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
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht | ghost hv ht => cases ht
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

private theorem Value.EndLifetimes.resLoan_right_inv {Ξ : LftCtx} {v current : Value}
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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht | ghost hs ht => cases ht

private theorem Value.EndLifetimes.resBorrow_right_inv {Ξ : LftCtx} {v : Value}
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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht | ghost hs ht => cases ht

private theorem Value.EndLifetimes.cyclicResLoan_right_inv {Ξ : LftCtx} {v current : Value}
    {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (h : v.EndLifetimes D Ξ (.cyclicResLoan vis ℓ Α_c b₀ β f ts current)) :
    ∃ A₀ f₀ ts₀ c₀, v = .cyclicResLoan vis ℓ A₀ b₀ β f₀ ts₀ c₀ ∧
      Α_c = BC.LftSet.validIn Ξ A₀ ∧ f₀.EndLifetimes D Ξ f ∧ List.Forall₂ (BC.Value.EndLifetimes D
          Ξ) ts₀ ts ∧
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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht | ghost hs ht => cases ht

private theorem Value.EndLifetimes.cyclicResBorrow_right_inv {Ξ : LftCtx} {v : Value}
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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht | ghost hs ht => cases ht

private theorem Value.EndLifetimes.mutBorrow_right_inv
    {Ξ : LftCtx} {v : Value}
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
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht | ghost hv ht => cases ht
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
    {Ξ : LftCtx} {v : Value} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {current : Value}
    (h : v.EndLifetimes D Ξ (.shrLoan vis ℓ α current)) :
    ∃ source,
      v = .shrLoan vis ℓ α source ∧
      source.EndLifetimes D Ξ current := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht | ghost hv ht => cases ht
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
    {Ξ : LftCtx} {v : Value}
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
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht | ghost hv ht => cases ht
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
    {Ξ : LftCtx} {v : Value}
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
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht | ghost hv ht => cases ht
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
    {Ξ : LftCtx} {v : Value}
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
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht | ghost hv ht => cases ht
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

private theorem Value.EndLifetimes.var_right_inv {Ξ : LftCtx} {v current : Value}
    {a : String} (h : v.EndLifetimes D Ξ (.var a current)) : ∃ source, v = .var a source := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resLoan hv ht | resBorrow hv ht | activatedResLoan hv ht | activatedResBorrow hv ht
  | cyclicResLoan hv ht | cyclicResBorrow hv ht | fnPtr hv ht | ghost hv ht => cases ht
  | var hsource htarget hinner =>
      injection htarget
      subst_vars
      exact ⟨_, rfl⟩
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner => cases htarget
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

/-- Ending lifetimes keeps the values whose children `shared_hidden_constraints` does not
    visit. -/
private theorem Value.EndLifetimes.shcOpaque_left {Ξ : LftCtx} {v x : Value}
    (h : v.EndLifetimes D Ξ x) (hx : x.ShcOpaque) : v.ShcOpaque := by
  rcases hx.cases with ⟨a, w, rfl⟩ | ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
    ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, w, rfl⟩
  · obtain ⟨source, rfl⟩ := h.var_right_inv
    trivial
  · obtain ⟨A₀, σ_p_0, σ_p, σ_c_0, σ_c, source, rfl, -⟩ := h.cyclicMutBorrow_right_inv
    trivial
  · obtain ⟨A₀, f₀, ts₀, c₀, rfl, -⟩ := h.cyclicResLoan_right_inv
    trivial

/-- Ending lifetimes preserves the head constructor of a value, hence its loan
    identifier. -/
private theorem Value.EndLifetimes.loanId_eq
    {Ξ : LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Ξ v') :
    v.loanId = v'.loanId := by
  cases h with
  | ifThenElse hs ht => subst hs; subst ht; rfl
  | resLoan hs ht | resBorrow hs ht | activatedResLoan hs ht | activatedResBorrow hs ht
  | cyclicResLoan hs ht | cyclicResBorrow hs ht | fnPtr hs ht | ghost hs ht =>
      subst hs; subst ht; rfl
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
    {Ξ : LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Ξ v') :
    v.mutBorrowId = v'.mutBorrowId := by
  cases h with
  | ifThenElse hs ht => subst hs; subst ht; rfl
  | resLoan hs ht | resBorrow hs ht | activatedResLoan hs ht | activatedResBorrow hs ht
  | cyclicResLoan hs ht | cyclicResBorrow hs ht | fnPtr hs ht | ghost hs ht =>
      subst hs; subst ht; rfl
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
    {Ξ : LftCtx} {v r : Value}
    {P : PathElems}
    (hnone : v.noLifetimeFor Ξ)
    (hread : Read v P r) :
    r.noLifetimeFor Ξ := by
  induction hread with
  | ghost hv hp hi ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      exact ih hnone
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
  | @fieldAdt _ _ component T n? cons αs τs values _ index _ Q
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
    {Ξ : LftCtx} {Ω : Env}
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
    {Γ Γ₀ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hvalid : Env.AllValidLifetimes Γ₀ Ω)
    (hH : Ω.hiddenAdt ⊆ (Γ.killSet Alpha).hidden)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    ∀ p ∈ Ω'.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead := by
  have hDwf := hwf.declsWf
  have hwfb := hwf.bindingsWf
  have htyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ →
      τ.AllFrozen (Γ.killSet Alpha) :=
    hwf.tyVarsWf.frozen
  clear hwf
  have hHb : ∀ p ∈ Ω.bindings, p.2.hiddenAdt ⊆ (Γ.killSet Alpha).hidden :=
    fun p hp => (Env.binding_hiddenAdt_subset hp).trans hH
  unfold Env.noLifetimeFor at hnone
  unfold Env.AllValidLifetimes at hvalid
  unfold Env.EndLifetimes at hend
  obtain ⟨-, hend⟩ := hend
  generalize Ω.bindings = bindings at hwfb hnone hvalid hHb hend
  generalize Ω'.bindings = bindings' at hend ⊢
  intro p' hp'
  induction hend with
  | nil =>
      simp at hp'
  | @cons p p' ps ps' hhead htail ih =>
      simp only [List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact Value.WellFormed.endLifetimes hDwf
          htyFrozen (fun _ hη => (Γ.killSet Alpha).hiddenLive hη)
          (fun _ hβ => absurd hβ (by simp))
          (hwfb p (by simp))
          (hnone p (by simp)) (hvalid p (by simp)) (hHb p (by simp)) hhead.2
      · exact ih
          (fun q hq => hwfb q (by simp [hq]))
          (fun q hq => hnone q (by simp [hq]))
          (fun q hq => hvalid q (by simp [hq]))
          (fun q hq => hHb q (by simp [hq]))
          hp'

def Capa.NoLifetimeFor
    (Ξ : LftCtx) : Capa → Prop
  | .deref α => BC.LftLive Ξ α
  | _ => True


private theorem PlaceEval.endLifetimes
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hctx : BC.EndCtx (Γ.killSet Alpha)
      (Γ.killSet Alpha) (Γ.killSet Alpha))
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
      PlaceEval (Γ.killSet Alpha) Ω'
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
      | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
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
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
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
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
  | enterGhost hv hi ih =>
      subst hv
      cases hendv with
      | ifThenElse hs => cases hs
      | ghost hs ht hv =>
          cases hs
          subst v'
          simp only [Value.noLifetimeFor] at hnone
          obtain ⟨out', he, hend⟩ := ih hv hnone hk
          exact ⟨out', .enterGhost rfl he, hend⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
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
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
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
          | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResLoan hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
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
          rw [BC.endLifetime_eq_self' (α := some γ) hγ,
            BC.endLifetime_eq_self' (α := some α₀) hα₀] at hle'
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
                    BC.LftLe (Γ.killSet Alpha) γ α₀ := by
              rcases hallow with himmut | ⟨γ, hkγ, hle⟩
              · exact Or.inl himmut
              · have hle' := hctx.lftLe hle
                have hγ : BC.LftLiveOpt (Γ.killSet Alpha) (some γ) := by
                  subst hkγ
                  exact hk
                have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
                rw [BC.endLifetime_eq_self' (α := some γ) hγ,
                  BC.endLifetime_eq_self' (α := some α₀) hα₀] at hle'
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
  | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ index _ Q _
      hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | adt hsource htarget hlenα hαs hlenτ' hτ' hlenυ hcomponents
      | cons hsource htarget hlenτ' hτ' hlenυ hcomponents =>
          rename_i sourceValues targetValues _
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
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (h : τ.AllFrozen (Γ.killSet Alpha)) :
    τ.AllFrozen (Γ.killSet Alpha) := h

private theorem Value.EndLifetimes.symbolic_right_inv
    {Ξ : LftCtx} {v : Value} {s : SymbolId} {transparent : Bool} {lv : Literal}
    (h : v.EndLifetimes D Ξ (.lit (some (s, transparent)) lv)) :
    v = .lit (some (s, transparent)) lv := by
  cases h with
  | lit hs ht => cases ht; exact hs
  | ifThenElse hs ht | var hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrow hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrow hs ht | resLoan hs ht | resBorrow hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht | ghost hs ht => cases ht

private theorem Value.EndLifetimes.conditional_right_inv
    {Ξ : LftCtx} {v child : Value} {s : SymbolId} {b : Bool} {pin other : BC.Value}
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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht | ghost hs ht => cases ht


/-- Ending lifetimes keeps an ADT value, with its hidden list. -/
private theorem Value.EndLifetimes.adt_left_inv {Ξ : LftCtx} {v' : Value} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime}
    (h : (Value.adt T n cons αs? τs vs ηs).EndLifetimes D Ξ v') :
    ∃ T' n' cons' αs'? τs' vs', v' = .adt T' n' cons' αs'? τs' vs' ηs := by
  cases h with
  | adt hsource htarget =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, _, _, rfl⟩
  | cons hsource htarget =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, _, _, _, rfl⟩
  | lit hsource | var hsource | mutLoan hsource | cyclicMutLoan hsource | fakeMutLoan hsource
  | shrLoan hsource | shrBorrow hsource | deadShrBorrow hsource | resBorrow hsource
  | activatedResBorrow hsource | cyclicResBorrow hsource | resLoan hsource
  | activatedResLoan hsource | ghost hsource | cyclicResLoan hsource | box hsource
  | botNone hsource | botSome hsource | tuple hsource | mutBorrow hsource
  | deadMutBorrow hsource | cyclicMutBorrow hsource | virtualMutLoan hsource | fnPtr hsource
  | ifThenElse hsource =>
      cases hsource

/-- The hidden constraints justified inside a value below the mode are kept by ending
    lifetimes (the ADT values keep their hidden lists, the mutable borrows and reserved loans
    their initial lifetimes). -/
private theorem Value.SatBelow.of_endLifetimes {Ξ Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {v v' : Value} (hend : v.EndLifetimes D Ξ v')
    (h : Value.SatBelow Γ' H m v') : Value.SatBelow Γ' H m v := by
  refine h.of_reads ?_ ?_ ?_ ?_
  · intro P T n cons αs? τs vs ηs hr
    obtain ⟨r', hr', hend'⟩ := hend.read hr
    obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := Value.EndLifetimes.adt_left_inv hend'
    exact ⟨T', n', cons', αs'?, τs', vs', hr'⟩
  · intro P ℓ α₀ α τ_p_0 τ_p v_c hr
    obtain ⟨r, hr', hend'⟩ := hend.read_right hr
    obtain ⟨σ_p_0, σ_p, source, rfl, -, -, -⟩ := Value.EndLifetimes.mutBorrow_right_inv hend'
    exact ⟨ℓ, α, σ_p_0, σ_p, source, hr'⟩
  · intro P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hr
    obtain ⟨r, hr', hend'⟩ := hend.read_right hr
    obtain ⟨p₀, f₀, ts₀, c₀, rfl, -, -, -, -⟩ := Value.EndLifetimes.resLoan_right_inv hend'
    exact ⟨res, ℓ, α, p₀, c₀, vis, β₀, β, f₀, ts₀, hr'⟩
  · intro P x hr hx
    obtain ⟨r, hr', hend'⟩ := hend.read_right hr
    exact ⟨r, hr', hend'.shcOpaque_left hx⟩

/-- The hidden constraints justified inside a value below every lifetime bounded by `U` are kept
    by ending lifetimes (`Value.SatBelow.of_endLifetimes` at the mode of each such lifetime). -/
private theorem Value.SatBelowBound.of_endLifetimes {Ξ Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {v v' : Value} (hend : v.EndLifetimes D Ξ v')
    (h : Value.SatBelowBound Γ' H U v') : Value.SatBelowBound Γ' H U v := by
  intro ρ hρ hU
  have h' : Value.SatBelow Γ' H (.sharedExists (some ρ)) v' := by
    intro α₀ ρ' hm hρ' hle
    cases hm
    exact h ρ' hρ' (fun u hu => BC.LftLe.trans hle (hU u hu))
  exact (h'.of_endLifetimes hend) ρ ρ rfl hρ (BC.LftLe.refl rfl)

/-- Ending the lifetimes dead in `Ξ` is a context ending in every weakening of `Ξ`. -/
private theorem SharedEndCtx.of_ctxLe {Ξ Γ' : LftCtx} (hle : BC.Ctx.Le Ξ Γ') :
    SharedEndCtx Γ' Γ' Ξ where
  endCtx := by
    have heq : ∀ α : Option Lifetime, BC.LftEq Γ' α (BC.LftCtx.endLft Ξ α) := by
      intro α
      by_cases hd : BC.LftDead Ξ α
      case pos =>
        rw [BC.LftCtx.endLft, if_pos hd]
        exact ⟨.deadLe (hle.lftDead hd), .deadLe .empty⟩
      case neg =>
        rw [BC.LftCtx.endLft, if_neg hd]
        exact ⟨.refl rfl, .refl rfl⟩
    refine ⟨fun {α β} h => (heq α).2.trans (h.trans (heq β).1), fun {α} h => ?_⟩
    by_cases hd : BC.LftDead Ξ α
    case pos =>
      rw [BC.LftCtx.endLft, if_pos hd]
      exact .empty
    case neg =>
      rw [BC.LftCtx.endLft, if_neg hd]
      exact h
  endedDead := fun h => hle.lftDead h

/-! #### The positional bounds along the metadata ending -/

private theorem Value.EndLifetimes.cyclicMutBorrow_left {D : BC.DeclCtx} {Ξ : LftCtx} {x : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {v_c : Value} (h : x.EndLifetimes D Ξ (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ Α' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
      x = .cyclicMutBorrow ℓ Α' α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c := by
  cases h with
  | cyclicMutBorrow hv hv' _ _ _ _ _ =>
      cases hv'
      exact ⟨_, _, _, _, _, _, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicResLoan_left {D : BC.DeclCtx} {Ξ : LftCtx} {x : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {v_c : Value}
    (h : x.EndLifetimes D Ξ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)) :
    ∃ Α' τ'_f τs' v'_c, x = .cyclicResLoan vis ℓ Α' β₀ β τ'_f τs' v'_c := by
  cases h with
  | cyclicResLoan hv hv' _ _ _ _ =>
      cases hv'
      exact ⟨_, _, _, _, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutBorrow_left {D : BC.DeclCtx} {Ξ : LftCtx} {x : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : x.EndLifetimes D Ξ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ τ'_p_0 τ'_p v'_c, x = .mutBorrow ℓ α₀ α τ'_p_0 τ'_p v'_c := by
  cases h with
  | mutBorrow hv hv' _ _ _ =>
      cases hv'
      exact ⟨_, _, _, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resLoan_left {D : BC.DeclCtx} {Ξ : LftCtx} {x : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : x.EndLifetimes D Ξ (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    ∃ τ'_p v'_c τ'_f τs', x = .resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs' := by
  cases h with
  | resLoan hv hv' _ _ _ _ _ =>
      cases hv'
      exact ⟨_, _, _, _, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_right {D : BC.DeclCtx} {Ξ : LftCtx} {x' : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (h : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).EndLifetimes D Ξ x') :
    ∃ Α' τ'_f τs', x' = .cyclicMutLoan vis ℓ Α' α τ'_f τs' := by
  cases h with
  | cyclicMutLoan hv hv' _ _ _ =>
      cases hv
      exact ⟨_, _, _, hv'⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicResBorrow_right {D : BC.DeclCtx} {Ξ : LftCtx}
    {x' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : (Value.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs).EndLifetimes D Ξ x') :
    ∃ Α' τ'_f_0 τ'_f τ'_p τs', x' = .cyclicResBorrow ℓ Α' β₀ β τ'_f_0 τ'_f τ'_p τs' := by
  cases h with
  | cyclicResBorrow hv hv' _ _ _ _ _ =>
      cases hv
      exact ⟨_, _, _, _, _, hv'⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_right {D : BC.DeclCtx} {Ξ : LftCtx}
    {x' : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (h : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).EndLifetimes D Ξ x') :
    ∃ Α' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
      x' = .cyclicMutBorrow ℓ Α' α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c ∧ v_c.EndLifetimes D Ξ v'_c := by
  cases h with
  | cyclicMutBorrow hv hv' _ _ _ _ hc =>
      cases hv
      exact ⟨_, _, _, _, _, _, hv', hc⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicResLoan_right {D : BC.DeclCtx} {Ξ : LftCtx}
    {x' : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).EndLifetimes D Ξ x') :
    ∃ Α' τ'_f τs' v'_c,
      x' = .cyclicResLoan vis ℓ Α' β₀ β τ'_f τs' v'_c ∧ v_c.EndLifetimes D Ξ v'_c := by
  cases h with
  | cyclicResLoan hv hv' _ _ _ hc =>
      cases hv
      exact ⟨_, _, _, _, hv', hc⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.shrLoan_right {D : BC.DeclCtx} {Ξ : LftCtx} {x' : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (h : (Value.shrLoan vis ℓ α v).EndLifetimes D Ξ x') :
    ∃ v', x' = .shrLoan vis ℓ α v' := by
  cases h with
  | shrLoan hv hv' _ =>
      cases hv
      exact ⟨_, hv'⟩
  | _ => simp only [reduceCtorEq] at *

/-- **The positional bounds of a shared loan along the metadata ending**: the bounding shared
    loan and every value of the logical read keep their positions, kinds and initial lifetimes;
    the read ends at the image of the bounded loan, by the uniqueness of shared loans. -/
private theorem Value.BoundAtLoan.endLifetimes {D : BC.DeclCtx} {Ξ : LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω')
    (hloanUnique : ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId} {α α' : Option Lifetime}
      {v v' : Value}, EnvRead Ω π (.shrLoan vis ℓ α v) → EnvRead Ω π' (.shrLoan vis' ℓ α' v') →
      π' = π)
    {U : List (Option Lifetime)} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {v_l v_l' : Value} (hloan : EnvRead Ω π_l (.shrLoan vis ℓ β v_l))
    (hloan' : EnvRead Ω' π_l (.shrLoan vis ℓ β v_l'))
    (hU : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β v_l)) :
    Value.BoundAtLoan Ω' U (.shrLoan vis ℓ β v_l') := by
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hro, hρo, hlog⟩ := hU
  obtain ⟨y, hy, hendy⟩ := hend.read hro
  obtain ⟨w', rfl⟩ := hendy.shrLoan_right
  refine ⟨π_o, vis_o, ℓ_o, ρ_o, w', hy, hρo, ?_⟩
  intro Γ ρ hρ
  let R : Value → Value → Prop := fun a a' =>
    ∃ π, EnvRead Ω π a ∧ EnvRead Ω' π a' ∧ a.EndLifetimes D Ξ a'
  have hcond : ∀ {a a' : Value} {P : PathElems}, a.EndLifetimes D Ξ a' →
      HiddenPathConds Γ ρ a P → HiddenPathConds Γ ρ a' P := by
    intro a a' P ha hP
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hPe hb
      obtain ⟨X, hX, hendX⟩ := ha.read_right hb
      obtain ⟨Α', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, rfl⟩ := hendX.cyclicMutBorrow_left
      exact hP.1 P₁ P₂ ℓ' Α' α τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c hPe hX
    · intro P₁ P₂ vis' ℓ' Α_c β₀ β' τ_f τs v_c hPe hb
      obtain ⟨X, hX, hendX⟩ := ha.read_right hb
      obtain ⟨Α', τ'_f, τs', v'_c, rfl⟩ := hendX.cyclicResLoan_left
      exact hP.2.1 P₁ P₂ vis' ℓ' Α' β₀ β' τ'_f τs' v'_c hPe hX
    · intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hPe hb
      obtain ⟨X, hX, hendX⟩ := ha.read_right hb
      obtain ⟨τ'_p_0, τ'_p, v'_c, rfl⟩ := hendX.mutBorrow_left
      exact hP.2.2.1 P₁ P₂ ℓ' α₀ α τ'_p_0 τ'_p v'_c hPe hX
    · intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β' τ_f τs hPe hb
      obtain ⟨X, hX, hendX⟩ := ha.read_right hb
      obtain ⟨τ'_p, v'_c, τ'_f, τs', rfl⟩ := hendX.resLoan_left
      exact hP.2.2.2 P₁ P₂ res ℓ' α₀ α τ'_p v'_c vis' β₀ β' τ'_f τs' hPe hX
  obtain ⟨x, hx, π, hxπ, hxπ', -⟩ := (hlog Γ ρ hρ).transport id R R (fun _ h => h)
    (fun {a a' w P} hR hw hP => by
      obtain ⟨π, ha, ha', hend_a⟩ := hR
      obtain ⟨w', hw', hendw⟩ := hend_a.read hw
      exact ⟨P, w', hw', hcond hend_a hP, π ++ P, ha.append hw, ha'.append hw', hendw⟩)
    (fun {vis ℓ Α α τ_f τs w'} hR => by
      obtain ⟨-, -, -, hendw⟩ := hR
      obtain ⟨Α', τ'_f, τs', rfl⟩ := hendw.cyclicMutLoan_right
      exact ⟨vis, Α', α, τ'_f, τs', rfl⟩)
    (fun {π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c} hb => by
      obtain ⟨z, hz, hendz⟩ := hend.read hb
      obtain ⟨Α', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, rfl, hendc⟩ := hendz.cyclicMutBorrow_right
      exact ⟨π, Α', β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hz, π ++ [PathElem.cycle],
        hb.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)),
        hz.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)), hendc⟩)
    (fun {ℓ Α β₀ β τ_f_0 τ_f τ_p τs w'} hR => by
      obtain ⟨-, -, -, hendw⟩ := hR
      obtain ⟨Α', τ'_f_0, τ'_f, τ'_p, τs', rfl⟩ := hendw.cyclicResBorrow_right
      exact ⟨Α', β, τ'_f_0, τ'_f, τ'_p, τs', rfl⟩)
    (fun {π vis ℓ Α β₀ β τ_f τs v_c} hl => by
      obtain ⟨z, hz, hendz⟩ := hend.read hl
      obtain ⟨Α', τ'_f, τs', v'_c, rfl, hendc⟩ := hendz.cyclicResLoan_right
      exact ⟨π, vis, Α', β, τ'_f, τs', v'_c, hz, π ++ [PathElem.loan],
        hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)),
        hz.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)), hendc⟩)
    ⟨π_o, hro, hy, hendy⟩
  have hπ : π = π_l := hloanUnique hloan hxπ
  subst hπ
  rw [EnvRead.det hxπ' hloan'] at hx
  exact hx

private theorem Env.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hvalid : Env.AllValidLifetimes Γ₀ Ω)
    (hH : Ω.hiddenAdt ⊆ (Γ.killSet Alpha).hidden)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω' allowDead := by
  have hD : D.WellFormed := hwf.declsWf
  have hctx : BC.EndCtx (Γ.killSet Alpha) (Γ.killSet Alpha) (Γ.killSet Alpha) :=
    LftCtxWellFormed.endLifetimesCtx (Γ := Γ.toLftCtx) (Alpha := Alpha)
  have hshared := SharedEndCtx.terminal hctx
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hend.bindingsWf hwf hnone hvalid hH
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
            subtypeEndWF hwf.declsWf hctx hpb hlw.2.2.2.2.2.2.2.2.2.1 hp hp_b,
            subtypeEndWF hwf.declsWf hctx hfb hbw.2.2.2.2.2.2.2.2.1 hf_b hf⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resLoan hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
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
            subtypeEndWF hwf.declsWf hctx hpl hlw.2.2.2.2.2.2.2.2.2.1 hp_l hp,
            subtypeEndWF hwf.declsWf hctx hfl hbw.2.2.2.2.2.2.2.2.1 hf hf_l⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | activatedResLoan hs | activatedResBorrow hs | cyclicResLoan hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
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
            CompatType.reservedPayload (BC.Compat.endLifetimesRec hwf.declsWf
              (HasType.reservedCompat hwf.declsWf (hlw.2.2.2.1.weak hwf.declsWf) htype)
              hlw.2.2.2.1.toBC (Value.EndLifetimes.toBC hc hnl.2.2) hp hlw.2.2.2.1.toBC_closed),
            subtypeEndWF hwf.declsWf hctx hfb hbw.2.2.2.2.2.1 hf_b hf⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResLoan hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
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
            CompatType.reservedPayload (BC.Compat.endLifetimesRec hwf.declsWf
              (HasType.reservedCompat hwf.declsWf (hlw.2.2.2.1.weak hwf.declsWf) htype)
              hlw.2.2.2.1.toBC (Value.EndLifetimes.toBC hc hnl.2.2) hp hlw.2.2.2.1.toBC_closed),
            subtypeEndWF hwf.declsWf hctx hfl hbw.2.2.2.2.2.1 hf hf_l⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
    crlContent := by
      intro π vis ℓ A b₀ β f ts current hr
      obtain ⟨old, hr₀, hm⟩ := hend.read_right hr
      obtain ⟨A₀, f₀, ts₀, c₀, rfl, rfl, hf, hts, hc⟩ := hm.cyclicResLoan_right_inv
      obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, htype⟩ := hwf.crlContent hr₀
      obtain ⟨borrow', hb', hm_b⟩ := hend.read hb
      cases hm_b with
      | ifThenElse hs => cases hs
      | cyclicResBorrow hs ht hp hn hts_b hf₀ hf_b =>
          cases hs
          subst borrow'
          have hlw := Env.wellFormed_read_at hwf.bindingsWf hr₀
          have hnl := Env.noLifetimeFor_read hnone hr₀
          simp only [Value.noLifetimeFor] at hnl
          exact ⟨π_b, b_b, _, _, _, _, hb',
            HasType.endLifetimesCtx hwf.declsWf htype (fun _ hx => hx)
              (hlw.2.2.2.1.weak hwf.declsWf) hnl.2.2 hc hp⟩
      | var hs | lit hs | tuple hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
      | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs
      | fakeMutLoan hs | shrLoan hs | shrBorrow hs | deadShrBorrow hs
      | resBorrow hs | resLoan hs | activatedResLoan hs | activatedResBorrow hs
      | cyclicResLoan hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs
    cmbContent := by
      intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c current hborrow'
      obtain ⟨borrow, hborrow, hendBorrow⟩ :=
        hend.read_right hborrow'
      obtain ⟨A₀, σ_p_0, σ_p, σ_c_0, σ_c, source, rfl, rfl, hp₀, hp, hc₀, hc, hcurrent⟩ :=
        hendBorrow.cyclicMutBorrow_right_inv
      obtain ⟨π_l, vis, α, σ_f, σs, hloan, htype⟩ :=
        hwf.cmbContent hborrow
      obtain ⟨loan', hloan', hendLoan⟩ :=
        hend.read hloan
      cases hendLoan with
      | cyclicMutLoan hsource htarget hf hlen hs =>
          cases hsource
          subst_vars
          have hborrowNone := Env.noLifetimeFor_read hnone hborrow
          simp only [Value.noLifetimeFor] at hborrowNone
          refine ⟨π_l, vis, α, _, _, hloan', ?_⟩
          exact HasType.endLifetimesCtx hwf.declsWf htype (fun _ hx => hx)
            ((Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.1.weak hwf.declsWf)
            hborrowNone.2 hcurrent hf
      | _ => simp only [reduceCtorEq] at *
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
            extSubtypeEndWF hwf.declsWf hctx hrelated.2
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
            extSubtypeEndWF hwf.declsWf hctx hrelated.2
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
        refine ⟨π_b, β, _, _, _, _, _, hborrow', ?_⟩
        have hwc := (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2.2.1
        exact BC.Compat.endLifetimesRec hwf.declsWf htype hwc.toL hc hf hwc.closed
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
        refine ⟨π_l, vis, α, _, _, hloan', ?_⟩
        have hwc := (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.2.2.2.1
        exact BC.Compat.endLifetimesRec hwf.declsWf htype hwc.toL hc hf hwc.closed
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
    obtain ⟨σ₀, σ, rfl, h₀, -⟩ :=
      hendBorrow.shrBorrow_right_inv
    obtain ⟨π_l, vis_l, β, v_l, hloan, hle, U, hαU, hU, hup⟩ :=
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
        refine ⟨π_l, vis_l, β, _, hloan', hle', U, hαU,
          Value.BoundAtLoan.endLifetimes hend (fun h₁ h₂ => hwf.loanUnique h₁ h₂ rfl rfl)
            hloan hloan' hU, ?_⟩
        have hrootLoan := hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
        have hm : (BC.ExtSubtypeMode.sharedExists (some α₀)).endLft (Γ.killSet Alpha) =
            .sharedExists (some α₀) := by
          simp only [BC.ExtSubtypeMode.endLft]
          rw [BorrowCheck.BC.LftCtx.endLft_eq_self hα₀]
        have hUe : U.map (BC.LftCtx.endLft (Γ.killSet Alpha)) = U := by
          refine (List.map_congr_left fun u hu => ?_).trans (List.map_id U)
          rw [BC.LftCtx.endLft, if_neg fun hd => (hd.leDead (hαU u hu)).not_live hborrowNone.1]
          rfl
        have hwσ := (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.1
        intro _ Γ'' hle'' hnew hs hsU
        have hsub' :=
          (hup hwσ Γ'' hle'' hnew (hs.of_endLifetimes hv_l)
            (hsU.of_endLifetimes hv_l)).endLifetimesCtxRec hwf.declsWf
            (SharedEndCtx.of_ctxLe hle'')
            (Env.wellFormed_read_at hwf.bindingsWf hrootLoan).bcWellFormed
            ((Env.wellFormed_read_at hwf.bindingsWf hrootLoan).weak hwf.declsWf)
            hwσ hv_l h₀ (hvalid.read hrootLoan)
        rw [hm, hUe] at hsub'
        exact hsub'
    | _ => simp only [reduceCtorEq] at *

private theorem Env.AnonDroppable.endLifetimes {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hdrop : Env.AnonDroppable D Δ
      (Γ.killSet Alpha) Ω)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hwf' : Env.WellFormed D Δ
      (Γ.killSet Alpha) Ω' allowDead) {Γv : LftCtx}
    (hvalid : Env.AllValidLifetimes Γv Ω) :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω' := by
  have hDwf := hwf'.declsWf
  have hwfb' := hwf'.bindingsWf
  have hwfb : ∀ p ∈ Ω.bindings, p.2.BCWellFormed D Δ ∧ p.2.WeakWellFormed D Δ :=
    fun p hp => ⟨(hwf.bindingsWf p hp).bcWellFormed, (hwf.bindingsWf p hp).weak hDwf⟩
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
          hsourceBCWf.1 hsourceBCWf.2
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
    {Ξ : LftCtx} {Ω Ω' : Env}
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
    | cyclicResBorrow hs | box hs | adt hs | cons hs | botNone hs | botSome hs | fnPtr hs | ghost hs => cases hs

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
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hclosed : Ω.ClosedCycles) :
    ∃ Ω',
      Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω' ∧
      Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω' ∧
      Ω'.ClosedCycles ∧
      Ω'.toBC = Ω'_r := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  obtain ⟨Ω_r, hto, hendBC⟩ :=
    hinv.bcEnd
  rw [← hto] at hendBC
  obtain ⟨Ω', hend, hto'⟩ :=
    Env.endLifetimes_lift
      (fun p hp => (hinv.wellFormed.bindingsWf p hp).weak hinv.wellFormed.declsWf)
      hnone hendBC
  have hvalid' :=
    hinv.allValid.endLifetimes (Γ' := Γ.killSet Alpha)
      (fun _ _ hlive => hlive)
      (fun η hη _ => (Γ.killSet Alpha).hiddenLive (LftCtx.hidden_subset_killSet hhid hη))
      hnone ((Env.hiddenAdt_subset_hiddenOf _).trans hinv.hiddenInv.hiddenSub) hend
  have hwf' :=
    hinv.wellFormed.endLifetimes
      hnone hinv.allValid
      (fun _ hη => LftCtx.hidden_subset_killSet hhid
        (((Env.hiddenAdt_subset_hiddenOf _).trans hinv.hiddenInv.hiddenSub) hη)) hend
  have hdrop' :
      Env.AnonDroppable D Δ
        (Γ.killSet Alpha) Ω' :=
    Env.AnonDroppable.endLifetimes
      (Ω := Ω) (Ω' := Ω')
      hinv.anonDroppable
      hnone hend hinv.wellFormed hwf' hinv.allValid
  have hclosed' : Ω'.ClosedCycles := hclosed.endLifetimes hend
  have hwellFormedAndLive :
      Env.WellFormedAndLive D Δ
        (Γ.killSet Alpha) Ω' true := {
    toWellFormed := hwf'
    allLive := hvalid'
  }
  exact ⟨Ω', hend, hwellFormedAndLive, hdrop', hclosed', hto'⟩

/-- Retain the same endpoint invariants for a supplied legal metadata-ending
choice, allowing the caller frame to select identity metadata. -/
theorem Env.ReorgInvariant.finish_chosen {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω' ∧ Ω'.ClosedCycles := by
  have hvalid' :=
    hinv.allValid.endLifetimes (Γ' := Γ.killSet Alpha)
      (fun _ _ hlive => hlive)
      (fun η hη _ => (Γ.killSet Alpha).hiddenLive (LftCtx.hidden_subset_killSet hhid hη))
      hnone ((Env.hiddenAdt_subset_hiddenOf _).trans hinv.hiddenInv.hiddenSub) hend
  have hwf' := hinv.wellFormed.endLifetimes hnone hinv.allValid
    (fun _ hη => LftCtx.hidden_subset_killSet hhid
      (((Env.hiddenAdt_subset_hiddenOf _).trans hinv.hiddenInv.hiddenSub) hη)) hend
  have hdrop' : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω' :=
    Env.AnonDroppable.endLifetimes hinv.anonDroppable hnone hend hinv.wellFormed hwf'
      hinv.allValid
  have hclosed' : Ω'.ClosedCycles := hclosed.endLifetimes hend
  exact ⟨{ toWellFormed := hwf', allLive := hvalid' }, hdrop', hclosed'⟩

/-- Outer-frame frozen lifetimes survive ending an endable group. Its cascade
    preserves the frozen set, so validity transports between the two intrinsic
    frozen-only contexts. Frame shape is preserved by environment ending. -/
theorem Env.OuterFramesFrozen.endLifetimes {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.OuterFramesFrozen (Γ.killSet Alpha) Ω' := by
  have hmap : ∀ α, BC.LftLive Γ.frozenOrHidden α →
      BC.LftLive (Γ.killSet Alpha) α →
      BC.LftLive (Γ.killSet Alpha).frozenOrHidden α := by
    intro α hα hlive
    change α ∈ Γ.toLftCtx.frozenOnly.live ∪ Γ.hidden at hα
    change α ∈ (Γ.killSet Alpha).toLftCtx.frozenOnly.live ∪ (Γ.killSet Alpha).hidden
    rcases Finset.mem_union.mp hα with h | h
    · refine Finset.mem_union_left _ ?_
      show α ∈ (Γ.toLftCtx.killSet Alpha).frozen
      rw [hgroup.killSet_frozen]
      exact h
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hlive⟩)
  have hmapH : ∀ η, BC.LftLive Γ.frozenOrHidden η →
      BC.LftLive (Γ.killSet Alpha).frozenOrHidden η := by
    intro η hη
    change η ∈ Γ.toLftCtx.frozenOnly.live ∪ Γ.hidden at hη
    change η ∈ (Γ.killSet Alpha).toLftCtx.frozenOnly.live ∪ (Γ.killSet Alpha).hidden
    rcases Finset.mem_union.mp hη with h | h
    · refine Finset.mem_union_left _ ?_
      show η ∈ (Γ.toLftCtx.killSet Alpha).frozen
      rw [hgroup.killSet_frozen]
      exact h
    · exact Finset.mem_union_right _ (LftCtx.hidden_subset_killSet hhid h)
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
      · exact Value.AllValidLifetimes.endLifetimes hmap (fun η _ hl => hmapH η hl)
          (hfrozen q (by simp)) (hnoneOuter q (by simp)).eraseHidden.eraseCyclicSets
          (subset_refl _) hhead.2.eraseHidden.eraseCyclicSets
      · exact ih (fun r hr => hfrozen r (by simp [hr]))
          (fun r hr => hnoneOuter r (by simp [hr])) hp'

private theorem Value.EndLifetimes.toMutOrCyclicBorrow_right
    {Ξ : LftCtx} {v v' current' : Value} {ℓ : LoanId}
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
    {Ξ : LftCtx} {v v' current' : Value} {ℓ : LoanId}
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
  | ifThenElse | fnPtr | ghost => cases hborrow

private theorem Value.EndLifetimes.toMutOrCyclicLoan_right
    {Ξ : LftCtx} {v v' : Value} {ℓ : LoanId}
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
theorem Env.BorrowDepAcyclic.metadataEnding {Ξ : LftCtx} {Ω Ω' : Env}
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
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hfrozen : ∀ α, BC.LftLive (Γ.killSet Alpha) α →
      α ∈ (Γ.killSet Alpha).frozen ∨ α ∈ (Γ.killSet Alpha).hidden)
    (hH : Ω.hiddenAdt ⊆ (Γ.killSet Alpha).hidden) :
    Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' := by
  have hwf' := hwf.toWellFormed.endLifetimes hnone hwf.allLive hH hend
  have hall' : Env.AllValidLifetimes (Γ.killSet Alpha) Ω' :=
    hwf.allLive.endLifetimes (fun _ ha _ => ha) (fun _ _ ha => ha) hnone (subset_refl _) hend
  have hvalidFrozen : Env.AllValidLifetimes (Γ.killSet Alpha).frozenOrHidden Ω' :=
    hwf.allLive.endLifetimes (Γ' := (Γ.killSet Alpha).frozenOrHidden)
      (fun α ha _ => (hfrozen α ha).elim (Finset.mem_union_left _)
        (Finset.mem_union_right _))
      (fun α _ ha => (hfrozen α ha).elim (Finset.mem_union_left _)
        (Finset.mem_union_right _)) hnone (subset_refl _) hend
  refine ⟨⟨?_, hdrop.endLifetimes hnone hend hwf.toWellFormed hwf' hwf.allLive, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · -- TODO(exadt-w3): hiddenWf preservation by the metadata ending: needs
    -- `hidden_wf(Γ, Ω)` among the hypotheses and its transport by `Env.EndLifetimes`
    -- (hidden lifetimes are kept, `Α ∩ hidden = ∅`).
    sorry
  · -- TODO(exadt-w3): hiddenConstraintsValid preservation by the metadata ending:
    -- needs `hidden_constraints_valid(Γ, Ω)` among the hypotheses and its transport by
    -- `Env.EndLifetimes` into `killSet(Γ, Α)`.
    sorry
  · -- TODO(exadt-w3): `cyclic_sets_covered(Γ.killSet Alpha, Ω')` after the metadata ending:
    -- needs `cyclic_sets_covered` of the source among the hypotheses and its transport by
    -- `Env.EndLifetimes` (which rewrites only lifetimes of the dying set to dead ones and
    -- keeps the cyclic sets, the places of the pairs and the visible shared loans of the
    -- anchor walks).
    sorry
  · -- TODO(exadt-w3): `shc_closed(kill(Γ, Α), Ω')` after Reorg-EndLifetimes: killing changes the crossings
    -- of the recorded sets; the simulation appends Reorg-AddHiddenConstraint steps to close it.
    exact sorry

/-- Ending preserves a payload's original frozen context whenever those
frozen lifetimes stay live in the actual ending context. -/
theorem Call.ending_preserves_frozen {Γ : BC.LftCtx} {Ξ : LftCtx} {v v' : Value}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (hend : Value.EndLifetimes D Ξ v v') (hf : v.Frozen Γ) :
    v'.Frozen Γ :=
  Value.Frozen.endLifetimes havoid hend hf

/-- Metadata ending also preserves the weaker original outer-frame check,
which admits empty lifetimes and exempts bottom layouts. -/
theorem Call.ending_preserves_frozenLifetimes {Γ Ξ : LftCtx} {v v' : Value}
    (hnone : v.noLifetimeFor Ξ) (hend : Value.EndLifetimes D Ξ v v')
    (hf : v.FrozenLifetimes Γ) : v'.FrozenLifetimes Γ :=
  Value.AllValidLifetimes.endLifetimes (fun _ ha _ => ha) (fun _ _ ha => ha) hf
    hnone.eraseHidden.eraseCyclicSets (subset_refl _)
    hend.eraseHidden.eraseCyclicSets

end BorrowCheck.LLBCA

end
