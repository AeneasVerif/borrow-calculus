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
public import BorrowCheck.BC.Proofs.EndLifetimesNl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LCvClose
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnPtrEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EntryFacts
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.EraseDead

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
  | @adt _ _ _ _ _ _ _ _ υs υs' _ _ _ hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ _ =>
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
  | @cons _ _ _ _ _ _ υs υs' _ _ hsource htarget hlenτ' hτ' hlenυ hυ =>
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
  | @adt _ _ _ _ _ _ _ _ υs υs' _ _ _ hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ _ =>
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
  | @cons _ _ _ _ _ _ υs υs' _ _ hsource htarget hlenτ' hτ' hlenυ hυ =>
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

private theorem Value.EndLifetimes.childAt_left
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
          obtain ⟨hiTarget, hget⟩ :=
            List.getElem?_eq_some_iff.mp hchild
          subst child
          have hiT : i < vs'.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hiT,
            hcomponents i hiTarget⟩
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
  | @adt _ _ _ _ _ _ _ _ υs υs' _ _ _ hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ _ =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child
          have hfT : f < υs'.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfT, hυ f hf⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
  | @cons _ _ _ _ _ _ υs υs' _ _ hsource htarget hlenτ' hτ' hlenυ hυ =>
      subst_vars
      cases e with
      | cycle | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | field f =>
          obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hchild
          subst child
          have hfT : f < υs'.length := by omega
          exact ⟨_, List.getElem?_eq_getElem hfT, hυ f hf⟩
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild

private theorem Value.EndLifetimes.read_left
    {Ξ : LftCtx} {v v' r : Value}
    {P : PathElems}
    (hend : v.EndLifetimes D Ξ v')
    (hread : Read v P r) :
    ∃ r', Read v' P r' ∧ r.EndLifetimes D Ξ r' := by
  induction P generalizing v v' r with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      subst r
      exact ⟨v', .base rfl rfl, hend⟩
  | cons e P ih =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, hread'⟩ := hread
      obtain ⟨child', hchild', hendChild⟩ := hend.childAt_left hchild
      obtain ⟨r', hr', hendr⟩ := ih hendChild hread'
      exact ⟨r', Read.cons_iff.mpr ⟨child', hchild', hr'⟩, hendr⟩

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

private theorem Value.AllValidLifetimes.endLifetimes
    {Γ Γ' : BC.LftCtx} {Ξ : LftCtx}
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
  | adt hsource htarget hlenα hαs hlenτ' hτ' hlenυ hυ hpin ihυ =>
      rename_i T n? βs βs' τs' ρs' υs υs' ηs τ_h_0? τ'_h_0?
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨fun α hα => ?_, ?_, ?_, fun η hη => hmap _ (hall.2.2.2.1 η hη) (hnone.2 η hη), ?_⟩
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
          (hnone.1 _ (List.getElem_mem hkSource))
      · intro τ' hτ'
        rcases hpin with ⟨-, rfl⟩ | ⟨τ₀, τ₁, rfl, rfl, hend⟩
        · cases hτ'
        · obtain rfl := Option.some.inj hτ'
          exact BC.Value.AllValidLifetimes.endLifetimes hmap (hall.2.2.2.2 τ₀ rfl) hend
  | cons hsource htarget hlenτ hcompat hlenυ hυ ihυ =>
      rename_i υs υs' ηs τ_h_0?
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.AllValidLifetimes] at hall ⊢
      refine ⟨Values.AllValidLifetimes.of_get (fun k hk => ?_),
        fun η hη => hmap _ (hall.2 η hη) (hnone.2 η hη)⟩
      have hkSource : k < υs.length := by omega
      exact ihυ k hkSource (Values.AllValidLifetimes.get hall.1 k hkSource)
        (hnone.1 _ (List.getElem_mem hkSource))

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
  | .adt _ _ _ _ _ vs _ _, h => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.noLifetimeFor] at h ⊢
      exact ⟨Values.noLifetimeFor.eraseHidden (Ξ := Ξ) (vs := vs) h.1, h.2⟩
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
  | adt hv hv' hlenα hα hlenτ hτ hlenυ _ hpin ih =>
      subst hv hv'
      refine .adt rfl rfl hlenα hα hlenτ hτ (by simp only [Values.eraseHiddenLoanLifetimes_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_) hpin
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
  | .adt _ _ _ _ _ vs _ _, h => by
      simp only [Value.eraseCyclicSets, Value.noLifetimeFor] at h ⊢
      exact ⟨Values.noLifetimeFor.eraseCyclicSets (Ξ := Ξ) (vs := vs) h.1, h.2⟩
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
  | adt hv hv' hlenα hα hlenτ hτ hlenυ _ hpin ih =>
      subst hv hv'
      refine .adt rfl rfl hlenα hα hlenτ hτ (by simp only [Values.eraseCyclicSets_eq_map,
        List.length_map, hlenυ]) (fun k hk => ?_) hpin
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
private theorem bcwf {Δ : TyVarCtx} {v : Value} (h : v.BCWellFormed D Δ) :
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
    {τ₀ τ₁ τ'₀ τ'₁ : BC.Value} (h : BC.Subtype D Δ Γ ∅ τ₀ τ₁)
    (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀) (h₁ : τ₁.EndLifetimes D Ξ τ'₁) :
    BC.Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  BC.Subtype.endLifetimesCtxRec hD hctx h hw.toL h₀ h₁ hw.closed
    (((h.toCompatRec hD hw.toL).closed_iff hD).mp hw.closed)

private theorem HasType.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β)
    {v v' : Value} {τ τ' : BC.Value}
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

private theorem Values.FrozenIn.of_get
    {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].FrozenIn Γ) :
    Values.FrozenIn Γ vs := by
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
  refine BC.Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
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
private theorem Value.FrozenIn.endLifetimes
    {Γ : BC.LftCtx} {Ξ : LftCtx}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α) :
    ∀ {v v' : Value}, Value.EndLifetimes D Ξ v v' →
      v.FrozenIn Γ → v'.FrozenIn Γ := by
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
      simp only [Value.FrozenIn] at h ⊢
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
      simp only [Value.FrozenIn] at h ⊢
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
      simp only [Value.FrozenIn] at h ⊢
      refine ⟨h.1, h.2.1, ih h.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.1, ?_⟩
      intro τ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact BCValueAllFrozenDeep.endLifetimes havoid (hseq i (by omega))
        (h.2.2.2.2 _ (List.getElem_mem (by omega)))
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      subst_vars
      intro h
      simp only [Value.FrozenIn] at h ⊢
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
      simp only [Value.FrozenIn] at h ⊢
      exact ⟨h.1, h.2.1, ih h.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp h.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc h.2.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hf h.2.2.2.2.2⟩
  | activatedResBorrow hs ht hp hf hi ih =>
      subst_vars
      intro h
      simp only [Value.FrozenIn] at h ⊢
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
      simp only [Value.FrozenIn] at hfrozen ⊢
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
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ih hfrozen
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i vs vs'
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact Values.FrozenIn.of_get (fun i hi =>
        ih i (by omega)
          (Values.FrozenIn.get hfrozen i (by omega)))
  | mutLoan hsource htarget hfuture hlen hcomponents =>
      rename_i ℓ α₀ α τ_f τ'_f τs τs'
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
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
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ⟨hfrozen.1, hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hpin
          hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hpromise
          hfrozen.2.2.2.1,
        ih hfrozen.2.2.2.2⟩
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc₀ hfrozen.2.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc hfrozen.2.2.2.2⟩
  | cyclicMutLoan hsource htarget hfuture hlen hcomponents =>
      subst_vars
      intro hfrozen
      -- `Value.FrozenIn` of a cyclic mutable loan is `False`.
      simp only [Value.FrozenIn] at hfrozen
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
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
      simp only [Value.FrozenIn] at hfrozen ⊢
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
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ⟨hfrozen.1, ih hfrozen.2⟩
  | shrBorrow hsource htarget hp hc =>
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid hp hfrozen.2.1,
        hfrozen.2.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid hc hfrozen.2.2.2⟩
  | deadShrBorrow hsource htarget htype₀ htype =>
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ⟨hfrozen.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype₀ hfrozen.2.1,
        BCValueAllFrozenDeep.endLifetimes havoid htype hfrozen.2.2⟩
  | box hsource htarget hinner ih =>
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ih hfrozen
  | botNone hsource htarget hcompat =>
      subst_vars
      intro _
      trivial
  | botSome hsource htarget hinner hcompat ih =>
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      exact ih hfrozen
  | adt hsource htarget hlenα hαs hlenτ' hτ' hlenυ hcomponents hpin ih =>
      rename_i βs βs' τs' ρs' υs υs' ηs τ_h_0? τ'_h_0?
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      obtain ⟨lfts, he, hlfts, hargs⟩ := hfrozen.2.2.1 trivial
      have he' : βs = lfts := Option.some.inj he
      subst lfts
      refine ⟨Values.FrozenIn.of_get (fun k hk =>
        ih k (by omega) (Values.FrozenIn.get hfrozen.1 k (by omega))), hfrozen.2.1, ?_, ?_⟩
      · intro _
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
      · intro _ hne τ' hτ'
        rcases hpin with ⟨-, rfl⟩ | ⟨τ₀, τ₁, rfl, rfl, hend⟩
        · cases hτ'
        · obtain rfl := Option.some.inj hτ'
          exact BCValueAllFrozenDeep.endLifetimes havoid hend (hfrozen.2.2.2 trivial hne τ₀ rfl)
  | cons hsource htarget hlenτ hcompat hlenυ hcomponents ih =>
      subst_vars
      intro hfrozen
      simp only [Value.FrozenIn] at hfrozen ⊢
      refine ⟨Values.FrozenIn.of_get (fun k hk =>
        ih k (by omega) (Values.FrozenIn.get hfrozen.1 k (by omega))), hfrozen.2.1,
        (fun hfalse => by cases hfalse), (fun hfalse => by cases hfalse)⟩

/-- `Value.FrozenIn.endLifetimes` at the context `Γ.hiddenFrozen` of `frozen_value`. -/
private theorem Value.Frozen.endLifetimes
    {Γ Ξ : LftCtx}
    (havoid : ∀ α ∈ Γ.hiddenFrozen.frozen, BC.LftLive Ξ α)
    {v v' : Value} (hend : Value.EndLifetimes D Ξ v v') (h : v.Frozen Γ) : v'.Frozen Γ :=
  Value.FrozenIn.endLifetimes havoid hend h

/-- An ADT produced by an ending step is an ending of an ADT with the same hidden list. -/
private theorem Value.EndLifetimes.adt_right_inv {Ξ : LftCtx} {v : Value} {T : String}
    {n : Nat} {c : Bool} {a : Option (List (Option Lifetime))} {t : List BC.Value}
    {u : List Value} {ηs : List Lifetime} {p : Option BC.Value}
    (h : v.EndLifetimes D Ξ (.adt T n c a t u ηs p)) :
    ∃ a₀ t₀ u₀ p₀, v = .adt T n c a₀ t₀ u₀ ηs p₀ := by
  cases h with
  | adt hs ht =>
      injection ht with hT hn hc ha ht hu hη hp
      subst hs hT hn hc hη
      exact ⟨_, _, _, _, rfl⟩
  | cons hs ht =>
      injection ht with hT hn hc ha ht hu hη hp
      subst hs hT hn hc hη
      exact ⟨_, _, _, _, rfl⟩
  | _ => simp only [reduceCtorEq] at *

/-- A metadata ending lists no new hidden lifetime. -/
private theorem Value.EndLifetimes.hiddenLists_subset {Ξ : LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') : v'.hiddenLists ⊆ v.hiddenLists := by
  intro η hη
  obtain ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  obtain ⟨r, hr₀, hm₀⟩ := hend.read_right hr
  obtain ⟨a₀, t₀, u₀, p₀, rfl⟩ := hm₀.adt_right_inv
  exact Value.mem_hiddenLists.mpr ⟨Pi, T, n, cons, a₀, t₀, u₀, ηs, p₀, hr₀, hm⟩

/-- **A metadata ending keeps `inits_frozen`.** EndValue keeps the initial lifetimes and the
    current lifetimes of the borrows, so every clause is kept. The set `X` of the initial
    lifetimes allowed for the borrows that BC sees as dead may shrink to its part live in the
    ending context: `no_lft` makes such an initial lifetime live. -/
theorem Value.InitsFrozen.endLifetimes {D : BC.DeclCtx} {Ξ : LftCtx} {F F' : BC.LftCtx}
    {X X' : Finset Lifetime} (hF : F.frozen ⊆ F'.frozen)
    (hX : ∀ x ∈ X, x ∈ Ξ.live → x ∈ X') {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') :
    v.noLifetimeFor Ξ → v.InitsFrozen F X → v'.InitsFrozen F' X' := by
  induction hend with
  | lit _ hv' => intro _ _; exact .lit hv'
  | var _ hv' => intro _ _; exact .var hv'
  | mutLoan hv hv' =>
      intro _ h
      subst hv hv'
      exact .mutLoan rfl (hF h.mutLoan_inv)
  | cyclicMutLoan _ hv' => intro _ _; exact .cyclicMutLoan hv'
  | fakeMutLoan hv hv' _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .fakeMutLoan rfl (ih hnone.2 h.fakeMutLoan_inv)
  | shrLoan hv hv' _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .shrLoan rfl (ih hnone.2 h.shrLoan_inv)
  | shrBorrow hv hv' =>
      intro _ h
      subst hv hv'
      exact .shrBorrow rfl (h.shrBorrow_inv.imp id (fun h => hF h))
  | deadShrBorrow _ hv' => intro _ _; exact .deadShrBorrow hv'
  | resBorrow hv hv' =>
      intro _ h
      subst hv hv'
      exact .resBorrow rfl (hF h.resBorrow_inv.1) (hF h.resBorrow_inv.2)
  | activatedResBorrow _ hv' => intro _ _; exact .activatedResBorrow hv'
  | cyclicResBorrow _ hv' => intro _ _; exact .cyclicResBorrow hv'
  | resLoan hv hv' _ _ _ _ _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      obtain ⟨hα, hβ, hc⟩ := h.resLoan_inv
      exact .resLoan rfl (hF hα) (hF hβ) (fun hres => ih hnone.2.2.2.2 (hc hres))
  | activatedResLoan _ hv' => intro _ _; exact .activatedResLoan hv'
  | cyclicResLoan hv hv' =>
      intro _ h
      subst hv hv'
      exact .cyclicResLoan rfl (hF h.cyclicResLoan_inv)
  | box hv hv' _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .box rfl (ih hnone h.box_inv)
  | botNone _ hv' => intro _ _; exact .bot hv'
  | botSome _ hv' => intro _ _; exact .bot hv'
  | tuple hv hv' hlen _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < _ := hlen ▸ hi
      exact ih i hi' (hnone _ (List.getElem_mem hi')) (h.tuple_inv i hi')
  | mutBorrow hv hv' _ _ _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      obtain ⟨hα, hc⟩ := h.mutBorrow_inv
      refine .mutBorrow rfl ?_ (ih hnone.2.2 hc)
      rcases hα with hα | ⟨hnoneα, hαX⟩
      · exact Or.inl (hF hα)
      · exact Or.inr ⟨hnoneα, hX _ hαX hnone.1⟩
  | deadMutBorrow _ hv' => intro _ _; exact .deadMutBorrow hv'
  | cyclicMutBorrow _ hv' => intro _ _; exact .cyclicMutBorrow hv'
  | virtualMutLoan hv hv' =>
      intro _ h
      subst hv hv'
      exact .virtualMutLoan rfl (hF h.virtualMutLoan_inv)
  | adt _ hv' => intro _ _; exact .adtFolded hv'
  | cons hv hv' _ _ hlenυ _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      refine .adt rfl (fun k hk => ?_)
      have hk' : k < _ := hlenυ ▸ hk
      exact ih k hk' (hnone.1 _ (List.getElem_mem hk')) (h.adt_inv k hk')
  | fnPtr _ hv' => intro _ _; exact .fnPtr hv'
  | ifThenElse hv hv' _ _ _ ih =>
      intro hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .ifThenElse rfl (ih hnone h.ifThenElse_inv)

/-- Lifetime ending preserves `valuefrozen` when the frozen lifetimes survive it. -/
private theorem Value.FrozenValue.endLifetimes {Γ Ξ : LftCtx}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    {v v' : Value} (hend : Value.EndLifetimes D Ξ v v') (hnone : v.noLifetimeFor Ξ)
    (h : v.FrozenValue Γ) : v'.FrozenValue Γ :=
  ⟨BCValueAllFrozenDeep.endLifetimes havoid (Value.EndLifetimes.toBC hend hnone) h.1,
    Value.InitsFrozen.endLifetimes subset_rfl (fun _ hx _ => hx) hend hnone h.2.1,
    Finset.subset_empty.mp (h.2.2.1 ▸ hend.hiddenLists_subset),
    Value.FrozenIn.endLifetimes havoid hend h.2.2.2⟩

/-- The coercion of a list of optional lifetimes is the pointwise coercion. -/
private theorem coe_list_ofOpt' (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a as ih =>
      show BC.LftVar.ofOpt a :: (as : List (Option BC.LftVar)) = _
      rw [ih]
      rfl

/-- Valid types are closed outside their layout annotations. -/
private theorem lcvs_of_valid {Γ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) : ∀ τ ∈ τs, τ.LCv [] :=
  fun τ hτ => (h τ hτ).toLCv

private theorem subtypeSequence.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Ξ : LftCtx} {Α : BC.LftSet}
    (hctx : BC.EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) :
    ∀ {τ_f τ'_f : BC.Value} {τs τs' : List BC.Value},
      subtypeSequence D Δ Γ Α τ_f τs →
      BC.Value.WellFormed D Δ.toBC τ_f →
      τ_f.EndLifetimes D Ξ τ'_f →
      List.Forall₂ (BC.Value.EndLifetimes D Ξ) τs τs' →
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
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : (Value.adt T n b αs τs vs ηs τ_h_0?).AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  cases αs with
  | none => exact h.1
  | some αs => exact h.2.2.1

set_option hygiene false in
/-- The weak well-formedness of a sub-value, read from the unfolded `hww`. -/
local macro "ww_close" : tactic => `(tactic| first
  | assumption
  | exact hww
  | exact hww.1
  | exact hww.2.1
  | exact hww.2.2.1
  | exact hww.2.2.2.1)

private theorem Value.noLifetimeFor_read
    {Ξ : LftCtx} {v r : Value}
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
  | @fieldAdt _ _ component T n? cons αs τs values _ _ index _ Q
      hv hlookup hP hinner ih =>
      subst hv
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.noLifetimeFor] at hnone
      have hcomponent :=
        Values.noLifetimeFor_get hnone.1 index hi
      rw [hget] at hcomponent
      exact ih hcomponent

/-! ### The kill-step along a lifetime-ending step -/

private theorem Value.EndLifetimes.adt_left_inv {Ξ : LftCtx} {v' : Value} {T : String}
    {n : Nat} {c : Bool} {a : Option (List (Option Lifetime))} {t : List BC.Value}
    {u : List Value} {ηs : List Lifetime} {p : Option BC.Value}
    (h : (Value.adt T n c a t u ηs p).EndLifetimes D Ξ v') :
    ∃ a₀ t₀ u₀ p₀, v' = .adt T n c a₀ t₀ u₀ ηs p₀ := by
  cases h with
  | adt hs ht =>
      injection hs with hT hn hc ha ht' hu hη hp
      subst ht hT hn hc hη
      exact ⟨_, _, _, _, rfl⟩
  | cons hs ht =>
      injection hs with hT hn hc ha ht' hu hη hp
      subst ht hT hn hc hη
      exact ⟨_, _, _, _, rfl⟩
  | _ => simp only [reduceCtorEq] at *

/-- A metadata ending keeps the hidden lists. -/
private theorem Value.EndLifetimes.hiddenLists_eq {Ξ : LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') : v'.hiddenLists = v.hiddenLists := by
  refine Finset.Subset.antisymm hend.hiddenLists_subset fun η hη => ?_
  obtain ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  obtain ⟨r', hr', hm'⟩ := hend.read_left hr
  obtain ⟨a₀, t₀, u₀, p₀, rfl⟩ := hm'.adt_left_inv
  exact Value.mem_hiddenLists.mpr ⟨Pi, T, n, cons, a₀, t₀, u₀, ηs, p₀, hr', hm⟩

/-- The hidden lists of a value with no lifetime of the ending context are live in it. -/
private theorem Value.noLifetimeFor.hiddenLists_live {Ξ : LftCtx} {v : Value}
    (hnone : v.noLifetimeFor Ξ) : ∀ η ∈ v.hiddenLists, BC.LftLive Ξ.toLftCtx η := by
  intro η hη
  obtain ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  have h := Value.noLifetimeFor_read hnone hr
  simp only [Value.noLifetimeFor] at h
  exact h.2 η hm

/-- `A ⊆ B` on the lifetimes live in `Ξ`. Proof-only. -/
private def LiveSub (Ξ : BC.LftCtx) (A B : Finset Lifetime) : Prop :=
  ∀ z, BC.LftLive Ξ z → z ∈ A → z ∈ B

private theorem LiveSub.refl (Ξ : BC.LftCtx) (A : Finset Lifetime) : LiveSub Ξ A A :=
  fun _ _ hz => hz

private theorem LiveSub.union {Ξ : BC.LftCtx} {A B C E : Finset Lifetime} (h₁ : LiveSub Ξ A B)
    (h₂ : LiveSub Ξ C E) : LiveSub Ξ (A ∪ C) (B ∪ E) := fun z hl hz => by
  rcases Finset.mem_union.mp hz with hz | hz
  · exact Finset.mem_union_left _ (h₁ z hl hz)
  · exact Finset.mem_union_right _ (h₂ z hl hz)

private theorem LiveSub.ofEnd {Ξ : BC.LftCtx} {τ τ' : BC.Value}
    (h : τ.EndLifetimes D Ξ τ') : LiveSub Ξ τ'.lifetimes τ.lifetimes :=
  fun z hl hz => h.mem_lifetimes z hl hz

private theorem LiveSub.foldl {Ξ : BC.LftCtx} {f : Value → Finset Lifetime} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), LiveSub Ξ (f vs'[i]) (f vs[i])) :
    LiveSub Ξ (vs'.foldl (fun acc v => acc ∪ f v) ∅) (vs.foldl (fun acc v => acc ∪ f v) ∅) := by
  intro z hl hz
  rcases (mem_foldl_union f vs' ∅ z).mp hz with hz | ⟨w, hw, hzw⟩
  · exact absurd hz (Finset.notMem_empty z)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact (mem_foldl_union f vs ∅ z).mpr
      (Or.inr ⟨_, List.getElem_mem (hlen ▸ hi), h i (hlen ▸ hi) z hl hzw⟩)

/-- A metadata ending adds no live visible lifetime. -/
private theorem Value.EndLifetimes.visLifetimes_subset {Ξ : LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') : LiveSub Ξ.toLftCtx v'.visLifetimes v.visLifetimes := by
  induction hend with
  | lit hs ht | botNone hs ht _ =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.refl _ _
  | var hs ht _ _ | botSome hs ht _ _ _ =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.refl _ _
  | @mutLoan _ _ vis _ _ _ _ _ _ _ hs ht hf hlen hseq =>
      subst hs ht
      have hl := LiveSub.ofEnd (latestFuture.endLifetimes hf hlen hseq)
      cases vis with
      | true =>
          simp only [Value.visLifetimes]
          exact LiveSub.union (LiveSub.refl _ _) hl
      | false =>
          simp only [Value.visLifetimes]
          exact hl
  | @cyclicMutLoan _ _ vis _ _ _ _ _ _ _ hs ht hf hlen hseq =>
      subst hs ht
      have hl := LiveSub.ofEnd (latestFuture.endLifetimes hf hlen hseq)
      cases vis with
      | true =>
          simp only [Value.visLifetimes]
          exact LiveSub.union (LiveSub.refl _ _) hl
      | false =>
          simp only [Value.visLifetimes]
          exact hl
  | fakeMutLoan hs ht _ ih =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.refl _ _) ih
  | @shrLoan _ _ _ _ vis _ _ hs ht _ ih =>
      subst hs ht
      cases vis with
      | true =>
          simp only [Value.visLifetimes]
          exact LiveSub.union (LiveSub.refl _ _) ih
      | false =>
          simp only [Value.visLifetimes]
          exact ih
  | shrBorrow hs ht _ hτ | deadShrBorrow hs ht _ hτ =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.refl _ _) (LiveSub.ofEnd hτ)
  | @resBorrow _ _ res _ _ _ _ _ _ _ _ _ _ _ _ _ hs ht hp hlen hseq _ hf =>
      subst hs ht
      have hl := LiveSub.ofEnd (latestFuture.endLifetimes hp hlen hseq)
      cases res with
      | true =>
          simp only [Value.visLifetimes]
          exact LiveSub.union (LiveSub.union (LiveSub.union (LiveSub.refl _ _) hl)
            (LiveSub.refl _ _)) (LiveSub.ofEnd hf)
      | false =>
          simp only [Value.visLifetimes]
          exact LiveSub.union (LiveSub.union (LiveSub.refl _ _) (LiveSub.ofEnd hf)) hl
  | activatedResBorrow hs ht hp hf _ ih =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.union (LiveSub.union (LiveSub.union (LiveSub.refl _ _)
        (LiveSub.ofEnd hp)) (LiveSub.refl _ _)) (LiveSub.ofEnd hf)) ih
  | cyclicResBorrow hs ht hp hlen hseq _ hf =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.union (LiveSub.refl _ _) (LiveSub.ofEnd hf))
        (LiveSub.ofEnd (latestFuture.endLifetimes hp hlen hseq))
  | @resLoan _ _ _ _ res vis _ _ _ _ _ _ _ _ _ _ _ hs ht hp _ hf hlen hseq ih =>
      subst hs ht
      have hl := LiveSub.ofEnd (latestFuture.endLifetimes hf hlen hseq)
      cases res with
      | true =>
          simp only [Value.visLifetimes]
          exact LiveSub.union (LiveSub.union (LiveSub.union (LiveSub.union (LiveSub.refl _ _)
            (LiveSub.ofEnd hp)) ih) (LiveSub.refl _ _)) hl
      | false =>
          cases vis with
          | true =>
              simp only [Value.visLifetimes]
              exact LiveSub.union (LiveSub.refl _ _) hl
          | false =>
              simp only [Value.visLifetimes]
              exact hl
  | activatedResLoan hs ht hp _ hf _ ih =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.union (LiveSub.union (LiveSub.union (LiveSub.refl _ _)
        (LiveSub.ofEnd hp)) (LiveSub.refl _ _)) (LiveSub.ofEnd hf)) ih
  | @cyclicResLoan _ _ _ _ vis _ _ _ _ _ _ _ _ hs ht hf hlen hseq _ _ =>
      subst hs ht
      have hl := LiveSub.ofEnd (latestFuture.endLifetimes hf hlen hseq)
      cases vis with
      | true =>
          simp only [Value.visLifetimes]
          exact LiveSub.union (LiveSub.refl _ _) hl
      | false =>
          simp only [Value.visLifetimes]
          exact hl
  | box hs ht _ ih | ifThenElse hs ht _ _ _ ih =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact ih
  | tuple hs ht hlen _ ih =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.foldl hlen ih
  | mutBorrow hs ht _ hp _ ih =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.union (LiveSub.refl _ _) (LiveSub.ofEnd hp)) ih
  | deadMutBorrow hs ht _ hp _ _ | cyclicMutBorrow hs ht _ hp _ _ _ _ =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.refl _ _) (LiveSub.ofEnd hp)
  | virtualMutLoan hs ht _ hf hlen hseq _ =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.union (LiveSub.refl _ _)
        (LiveSub.ofEnd (latestFuture.endLifetimes hf hlen hseq))
  | @adt _ _ T _ _ _ _ _ _ _ _ _ _ hs ht hlenα hαs hlenτ hτ _ _ _ _ =>
      subst hs ht
      simp only [Value.visLifetimes]
      have h := LiveSub.ofEnd (BC.Value.EndLifetimes.adt (T := T) rfl rfl hlenα hαs hlenτ hτ)
      rwa [← coe_list_ofOpt', ← coe_list_ofOpt'] at h
  | cons hs ht _ _ hlenυ _ ih =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.foldl hlenυ ih
  | fnPtr hs ht _ _ hτ _ =>
      subst hs ht
      simp only [Value.visLifetimes]
      exact LiveSub.ofEnd hτ

/-- A metadata ending commutes with a write of related values. -/
private theorem Value.EndLifetimes.write {Ξ : LftCtx} {v v' u u' w : Value} {P : PathElems}
    (hend : v.EndLifetimes D Ξ v') (hu : u.EndLifetimes D Ξ u') (hw : Write v P u w) :
    ∃ w', Write v' P u' w' ∧ w.EndLifetimes D Ξ w' := by
  induction hw generalizing v' with
  | base hP hout =>
      subst hP hout
      exact ⟨u', .base rfl rfl, hu⟩
  | var hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | var hs ht hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .var rfl rfl rfl hw', .var rfl rfl he⟩
      | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | box hs ht hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .derefBox rfl rfl rfl hw', .box rfl rfl he⟩
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | mutBorrow hs ht hp₀ hp hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .derefMutBorrow rfl rfl rfl hw', .mutBorrow rfl rfl hp₀ hp he⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | cyclicMutBorrow hs ht hp₀ hp hc₀ hc hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .cyclicMutBorrow rfl rfl rfl hw',
            .cyclicMutBorrow rfl rfl hp₀ hp hc₀ hc he⟩
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | virtualMutLoan hs ht hi hf hlen hseq =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .virtualMutLoan rfl rfl rfl hw', .virtualMutLoan rfl rfl he hf hlen hseq⟩
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | fakeMutLoan hs ht hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .fakeMutLoan rfl rfl rfl hw', .fakeMutLoan rfl rfl he⟩
      | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | botSome hs ht hi hc =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .bot rfl rfl rfl hw', .botSome rfl rfl he hc⟩
      | botNone hs => cases hs
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | shrLoan hs ht hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .shrLoan rfl rfl rfl hw', .shrLoan rfl rfl he⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | activatedResBorrow hs ht hp hf hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .activatedResBorrow rfl rfl rfl hw', .activatedResBorrow rfl rfl hp hf he⟩
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | resLoan hs ht hp hi hf hlen hseq =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .resLoan rfl rfl rfl hw', .resLoan rfl rfl hp he hf hlen hseq⟩
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | activatedResLoan hs ht hp hc hf hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .activatedResLoan rfl rfl rfl hw', .activatedResLoan rfl rfl hp hc hf he⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | cyclicResLoan hs ht hf hlen hseq hi =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .cyclicResLoan rfl rfl rfl hw', .cyclicResLoan rfl rfl hf hlen hseq he⟩
      | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ _ _ vs i _ _ hv hget hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | @tuple _ _ _ vs' hs ht hlen hcomp =>
          cases hs
          subst ht
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          obtain ⟨w', hw', he⟩ := ih (hcomp i hi) hu
          refine ⟨_, .fieldTuple rfl (List.getElem?_eq_getElem (hlen ▸ hi)) rfl rfl hw',
            .tuple rfl rfl (by simpa using hlen) fun k hk => ?_⟩
          simp only [List.getElem_set]
          split
          · exact he
          · exact hcomp k (by simpa using hk)
      | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ υs _ _ f _ _ hv hget hP hout _ ih =>
      subst hv hP hout
      obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      cases hend with
      | @adt _ _ _ _ _ _ _ _ _ υs' _ _ _ hs ht hlenα hαs hlenτ hτ hlenυ hυ hh =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih (hυ f hf) hu
          refine ⟨_, .fieldAdt rfl (List.getElem?_eq_getElem (hlenυ ▸ hf)) rfl rfl hw',
            .adt rfl rfl hlenα hαs hlenτ hτ (by simpa using hlenυ) (fun k hk => ?_) hh⟩
          simp only [List.getElem_set]
          split
          · exact he
          · exact hυ k (by simpa using hk)
      | @cons _ _ _ _ _ _ _ υs' _ _ hs ht hlenτ hτ hlenυ hυ =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih (hυ f hf) hu
          refine ⟨_, .fieldAdt rfl (List.getElem?_eq_getElem (hlenυ ▸ hf)) rfl rfl hw',
            .cons rfl rfl hlenτ hτ (by simpa using hlenυ) fun k hk => ?_⟩
          simp only [List.getElem_set]
          split
          · exact he
          · exact hυ k (by simpa using hk)
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout _ ih =>
      subst hv hP hout
      cases hend with
      | ifThenElse hs ht hi hi₀ hτ =>
          cases hs
          subst ht
          obtain ⟨w', hw', he⟩ := ih hi hu
          exact ⟨_, .ifThenElse rfl rfl rfl hw', .ifThenElse rfl rfl he hi₀ hτ⟩
      | _ => simp only [reduceCtorEq] at *

/-- `local_vis` along a metadata ending, for hide sets of lifetimes live in the ending
    context. -/
private theorem Value.LocalVis.endLifetimes {Ξ : LftCtx} {v v' : Value} {H : Finset Lifetime}
    (hend : v.EndLifetimes D Ξ v') (hH : ∀ η ∈ H, η ∈ v.hiddenLists → BC.LftLive Ξ.toLftCtx η)
    (h : Value.LocalVis H v) : Value.LocalVis H v' := by
  intro η hη Pi w' T n cons αs? τs υs ηs τ_h_0? hr hm hw' hvis
  obtain ⟨r, hr₀, hre⟩ := hend.read_right hr
  obtain ⟨a₀, t₀, u₀, p₀, rfl⟩ := hre.adt_right_inv
  obtain ⟨w, hw⟩ := read_write_exists hr₀ (.tuple [])
  obtain ⟨w'', hw'', he⟩ := hend.write (.tuple rfl rfl rfl fun i hi => by simp at hi) hw
  have hw'eq := Write.det hw' hw''
  subst hw'eq
  have hlive := hH η hη (Value.mem_hiddenLists.mpr ⟨Pi, T, n, cons, a₀, t₀, u₀, ηs, p₀, hr₀, hm⟩)
  exact h η hη Pi w T n cons a₀ t₀ u₀ ηs p₀ hr₀ hm hw (he.visLifetimes_subset η hlive hvis)

/-- The plain view of an ending is below the erasure of the ended lifetimes of the plain
    view, in any context in which the erased lifetimes are dead. -/
private theorem Value.EndLifetimes.toBC_subtype_erase (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γ : BC.LftCtx} {Z : Finset Lifetime} (hZΓ : ∀ z ∈ Z, ¬ BC.LftLive Γ z)
    {v v' : Value} (hend : v.EndLifetimes D Ξ v')
    (hw : v.BCWellFormed D Δ)
    (hZ : ∀ x ∈ v.allLifetimes, x ∈ Z ↔ ¬ BC.LftLive Ξ.toLftCtx x) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC Γ Α v'.toBC (v.toBC.mapOptLifetimes (BC.eraseLft Z)) := by
  have hwv : v.toBC.WellFormedV D Δ.toBC := ⟨hw.toBC_closed, hw.toBC⟩
  obtain ⟨τ'', hτ''⟩ := BC.Value.exists_endLifetimes hD Ξ.toLftCtx v.toBC hwv.toWF
  have h₁ := (hend.toBCSubtypeIn hD (fun x hx hn => hZΓ x ((hZ x hx).mpr hn)) hw.toBC hwv.closed hτ'').mono_alpha
    (Finset.empty_subset Α)
  exact .transRule h₁ (hτ''.subtype_erase hD hwv
    (fun x hx => hZ x (Value.toBC_allLifetimes_subset v hx)) .regular Γ Α).1

/-- A ghost type of an ended ghost holder, with the ended current `τ''`: the erased ghost
    type of the source holder stays compatible with it. -/
private theorem compat_ended_ghost (hD : D.WellFormed) {Δ : TyVarCtx} {Ξ : LftCtx}
    {Z : Finset Lifetime} {τ τ'' τ' : BC.Value} (hend : τ.EndLifetimes D Ξ.toLftCtx τ'')
    (hw : τ.WellFormedV D Δ.toBC) (hw' : τ'.WellFormedV D Δ.toBC) (hc : BC.Compat D τ τ')
    (hZ : ∀ x ∈ τ.allLifetimes, x ∈ Z ↔ ¬ BC.LftLive Ξ.toLftCtx x) :
    BC.Compat D τ'' (τ'.mapOptLifetimes (BC.eraseLft Z)) := by
  have hwe := BC.Value.WellFormedV.erase (Z := Z) hD hw
  exact ((hend.layoutEquivalent_erase hD hw hZ).compatV hD
    ((hend.wellFormedL_iff hD hw.closed).mp hw.toL) hwe).trans (BC.Compat.erase hD hc hw hw')

/-- **Ghost views along a lifetime-ending step**: an ending of a value has a ghost view below
    the erasure of the ended lifetimes of any ghost view of the value, in any context in
    which the erased lifetimes are dead. -/
private theorem GhostView.endLifetimes (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γ : BC.LftCtx} {Z : Finset Lifetime} (hZΓ : ∀ z ∈ Z, ¬ BC.LftLive Γ z) {v : Value} {κ : BC.Value}
    (hg : GhostView D v κ) :
    ∀ {v' : Value}, v.EndLifetimes D Ξ v' → v.BCWellFormed D Δ → κ.WellFormedV D Δ.toBC →
      (∀ x ∈ v.allLifetimes, x ∈ Z ↔ ¬ BC.LftLive Ξ.toLftCtx x) →
      ∃ κ', GhostView D v' κ' ∧
        ∀ Α, BC.Subtype D Δ.toBC Γ Α κ' (κ.mapOptLifetimes (BC.eraseLft Z)) := by
  induction hg with
  | refl ht =>
      intro v' hend hw _ hZ
      subst ht
      exact ⟨_, .refl rfl, hend.toBC_subtype_erase hD hZΓ hw hZ⟩
  | box hs ht _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | box hs' ht' hi =>
          cases hs'
          subst ht'
          have hc := hwκ.closed
          obtain ⟨κ', hg', hsub⟩ := ih hi (by simpa only [Value.BCWellFormed] using hw)
            (BC.Value.WellFormedL.toV (BC.Value.WellFormedL.box_iff.mp hwκ.toL) (by lcv_close))
            fun x hx => hZ x (by simpa [Value.allLifetimes] using hx)
          exact ⟨_, .box rfl rfl hg', fun Α => by
            simp only [BC.Value.mapOptLifetimes]
            exact .box rfl rfl (hsub Α)⟩
      | _ => simp only [reduceCtorEq] at *
  | @deadMutBorrow _ _ α τ_p_0 τ_p τ_c_0 τ_c τ'_c hs ht hc =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | deadMutBorrow hs' ht' _ hp _ hcc =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.mutBorrow_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hwp := hw.2.1.toV
          have hwc := hw.2.2.1.toV
          have hwc' := BC.Value.WellFormedL.toV hlκ.2.2 (by lcv_close)
          refine ⟨_, .deadMutBorrow rfl rfl (compat_ended_ghost hD hcc hwc hwc' hc
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])), fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes, BC.LftVar.mapFree_bind_free]
          exact .mutBorrow rfl rfl (BC.LftLe.erase_le _ _ _)
            (hp.subtype_erase hD hwp (fun x hx => hZ x (by simp [Value.allLifetimes, hx]))
              .regular Γ ∅).2 (.refl rfl)
      | _ => simp only [reduceCtorEq] at *
  | @cyclicMutBorrow _ _ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c τ'_c v_c hs ht hc =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | cyclicMutBorrow hs' ht' _ hp _ hcc _ =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.mutBorrow_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hwp := hw.2.1.toV
          have hwc := hw.2.2.1.toV
          have hwc' := BC.Value.WellFormedL.toV hlκ.2.2 (by lcv_close)
          refine ⟨_, .cyclicMutBorrow rfl rfl (compat_ended_ghost hD hcc hwc hwc' hc
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])), fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes, BC.LftVar.mapFree_bind_free]
          exact .mutBorrow rfl rfl (BC.LftLe.erase_le _ _ _)
            (hp.subtype_erase hD hwp (fun x hx => hZ x (by simp [Value.allLifetimes, hx]))
              .regular Γ ∅).2 (.refl rfl)
      | _ => simp only [reduceCtorEq] at *
  | @activatedResLoan _ _ α β τ_p τ_c τ'_c τ_f v_l hs ht hc =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | activatedResLoan hs' ht' hp hcc hf _ =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.resLoan_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hlv : BC.Value.WellFormedLayout D Δ.toBC
              (BC.Value.resLoan (do let a ← α; pure (BC.LftVar.free a)) τ_p τ_c
                (do let a ← β; pure (BC.LftVar.free a)) τ_f) := by
            simpa only [Value.toBC] using hw.1
          have hcv := hlv.closed _
          have hlv' := BC.Value.WellFormedL.resLoan_iff.mp hlv.toL
          have hwp := BC.Value.WellFormedL.toV hlv'.2.2.1 (by lcv_close)
          have hwc := BC.Value.WellFormedL.toV hlv'.2.2.2.1 (by lcv_close)
          have hwf := BC.Value.WellFormedL.toV hlv'.2.2.2.2 (by lcv_close)
          have hwc' := BC.Value.WellFormedL.toV hlκ.2.2.2.1 (by lcv_close)
          refine ⟨_, .activatedResLoan rfl rfl (compat_ended_ghost hD hcc hwc hwc' hc
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])), fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes, BC.LftVar.mapFree_bind_free]
          exact .resLoan rfl rfl (BC.LftLe.erase_le _ _ _) (BC.LftLe.le_erase hZΓ _)
            (hp.subtype_erase hD hwp (fun x hx => hZ x (by simp [Value.allLifetimes, hx]))
              .regular Γ ∅).2 (.refl rfl)
            (hf.subtype_erase hD hwf (fun x hx => hZ x (by simp [Value.allLifetimes, hx]))
              .regular Γ Α).1
      | _ => simp only [reduceCtorEq] at *
  | @ifThenElseTrue _ _ s c τ_i_0 τ τ' τ_v hs ht _ hc ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | ifThenElse hs' ht' hi _ hτ =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.ifThenElse_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hwτ := hw.2.1.toV
          have hwτ' := BC.Value.WellFormedL.toV hlκ.2.2 (by lcv_close)
          obtain ⟨κ', hg', hsub⟩ := ih hi hw.1
            (BC.Value.WellFormedL.toV hlκ.2.1 (by lcv_close))
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])
          refine ⟨_, .ifThenElseTrue rfl rfl hg' (compat_ended_ghost hD hτ hwτ hwτ' hc
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])), fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes]
          exact .ifThenElse rfl rfl (hsub Α) (.refl rfl)
      | _ => simp only [reduceCtorEq] at *
  | @ifThenElseFalse _ _ s c τ_i_0 τ τ' τ_v hs ht _ hc ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | ifThenElse hs' ht' hi _ hτ =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.ifThenElse_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hwτ := hw.2.1.toV
          have hwτ' := BC.Value.WellFormedL.toV hlκ.2.1 (by lcv_close)
          obtain ⟨κ', hg', hsub⟩ := ih hi hw.1
            (BC.Value.WellFormedL.toV hlκ.2.2 (by lcv_close))
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])
          refine ⟨_, .ifThenElseFalse rfl rfl hg' (compat_ended_ghost hD hτ hwτ hwτ' hc
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])), fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes]
          exact .ifThenElse rfl rfl (.refl rfl) (hsub Α)
      | _ => simp only [reduceCtorEq] at *
  | @mutBorrow _ _ ℓ α₀ α τ_p_0 τ_p τ_c v_c hs ht _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | mutBorrow hs' ht' _ hp hi =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.mutBorrow_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hwp := hw.2.1.toV
          obtain ⟨κ', hg', hsub⟩ := ih hi hw.2.2
            (BC.Value.WellFormedL.toV hlκ.2.2 (by lcv_close))
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])
          refine ⟨_, .mutBorrow rfl rfl hg', fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes, BC.LftVar.mapFree_bind_free]
          exact .mutBorrow rfl rfl (BC.LftLe.erase_le _ _ _)
            (hp.subtype_erase hD hwp (fun x hx => hZ x (by simp [Value.allLifetimes, hx]))
              .regular Γ ∅).2 (hsub _)
      | _ => simp only [reduceCtorEq] at *
  | @resLoan _ _ ℓ α₀ β₀ α β vis τ_p τ_c τ_f τs v_c hs ht _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | resLoan hs' ht' hp hi hf hlen hseq =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.resLoan_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hwp := hw.2.2.2.2.1.toV
          have hwl := (wfLatest hw.2.2.2.2.2.1 hw.2.2.2.2.2.2).toV
          obtain ⟨κ', hg', hsub⟩ := ih hi hw.2.1
            (BC.Value.WellFormedL.toV hlκ.2.2.2.1 (by lcv_close))
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])
          have hZl : ∀ x ∈ (latestFuture τ_f τs).allLifetimes,
              x ∈ Z ↔ ¬ BC.LftLive Ξ.toLftCtx x := fun x hx => hZ x (by
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
            · rw [he] at hx
              simp [Value.allLifetimes, hx]
            · simp only [Value.allLifetimes, Finset.mem_union, mem_foldl_union,
                Finset.notMem_empty, false_or]
              exact Or.inr ⟨_, hm, hx⟩)
          refine ⟨_, .resLoan rfl rfl hg', fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes, BC.LftVar.mapFree_bind_free]
          exact .resLoan rfl rfl (BC.LftLe.erase_le _ _ _) (BC.LftLe.le_erase hZΓ _)
            (hp.subtype_erase hD hwp (fun x hx => hZ x (by simp [Value.allLifetimes, hx]))
              .regular Γ ∅).2 (hsub _)
            ((latestFuture.endLifetimes hf hlen hseq).subtype_erase hD hwl hZl .regular Γ Α).1
      | _ => simp only [reduceCtorEq] at *
  | @fakeMutLoan _ _ α c τ hs ht _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | fakeMutLoan hs' ht' hi =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          obtain ⟨κ', hg', hsub⟩ := ih hi (by simpa only [Value.BCWellFormed] using hw)
            (BC.Value.WellFormedL.toV (BC.Value.WellFormedL.mutLoan_iff.mp hwκ.toL)
              (by lcv_close))
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])
          refine ⟨_, .fakeMutLoan rfl rfl hg', fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes, BC.LftVar.mapFree_bind_free]
          exact .mutLoan rfl rfl (BC.LftLe.le_erase hZΓ _) (hsub Α)
      | _ => simp only [reduceCtorEq] at *
  | @shrLoan _ _ ℓ α c τ hs ht _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | shrLoan hs' ht' hi =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          obtain ⟨κ', hg', hsub⟩ := ih hi (by simpa only [Value.BCWellFormed] using hw)
            (BC.Value.WellFormedL.toV (BC.Value.WellFormedL.shrLoan_iff.mp hwκ.toL)
              (by lcv_close))
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])
          refine ⟨_, .shrLoan rfl rfl hg', fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes, BC.LftVar.mapFree_bind_free]
          exact .shrLoan rfl rfl (BC.LftLe.le_erase hZΓ _) (hsub _)
      | _ => simp only [reduceCtorEq] at *
  | @shrLoanHidden _ _ ℓ α c τ hs ht _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | shrLoan hs' ht' hi =>
          cases hs'
          subst ht'
          obtain ⟨κ', hg', hsub⟩ := ih hi (by simpa only [Value.BCWellFormed] using hw) hwκ
            fun x hx => hZ x (by simp [Value.allLifetimes, hx])
          exact ⟨_, .shrLoanHidden rfl rfl hg', hsub⟩
      | _ => simp only [reduceCtorEq] at *
  | @tuple _ _ vs τs hs ht hlen _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | @tuple _ _ _ vs' hs' ht' hlen' hcomp =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.tuple_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hpt : ∀ i, i < vs'.length → ∃ κ', ∀ hi : i < vs.length, ∀ hi' : i < vs'.length,
              GhostView D vs'[i] κ' ∧ ∀ Α, BC.Subtype D Δ.toBC Γ Α κ'
                ((τs[i]'(hlen ▸ hi)).mapOptLifetimes (BC.eraseLft Z)) := by
            intro i hi'
            have hi : i < vs.length := hlen' ▸ hi'
            obtain ⟨κ', hg', hsub⟩ := ih i hi (hcomp i hi) (Values.BCWellFormed.get hw i hi)
              ((hlκ _ (List.getElem_mem (hlen ▸ hi))).toV (by lcv_close))
              fun x hx => hZ x (by
                simp only [Value.allLifetimes, mem_foldl_union, Finset.notMem_empty, false_or]
                exact ⟨_, List.getElem_mem hi, hx⟩)
            exact ⟨κ', fun _ _ => ⟨hg', hsub⟩⟩
          obtain ⟨κs', hlenκ, hκs'⟩ := BC.List.exists_of_forall_lt hpt
          refine ⟨.tuple κs', .tuple rfl rfl (by omega) fun i hi =>
            (hκs' i (by omega) (by omega) hi).1, fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes]
          refine .tuple rfl rfl (by simp; omega) fun i hi => ?_
          simpa only [List.getElem_map] using (hκs' i hi (by omega) (by omega)).2 Α
      | _ => simp only [reduceCtorEq] at *
  | @adt _ _ T k αs? τs υs ηs τ_h_0? κs hs ht hlen _ ih =>
      intro v' hend hw hwκ hZ
      subst hs ht
      cases hend with
      | @cons _ _ _ _ _ ρs _ υs' _ _ hs' ht' hlenτ hcτ hlenυ hυ =>
          cases hs'
          subst ht'
          have hcκ := hwκ.closed
          have hlκ := BC.Value.WellFormedL.cons_iff.mp hwκ.toL
          simp only [Value.BCWellFormed] at hw
          have hpt : ∀ i, i < υs'.length → ∃ κ', ∀ hi : i < υs.length,
              GhostView D υs'[i] κ' ∧ ∀ Α, BC.Subtype D Δ.toBC Γ Α κ'
                ((κs[i]'(hlen ▸ hi)).mapOptLifetimes (BC.eraseLft Z)) := by
            intro i hi'
            have hi : i < υs.length := hlenυ ▸ hi'
            obtain ⟨κ', hg', hsub⟩ := ih i hi (hυ i hi) (Values.BCWellFormed.get hw.2.2.1 i hi)
              ((hlκ.2.2 _ (List.getElem_mem (hlen ▸ hi))).toV (by lcv_close))
              fun x hx => hZ x (by
                simp only [Value.allLifetimes, Finset.mem_union, mem_foldl_union,
                  Finset.notMem_empty, false_or]
                exact Or.inl (Or.inl (Or.inr ⟨_, List.getElem_mem hi, hx⟩)))
            exact ⟨κ', fun _ => ⟨hg', hsub⟩⟩
          obtain ⟨κs', hlenκ, hκs'⟩ := BC.List.exists_of_forall_lt hpt
          refine ⟨.cons T k ρs κs', .adt rfl rfl (by omega) fun i hi =>
            (hκs' i (by omega) (by omega)).1, fun Α => ?_⟩
          simp only [BC.Value.mapOptLifetimes]
          refine .cons rfl rfl (by simpa using hlenτ.symm) (fun j hj => ?_) (by simp; omega)
            fun i hi => ?_
          · have hj' : j < τs.length := by omega
            simpa only [List.getElem_map] using (hcτ j hj').symm.trans
              (BC.Compat.self_erase hD ((hlκ.1 _ (List.getElem_mem hj')).toV (by lcv_close)))
          · simpa only [List.getElem_map] using (hκs' i hi (by omega)).2 Α
      | adt hs' => cases hs'
      | _ => simp only [reduceCtorEq] at *

/-- A context with the live lifetimes of the ending context ends like it. -/
private theorem BC.EndCtx.of_live_iff {Γ Ξ : LftCtx}
    (hlive : ∀ x, BC.LftLive Γ.toLftCtx x ↔ BC.LftLive Ξ.toLftCtx x) : BC.EndCtx Γ Γ Ξ := by
  have hd : ∀ α, BC.LftDead Γ.toLftCtx α ↔ BC.LftDead Ξ.toLftCtx α := by
    intro α
    cases α with
    | none => exact ⟨fun _ => .empty, fun _ => .empty⟩
    | some a =>
        rw [BC.LftDead.some_iff, BC.LftDead.some_iff]
        exact not_congr (hlive a)
  refine ⟨fun {α β} h => ?_, fun {α} h => ?_⟩
  · by_cases ha : BC.LftDead Ξ.toLftCtx α
    · rw [BC.LftCtx.endLft, if_pos ha]
      exact .deadLe .empty
    · by_cases hb : BC.LftDead Ξ.toLftCtx β
      · exact absurd ((hd α).mp (BC.LftDead.leDead ((hd β).mpr hb) h)) ha
      · rw [BC.LftCtx.endLft, if_neg ha, BC.LftCtx.endLft, if_neg hb]
        exact h
  · rw [BC.LftCtx.endLft, if_pos ((hd α).mp h)]
    exact .empty

/-- Constraints `{β^? ≤ η | η ∈ S}` with `S` live keep the live lifetimes. -/
private theorem LftCtx.live_extendC_leSet_iff {Γ : LftCtx} {β : Option Lifetime}
    {S : Finset Lifetime} (hS : S ⊆ Γ.toLftCtx.live) (x : Lifetime) :
    BC.LftLive (Γ.extendC (LftOptConstraint.leSet β S)).toLftCtx x ↔
      BC.LftLive Γ.toLftCtx x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change x ∈ (Γ.extendC (LftOptConstraint.leSet β S)).toLftCtx.live at h
    rw [LftCtx.toLftCtx_extendC] at h
    exact (by simpa using BC.LftCtx.mem_extend_live h : x ∈ Γ.toLftCtx.live)
  · change x ∈ (Γ.extendC (LftOptConstraint.leSet β S)).toLftCtx.live
    rw [LftCtx.toLftCtx_extendC]
    refine BC.LftCtx.mem_extend_live_of_longer (fun c hc => ?_) (Or.inl h)
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hc
    exact ⟨η, rfl, Or.inl (hS (Finset.mem_toList.mp hη))⟩

open Classical in
/-- **The kill-step along a lifetime-ending step**, in a context with the live lifetimes of
    the ending context: the fresh set is re-chosen away from the ended content and promise,
    keeping the content binders. The plain prefix goes through the erasure of the ended
    lifetimes of the ghost view (`GhostView.endLifetimes`), the extended step through the
    erasure lemma `LLBCA.ExtSubtype.eraseDead` and the right layout absorption
    `LLBCA.ExtSubtype.layoutEx`. -/
private theorem KillStep.endLifetimes (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Ξ : LftCtx}
    (hlive : ∀ x, BC.LftLive Γ.toLftCtx x ↔ BC.LftLive Ξ.toLftCtx x)
    {β : Option Lifetime} {v_c v'_c : Value} {τ_p τ'_p : BC.Value} {H V : Finset Lifetime}
    (hend : v_c.EndLifetimes D Ξ v'_c) (hp : τ_p.EndLifetimes D Ξ.toLftCtx τ'_p)
    (hnone : v_c.noLifetimeFor Ξ) (hw : v_c.BCWellFormed D Δ)
    (hwp : τ_p.WellFormedV D Δ.toBC) (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c)
    (hk : KillStep D Δ Γ β v_c τ_p H V) :
    ∃ H' V', H' \ V' = H \ V ∧ KillStep D Δ Γ β v'_c τ'_p H' V' := by
  have hlists : ∀ η ∈ v_c.hiddenLists, η ∈ Γ.toLftCtx.live :=
    fun η hη => (hlive η).mpr (hnone.hiddenLists_live η hη)
  have hL := hend.hiddenLists_eq
  obtain ⟨V', H', hV'S, hHV, hk'⟩ :=
    hk.rechoose hlists hnl (v'_c.allLifetimes ∪ τ'_p.allLifetimes)
  have hβH := KillStep.ne_of_mem_H (fun h => hnl (hHV ▸ h)) hk'
  obtain ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩ := hk'
  refine ⟨H', V', hHV, ?_⟩
  have hfr : ∀ w ∈ V', w ∉ Γ.toLftCtx.lifetimes ∧ w ∉ v_c.allLifetimes ∧
      w ∉ τ_p.allLifetimes ∧ β ≠ some w ∧ w ∉ v'_c.allLifetimes ∧
      w ∉ τ'_p.allLifetimes := fun w hw => by
    have hn : w ∉ Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet β := fun hm => by
      have : w ∈ V' ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
          optionalLifetimeSet β) := Finset.mem_inter.mpr ⟨hw, hm⟩
      rw [hV] at this
      exact Finset.notMem_empty w this
    have hn' : w ∉ v'_c.allLifetimes ∪ τ'_p.allLifetimes := fun hm => by
      have : w ∈ V' ∩ (v'_c.allLifetimes ∪ τ'_p.allLifetimes) := Finset.mem_inter.mpr ⟨hw, hm⟩
      rw [hV'S] at this
      exact Finset.notMem_empty w this
    simp only [Finset.mem_union, not_or, mem_optionalLifetimeSet] at hn hn'
    exact ⟨hn.1.1.1, hn.1.1.2, hn.1.2, fun h => hn.2 h, hn'.1, hn'.2⟩
  have hKlive : ∀ z, BC.LftLive
      (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').kill β).toLftCtx z →
      z ∈ Γ.toLftCtx.live ∨ z ∈ V' := by
    intro z hz
    rw [LftCtx.toLftCtx_kill] at hz
    have hz' : z ∈ ((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').toLftCtx.live := by
      cases β with
      | none => exact hz
      | some b => exact (Finset.mem_filter.mp hz).1
    exact Finset.mem_union.mp hz'
  have hU := LftCtx.killStepCtx_unconstrained_of_ne (W := V') (β := β) hlists
    fun w hw => ⟨(hfr w hw).1, (hfr w hw).2.2.2.1⟩
  have hHU : ∀ x ∈ H', ((((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').toLftCtx).kill
      β).Unconstrained x := fun x hx => hU x (hHl hx) (hβH x hx)
  let Z : Finset Lifetime :=
    (κ_c.allLifetimes ∪ τ_c.allLifetimes ∪ τ_p.allLifetimes ∪ v_c.allLifetimes).filter
      fun x => ¬ BC.LftLive Ξ.toLftCtx x ∧ x ∉ V'
  have hZK : ∀ z ∈ Z, ¬ BC.LftLive
      (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').kill β).toLftCtx z := by
    intro z hz hl
    have hz' := (Finset.mem_filter.mp hz).2
    rcases hKlive z hl with h | h
    · exact hz'.1 ((hlive z).mp h)
    · exact hz'.2 h
  have hZv : ∀ x ∈ v_c.allLifetimes, x ∈ Z ↔ ¬ BC.LftLive Ξ.toLftCtx x := fun x hx =>
    ⟨fun h => (Finset.mem_filter.mp h).2.1, fun h => Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ hx, h, fun hV => (hfr x hV).2.1 hx⟩⟩
  have hZp : ∀ x ∈ τ_p.allLifetimes, x ∈ Z ↔ ¬ BC.LftLive Ξ.toLftCtx x := fun x hx =>
    ⟨fun h => (Finset.mem_filter.mp h).2.1, fun h => Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx), h,
        fun hV => (hfr x hV).2.2.1 hx⟩⟩
  have hwc : τ_c.WellFormedV D Δ.toBC := hsub.wellFormedV_bwd hD hwp
  have hwκ : κ_c.WellFormedV D Δ.toBC :=
    ⟨(hpre.closed_iff hD).mpr hwc.closed, (hpre.wellFormedL_iff hD).mpr hwc.toL⟩
  have hok : BC.EraseOk Z (BC.ExtLftCtx.mk
      (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').kill β).toLftCtx H' ∅ ∅) := by
    refine ⟨hZK, fun z hz hm => ?_, fun x hx _ => ?_, fun x hx => ?_⟩
    · simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.exists, Finset.union_empty] at hm
      have hz' := (Finset.mem_filter.mp hz).2
      rcases Finset.mem_union.mp (hHl hm) with h | h
      · exact hz'.1 (hnone.hiddenLists_live z h)
      · exact hz'.2 h
    · simp only [BC.ExtLftCtx.exists, Finset.union_empty] at hx
      rw [← LftCtx.toLftCtx_kill] at hHU
      exact hHU x hx
    · simp only [BC.ExtLftCtx.exists, Finset.union_empty] at hx
      have hl := (hHU x hx).1
      rw [← LftCtx.toLftCtx_kill] at hl
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  have htidy : BC.ExtLftCtx.Tidy (BC.ExtLftCtx.mk
      (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').kill β).toLftCtx H' ∅ ∅) :=
    ⟨hok.lft, fun _ _ hx => absurd hx (Finset.notMem_empty _),
      fun _ _ hx => absurd hx (Finset.notMem_empty _)⟩
  have he := hsub.eraseDead hD hok hwc hwp (BC.EraseAlpha.empty ∅)
  have hwp' : τ'_p.WellFormedV D Δ.toBC :=
    ⟨hp.closed hD hwp.closed, (hp.wellFormedL_iff hD hwp.closed).mp hwp.toL⟩
  obtain ⟨τ'', hτ'', -, hext⟩ := (he.layoutEx hD).1
    (hp.layoutEquivalent_erase hD hwp hZp).symm htidy
    (BC.Value.WellFormedV.erase (Z := Z) hD hwp) hwp'
  have hwτ'' : τ''.WellFormedV D Δ.toBC := hext.wellFormedV_bwd hD hwp'
  have hwec := BC.Value.WellFormedV.erase (Z := Z) hD hwc
  obtain ⟨κ', hg', hκ'⟩ := GhostView.endLifetimes hD hZK hgv hend hw hwκ hZv
  have hpre' := BC.Subtype.eraseDead hD hpre hZK hwκ hwc (BC.EraseAlpha.empty ∅)
  have h₃ := (hτ''.subtypeRecCS hD .regular Δ.toBC
    (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V').kill β).toLftCtx ∅ hwec.closed hwτ''.closed hwec.toL
    hwτ''.toL).1
  refine ⟨?_, hL ▸ hHl, hloc.endLifetimes hend fun η _ hη => hnone.hiddenLists_live η hη,
    κ', τ'', hg', ?_, ?_⟩
  · refine Finset.subset_empty.mp fun x hx => ?_
    obtain ⟨hxV, hx⟩ := Finset.mem_inter.mp hx
    have := hfr x hxV
    simp only [Finset.mem_union, mem_optionalLifetimeSet] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact absurd hx this.1
    · exact absurd hx this.2.2.2.2.1
    · exact absurd hx this.2.2.2.2.2
    · exact absurd hx this.2.2.2.1
  · rw [hL]
    exact BC.Subtype.trans (BC.Subtype.trans (hκ' ∅) hpre') h₃
  · rw [hL]
    exact hext

/-- **Structural transport of LLBCα forgettability across a lifetime-ending
    step.**

    `Forgettable.endLifetimesTerminal` routes through `toBC` and therefore ends
    in `Forgettable.of_toBC`, which demands the *target* value's
    well-formedness **at the forgettability index**. That couples two indices
    which `Value.WellFormed`'s `.var` clause deliberately keeps apart: the
    clause states forgettability at the fixed index `∅` while the payload's
    well-formedness sits at the ambient `Α`. Decoupling the two indices inside
    `transportForgettableBackward_of_listsFree` is unsound — `Subtype-SharedLoan-Subsumed`
    refutes it — so the transport has to be **structural**: this proof descends
    the value itself and never converts, so it needs no well-formedness of the
    target at all. -/
private theorem Forgettable.endLifetimesStructural {Δ : TyVarCtx}
    {Γ Ξ : LftCtx} {Γv : BC.LftCtx}
    (hD : D.WellFormed)
    (hlive : ∀ x, BC.LftLive Γ.toLftCtx x ↔ BC.LftLive Ξ.toLftCtx x) :
    ∀ {v v' : Value},
      v.EndLifetimes D Ξ v' →
      ∀ {Α : BC.LftSet} {inside : Bool},
        Forgettable D Δ Γ Α inside v →
        v.noLifetimeFor Ξ →
        v.BCWellFormed D Δ → v.WeakWellFormed D Δ → v.AllValidLifetimes Γv →
        (∀ β ∈ Α, BC.LftCtx.endLft Ξ β = β) →
        Forgettable D Δ Γ Α inside v' := by
  intro v v' hend
  have hΑempty : ∀ β ∈ (∅ : BC.LftSet), BC.LftCtx.endLft Ξ β = β :=
    fun _ hβ => absurd hβ (by simp)
  have hctx : BC.EndCtx Γ Γ Ξ := BC.EndCtx.of_live_iff hlive
  induction hend generalizing Γ with
  | ifThenElse hs ht hi hi₀ ho ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv hfi =>
          cases hv
          exact .ifThenElse rfl (ih hlive hctx hfi hnone hwf.1 (by ww_close) hvv.1 hΑ)
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | @resLoan source target current current' res vis ℓ α₀ β₀ α β p p' f f' ts ts'
      hs ht hp hc hf hn hseq ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | resLoan hv hnl hV hHl hloc hgv hpre hsub hfi hbc =>
          cases hv
          have hwp : p.WellFormedV D Δ.toBC := hwf.2.2.2.2.1.toV
          obtain ⟨H', V', hHV, hk'⟩ := KillStep.endLifetimes hD hlive hc hp hnone.2.2.2.2
            hwf.2.1 hwp hnl (KillStep.intro hV hHl hloc hgv hpre hsub)
          have hL := hc.hiddenLists_eq
          have key : ∀ {H V : Finset Lifetime}, H ⊆ current.hiddenLists ∪ V → ∀ x,
              BC.LftLive (Γ.extendC (LftOptConstraint.leSet α (H \ V))).toLftCtx x ↔
                BC.LftLive Ξ.toLftCtx x := fun {H V} hHl x => by
            refine (LftCtx.live_extendC_leSet_iff (fun η hη => ?_) x).trans (hlive x)
            obtain ⟨hηH, hηV⟩ := Finset.mem_sdiff.mp hη
            rcases Finset.mem_union.mp (hHl hηH) with h | h
            · exact (hlive η).mpr (hnone.2.2.2.2.hiddenLists_live η h)
            · exact absurd h hηV
          have hlive' := key hHl
          have hΑ' : ∀ γ ∈ BC.LftSet.filterLe Γ α Α, BC.LftCtx.endLft Ξ γ = γ := fun γ hγ => by
            apply BC.LftCtx.endLft_eq_self
            have hv := (BC.LftSet.mem_filterLe.mp hγ).1.valid
            cases γ with
            | none => trivial
            | some a => exact (hlive a).mp hv
          refine Forgettable.resLoan_of_killStep (fun hne a ha => hL ▸ hnl (hHV ▸ hne) a ha) hk' ?_
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid (α := β) hnone.2.2.2.1
                (latestFuture.endLifetimes hf hn hseq)))
          · rw [hHV]
            exact ih hlive' (BC.EndCtx.of_live_iff hlive') hfi hnone.2.2.2.2 hwf.2.1 (by ww_close)
              hvv.2.2.2.2.1 hΑ'
          · exact BC.Value.WellFormed.mutLoan_iff.mpr
              ⟨wfLatest hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2, by simp [BC.LftVar.ClosedIn]⟩
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | resBorrow hs ht hp hn hseq hf₀ hf =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | resBorrow hv hbc =>
          cases hv
          have hlw := BC.Value.WellFormedL.latestFuture hwf.2.1.toL (fun t ht => (hwf.2.2.2 t ht).toL)
          have hwhole := hwf.1.toL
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
          exact BC.Value.WellFormed.mutBorrow_iff.mpr
            ⟨hcomp, hwf.2.2.1, wfLatest hwf.2.1 hwf.2.2.2, by simp [BC.LftVar.ClosedIn]⟩
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | cyclicResLoan hs ht hf hn hseq hc ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | cyclicResLoan hv hbc =>
          cases hv
          have hlw := BC.Value.WellFormedL.latestFuture hwf.2.2.1.toL (fun t ht => (hwf.2.2.2 t ht).toL)
          exact .cyclicResLoan rfl (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (BC.Value.WellFormed.mutLoan_iff.mpr
              ⟨wfLatest hwf.2.2.1 hwf.2.2.2, by simp [BC.LftVar.ClosedIn]⟩)
            (.mutLoan_valid (α := some _) hnone.2.1 (latestFuture.endLifetimes hf hn hseq)))
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | cyclicResBorrow hs ht hp hn hseq hf₀ hf =>
      intro Α inside hforget hnone hwf hww hvv hΑ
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
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | activatedResLoan hs ht hp hc hf hi ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | activatedResLoan hv hbc hfi =>
          cases hv
          refine .activatedResLoan rfl ?_ (ih hlive hctx hfi hnone.2.2 hwf.2 (by ww_close) hvv.2.2.1 hΑ)
          obtain ⟨-, -, -, -, hwf_f, -, hcl⟩ := BC.Value.WellFormed.resLoan_iff.mp hww.1
          exact Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc
            (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hwf_f, hcl⟩)
            (BC.Value.EndLifetimes.mutLoan_valid hnone.2.1 hf)
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | activatedResBorrow hs ht hp hf hi ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv hbc hfi =>
          cases hv
          refine .activatedResBorrow rfl ?_ (ih hlive hctx hfi hnone.2.2 hwf.2 (by ww_close) hvv.2.2.1 hΑ)
          exact Forgettable.endLifetimesCtx_alphaRecL hD hctx hΑ hbc
            (by simpa only [Value.toBC] using hwf.1)
            (.resBorrow rfl rfl (BC.endLifetime_eq_self' hnone.1).symm
              (BC.endLifetime_eq_self' hnone.2.1).symm hp hf)
      | var hv | lit hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | box hv | adt hv | bot hv | fnPtr hv => cases hv
  | lit hsource htarget =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .lit rfl
  | fnPtr hsource htarget _ hτ =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .fnPtr rfl
  | var hsource htarget hinner ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      cases hforget with
      | var hv hty =>
          cases hv
          exact .var rfl hty
      | _ => simp only [reduceCtorEq] at *
  | tuple hsource htarget hlen hcomponents ih =>
      rename_i vs vs'
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      cases hforget with
      | tuple hv hcomp =>
          cases hv
          refine .tuple rfl (fun i hi => ?_)
          have hiSource : i < vs.length := by omega
          exact ih i hiSource hlive hctx (hcomp i hiSource)
            (hnone _ (List.getElem_mem hiSource))
            (Values.BCWellFormed.get hwf i hiSource)
            (Values.WeakWellFormed.get hww (List.getElem?_eq_getElem hiSource)) (Values.AllValidLifetimes.get hvv i hiSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | mutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ α₀ α τ_f τ'_f τs τs'
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | mutLoan hv hbc =>
          cases hv
          have hlatestWf :
              BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := wfLatest hwf.1 hwf.2
          refine .mutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid (α := some α) hnone.2
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Value.WellFormed.mutLoan_iff.mpr ⟨hlatestWf, by simp [BC.LftVar.ClosedIn]⟩
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hsource htarget hpin hp hcurrent ih =>
      rename_i current current' ℓ α₀ α τ_p_0 τ'_p_0 τ_p τ'_p
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | mutBorrow hv hnl hV hHl hloc hgv hpre hsub hfi =>
          cases hv
          have hwp : τ_p.WellFormedV D Δ.toBC := hwf.2.1.toV
          obtain ⟨H', V', hHV, hk'⟩ := KillStep.endLifetimes hD hlive hcurrent hp hnone.2.2
            hwf.2.2 hwp hnl (KillStep.intro hV hHl hloc hgv hpre hsub)
          have hL := hcurrent.hiddenLists_eq
          have key : ∀ {H V : Finset Lifetime}, H ⊆ current.hiddenLists ∪ V → ∀ x,
              BC.LftLive (Γ.extendC (LftOptConstraint.leSet α (H \ V))).toLftCtx x ↔
                BC.LftLive Ξ.toLftCtx x := fun {H V} hHl x => by
            refine (LftCtx.live_extendC_leSet_iff (fun η hη => ?_) x).trans (hlive x)
            obtain ⟨hηH, hηV⟩ := Finset.mem_sdiff.mp hη
            rcases Finset.mem_union.mp (hHl hηH) with h | h
            · exact (hlive η).mpr (hnone.2.2.hiddenLists_live η h)
            · exact absurd h hηV
          have hlive' := key hHl
          have hΑ' : ∀ γ ∈ BC.LftSet.filterLe Γ α Α, BC.LftCtx.endLft Ξ γ = γ := fun γ hγ => by
            apply BC.LftCtx.endLft_eq_self
            have hv := (BC.LftSet.mem_filterLe.mp hγ).1.valid
            cases γ with
            | none => trivial
            | some a => exact (hlive a).mp hv
          refine Forgettable.mutBorrow_of_killStep (fun hne a ha => hL ▸ hnl (hHV ▸ hne) a ha) hk' ?_
          rw [hHV]
          exact ih hlive' (BC.EndCtx.of_live_iff hlive') hfi hnone.2.2 hwf.2.2 (by ww_close)
            hvv.2.2.2.2 hΑ'
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
      rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | deadMutBorrow hv =>
          cases hv
          exact .deadMutBorrow rfl
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hsource htarget hf hlen hs =>
      rename_i vis ℓ α τ_f τ'_f τs τs'
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | cyclicMutLoan hv hbc =>
          cases hv
          have hlatestWf :
              BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := wfLatest hwf.1 hwf.2
          refine .cyclicMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid hnone
                (latestFuture.endLifetimes hf hlen hs)))
          exact BC.Value.WellFormed.mutLoan_iff.mpr ⟨hlatestWf, by simp [BC.LftVar.ClosedIn]⟩
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hsource htarget hp₀ hp hc₀ hc hcurrent ih =>
      rename_i current current' ℓ β τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | cyclicMutBorrow hv =>
          cases hv
          exact .cyclicMutBorrow rfl
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      rename_i current current' α₀ α τ_f τ'_f τs τs'
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | virtualMutLoan hv hbc hinner =>
          cases hv
          have hlatestWf :
              BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := wfLatest hwf.2.1 hwf.2.2
          refine .virtualMutLoan rfl
            (Forgettable.endLifetimesCtx_alphaRec hD hctx hΑ hbc ?_
              (BC.Value.EndLifetimes.mutLoan_valid (α := some α) hnone.2.1
                (latestFuture.endLifetimes hf hlen hs)))
            (ih hlive hctx hinner hnone.2.2 hwf.1 (by ww_close) hvv.2.2.1 hΑ)
          exact BC.Value.WellFormed.mutLoan_iff.mpr ⟨hlatestWf, by simp [BC.LftVar.ClosedIn]⟩
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hsource htarget hinner ih =>
      rename_i current current' α
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | fakeMutLoan hv hguard hinner' =>
          cases hv
          refine .fakeMutLoan rfl ?_ (ih hlive hctx hinner' hnone.2 hwf (by ww_close) hvv.2 hΑ)
          rcases hguard with hin | hdead
          · exact Or.inl hin
          · refine Or.inr ?_
            have hd := hctx.lftDead hdead
            rwa [BC.endLifetime_eq_self' hnone.1] at hd
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hsource htarget hinner ih =>
      rename_i current current' vis ℓ α
      intro Α inside hforget hnone hwf hww hvv hΑ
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
          refine .shrLoan rfl (fun hvis => ?_) (ih hlive hctx hinner' hnone.2 hwf (by ww_close) hvv.2 hΑ')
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
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .shrBorrow rfl
  | deadShrBorrow hsource htarget hτ₀ hτ =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .deadShrBorrow rfl
  | box hsource htarget hinner ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | box hv hinner' =>
          cases hv
          exact .box rfl (ih hlive hctx hinner' hnone hwf (by ww_close) hvv hΑ)
      | _ => simp only [reduceCtorEq] at *
  | adt hsource htarget hlenα hαs hlenτ hτ hlenυ hυ hpin ih =>
      rename_i T n αs αs' τs ρs υs υs' ηs τ_h_0? τ'_h_0?
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.BCWellFormed] at hwf
      cases hforget with
      | adt hv hd hshape hlenτ' hm hlenvs hcons hfields =>
          cases hv
          obtain ⟨lfts, he, hα, hbc⟩ := hcons rfl
          have he' : αs = lfts := Option.some.inj he
          subst lfts
          have hwfHeader :
              BC.Value.WellFormedLayout D Δ.toBC (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
            obtain ⟨Td, hd', _, hα', ht, _⟩ := hwf.1
            exact BC.Value.WellFormedLayout.adt_iff.mpr
              ⟨⟨Td, hd', by simpa using (hα' αs rfl).symm, ht.symm⟩,
                fun t ht => (hwf.2.1 t ht).toLayout, by simp [BC.LftVar.ClosedIn]⟩
          refine .adt rfl hd (by simp) (hlenτ'.trans hlenτ) hm ?_ ?_ ?_
          · rw [← hlenυ]; exact hlenvs
          · intro _
            refine ⟨αs', rfl, by rw [← hlenα]; exact hα, ?_⟩
            refine Forgettable.endLifetimesCtx_alphaRecL hD hctx hΑ hbc hwfHeader
              (BC.Value.EndLifetimes.adt rfl rfl (by simpa using hlenα) ?_ hlenτ hτ)
            exact hαs
          · intro k hk
            have hkSource : k < υs.length := by omega
            exact ih k hkSource hlive hctx (hfields k hkSource)
              (hnone.1 _ (List.getElem_mem hkSource))
              (Values.BCWellFormed.get hwf.2.2.1 k hkSource)
              (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hkSource)) (Values.AllValidLifetimes.get hvv.adt_vs k hkSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | cons hsource htarget hlenτ hcompat hlenυ hυ ih =>
      rename_i υs υs' ηs τ_h_0?
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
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
            exact ih k hkSource hlive hctx (hfields k hkSource)
              (hnone.1 _ (List.getElem_mem hkSource))
              (Values.BCWellFormed.get hwf.2.2.1 k hkSource)
              (Values.WeakWellFormed.get hww.2.1 (List.getElem?_eq_getElem hkSource)) (Values.AllValidLifetimes.get hvv.adt_vs k hkSource) hΑ
      | _ => simp only [reduceCtorEq] at *
  | botNone hsource htarget hcompat =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .bot rfl
  | botSome hsource htarget hinner hcompat ih =>
      intro Α inside hforget hnone hwf hww hvv hΑ
      subst_vars
      simp only [Value.WeakWellFormed] at hww
      exact .bot rfl

private theorem Forgettable.endLifetimesTerminal {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    {inside : Bool}
    {v v' : Value}
    {Α : BC.LftSet}
    (hΑ : ∀ β ∈ Α, BC.LftCtx.endLft (Γ.killSet Alpha) β = β)
    (hwfv : v.BCWellFormed D Δ) (hwwv : v.WeakWellFormed D Δ)
    (hnone : v.noLifetimeFor (Γ.killSet Alpha))
    (hforget : Forgettable D Δ (Γ.killSet Alpha) Α
      inside v)
    (hend : v.EndLifetimes D (Γ.killSet Alpha) v') {Γv : BC.LftCtx}
    (hvv : v.AllValidLifetimes Γv) :
    Forgettable D Δ (Γ.killSet Alpha) Α
      inside v' := by
  exact Forgettable.endLifetimesStructural hD (fun _ => Iff.rfl) hend hforget hnone hwfv hwwv hvv hΑ

/-- Final metadata normalization keeps the already killed context exactly. -/
private theorem BC.Ctx.Le.endLifetimes_killSet {Γ : BC.LftCtx}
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

private theorem BC.LftSet.dead_or_le_validIn' (Γ : BC.LftCtx) {Α : BC.LftSet} :
    ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ BC.LftSet.validIn Γ Α, BC.LftLe Γ β γ := by
  intro β hβ
  by_cases hl : BC.LftLiveOpt Γ β
  case pos => exact .inr ⟨β, BC.LftSet.mem_validIn.mpr ⟨hβ, hl⟩, BC.LftLe.refl rfl⟩
  case neg =>
    rcases β with _ | b
    · exact absurd trivial hl
    · exact .inl (.mem hl)

private theorem Value.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : LftCtx} {Alpha : Finset Lifetime}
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
      v'.WellFormed D Δ (Γ.killSet Alpha) Α allowDead := by
  intro v v' Α allowDead hΑ hwf hnone hvalid hend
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
    fun hl h => h.change_alpha
      (BC.LftSet.dead_or_le_validIn' _)
  induction hend generalizing Α allowDead with
    | ifThenElse hs ht hi hi₀ ho ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ⟨ih hΑ hwf.1 hnone hvalid.1, ho.wf_fwd hD hwf.2.1,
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
        refine ⟨ha', hb', hab', ih (hΑfilter _ _) hcWf hnone.2.2.2.2 hvalid.2.2.2.2.1,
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
            Forgettable.endLifetimesStructural hD (fun _ => Iff.rfl) hc hforget hnone.2.2.2.2 hcWf.bcWellFormed ((hcWf).weak hD)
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
        have hlw := BC.Value.WellFormedL.latestFuture hpWf.toL (fun t h => (hseqWf t h).toL)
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
          ih (hΑvalid _) (htoValid hvalid.2.2.1 hcWf) hnone.2.2 hvalid.2.2.2.1,
          Forgettable.endLifetimesTerminal hD hΑempty hcWf.bcWellFormed ((hcWf).weak hD) hnone.2.2 hforget hc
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
        have hmend := BC.Value.EndLifetimes.resLoan rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hc hf
        exact ⟨hd', hmend.wf_fwd hD hm, ih hΑ hw hnone.2.2 hvalid.2.2.1,
          HasType.endLifetimesCtx hD hctx hΑ htype hw.bcWellFormed hnone.2.2 hi
            (.mutLoan_valid hnone.2.1 hf)⟩
    | activatedResBorrow hs ht hp hf hi ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        obtain ⟨hm, hw, htype⟩ := hwf
        have hmend := BC.Value.EndLifetimes.resBorrow rfl rfl
          (BC.endLifetime_eq_self' hnone.1).symm (BC.endLifetime_eq_self' hnone.2.1).symm hp hf
        exact ⟨hmend.wf_fwd hD hm, ih hΑ hw hnone.2.2 hvalid.2.2.1,
          HasType.endLifetimesCtx hD hctx hΑ htype hw.bcWellFormed hnone.2.2 hi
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
        obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget, hcopy⟩ := hwf
        simp only [Value.noLifetimeFor] at hnone
        have hfrozen' : vInner'.FrozenValue (Γ.killSet Alpha) :=
          Value.FrozenValue.endLifetimes (fun _ h => (Γ.killSet Alpha).frozenLive h)
            hinner hnone hfrozen
        simp only [Value.AllValidLifetimes] at hvalid
        have hwfInner' :=
          ih hΑ hwfInner hnone hvalid
        have htype' : HasType D Δ (Γ.killSet Alpha) Α vInner' τ := by
          /- The type of a type variable has frozen, hence live, lifetimes, so it is its
             own ending. -/
          have hnoneτ : τ.noLifetimeFor (Γ.killSet Alpha) :=
            (BC.Value.allLive_of_lifetimes τ hwfτ.closed (fun α hα =>
              (Γ.killSet Alpha).frozenLive
                (BC.Value.AllFrozen.lifetimes_frozen (htyFrozen hlookup) α hα))).noLifetimeFor
          exact HasType.endLifetimesCtx hD hctx hΑ htype hwfInner.bcWellFormed hnone hinner
            (BC.Value.EndLifetimes.refl_of_noLifetime hD hnoneτ hwfτ)
        exact ⟨τ, hlookup, hwfInner', htype',
          hfrozen', hwfτ,
          /- The clause's forgettability index is the fixed `∅`, while the
             ambient well-formedness index is `Α`; the structural transport is
             what keeps the two apart. -/
          fun hconstraint =>
            Forgettable.endLifetimesStructural hD (fun _ => Iff.rfl) hinner
              (hforget hconstraint) hnone hwfInner.bcWellFormed ((hwfInner).weak hD) hvalid hΑempty,
          hcopy⟩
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
            BC.LftLe (Γ.killSet Alpha)
              (some α₀) (some α) := by
          simpa [-LftCtx.toLftCtx_killSet, BC.endLifetime_free_eq_self hnone.1,
            BC.endLifetime_free_eq_self hnone.2] using hle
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
          ih (hΑfilter _ _) hwf.2.2.2.1 hnone.2.2 hvalid.2.2.2.2
        exact ⟨hle',
          hwf.2.1.endLifetimes hD (hwf.2.2.2.1.weak hD).toBCWF hcurrent hp,
          subtypeEndWF hD hctx hwf.2.2.1 hwf.2.2.2.2 hp hpin,
          hcurrentWf,
          hp.wf_fwd hD hwf.2.2.2.2⟩
    | deadMutBorrow hsource htarget hp₀ hp hc₀ hc =>
            rename_i α τ_p_0 τ'_p_0 τ_p τ'_p τ_c_0 τ'_c_0 τ_c τ'_c
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.2.1
            have hdead' :
                BC.LftDead (Γ.killSet Alpha) α := by
              simpa [-LftCtx.toLftCtx_killSet, BC.endLifetime_ofOpt_eq_self hnone] using hdead
            exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.1.toL hp hc, hdead',
              hp.wf_fwd hD hwf.2.2.1,
              hc.wf_fwd hD hwf.2.2.2.1,
              subtypeEndWF hD hctx hwf.2.2.2.2.1 hwf.2.2.1 hp hp₀,
              sharedEndWF hD hctx hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2 hc₀ hc,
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
          simpa [-LftCtx.toLftCtx_killSet, BC.endLifetime_ofOpt_eq_self hnone.1] using hdead
        have hcurrentWf :=
          ih (hΑvalid _) (htoValid hvalid.2.1 hwf.2.2.2.1) hnone.2 hvalid.2.2.2.2.2.2
        /- A cyclic mutable borrow is a dead borrow whose retained value is
           compatible with `τ_c`, so the compatibility is transported along `hc`. -/
        have htype : CompatType D current' τ'_c :=
          BC.Compat.endLifetimesRec hD hwf.2.2.1 (bcwf hwf.2.2.2.1.bcWellFormed).toL
            (hcurrent.toBC hnone.2) hc
        exact ⟨hwf.1.endLifetimesRec hD hwf.2.2.2.2.1.toL hp hc, hdead',
          htype, hcurrentWf,
          hp.wf_fwd hD hwf.2.2.2.2.1,
          hc.wf_fwd hD hwf.2.2.2.2.2.1,
          subtypeEndWF hD hctx hwf.2.2.2.2.2.2.1 hwf.2.2.2.2.1 hp hp₀,
          sharedEndWF hD hctx hwf.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2 hc₀ hc,
          hc₀.wf_fwd hD hwf.2.2.2.2.2.2.2.2⟩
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
            BC.LftLe (Γ.killSet Alpha)
              (some α₀) (some α) := by
          simpa [-LftCtx.toLftCtx_killSet, BC.endLifetime_free_eq_self hnone.1,
            BC.endLifetime_free_eq_self hnone.2.1] using hle
        have htype :=
          hwf.2.2.1.endLifetimesCtx hD
            (show BC.EndCtx ((Γ.killSet Alpha).kill (some α₀))
                ((Γ.killSet Alpha).kill ((Γ.killSet Alpha).endLft (some α₀)))
                (Γ.killSet Alpha) by
              rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]
              exact hctx.kill (some α₀)) hΑ
            hwf.1.bcWellFormed
            hnone.2.2 hcurrent hf
        have htype' :
            HasType D Δ ((Γ.killSet Alpha).kill (some α₀)) Α
              current' τ'_f := by
          simpa [-LftCtx.toLftCtx_killSet, BC.endLifetime_free_eq_self hnone.1] using htype
        have hforget :=
          Forgettable.endLifetimesTerminal hD
            hΑ
            hwf.1.bcWellFormed ((hwf.1).weak hD) hnone.2.2
            (hwf.2.2.2.2.1.change_alpha_inside) hcurrent hvalid.2.2.1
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
        exact ih hΑ hwf hnone.2 hvalid.2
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
            BC.LftLe (Γ.killSet Alpha)
              α (some α₀) := by
          have hα₀ : BC.LftLiveOpt (Γ.killSet Alpha) (some α₀) := hnone.1
          rw [BC.endLifetime_eq_self' hnone.2,
            BorrowCheck.BC.LftCtx.endLft_eq_self hα₀] at hle
          exact hle
        exact ⟨hle',
          sharedEndWF hD hctx hwf.2.1 hwf.2.2.1 h₀ hτ,
          h₀.wf_fwd hD hwf.2.2.1,
          hτ.wf_fwd hD hwf.2.2.2⟩
    | deadShrBorrow hsource htarget hτ₀ hτ =>
            rename_i α τ₀ τ'₀ τ τ'
            subst_vars
            simp only [Value.noLifetimeFor] at hnone
            simp only [Value.AllValidLifetimes] at hvalid
            have hdead :=
              hctx.lftDead hwf.1
            refine ⟨?_, hτ.wf_fwd hD hwf.2.1,
              sharedEndWF hD hctx hwf.2.2.1 hwf.2.2.2 hτ₀ hτ,
              hτ₀.wf_fwd hD hwf.2.2.2⟩
            simpa [-LftCtx.toLftCtx_killSet, BC.endLifetime_ofOpt_eq_self hnone] using hdead
    | box hsource htarget hcurrent ih =>
        subst_vars
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.AllValidLifetimes] at hvalid
        exact ih hΑ hwf hnone hvalid
    | botNone hsource htarget hcompatτ =>
        subst_vars
        exact hcompatτ.wf_fwd hD hwf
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

    | @adt v v' T nn αs αs' τs ρs υs υs' ηs τ_h_0? τ'_h_0?
        hsource htarget hlenα hαs hlenτ hends hlenυ hendυ hpinE ih =>
        /- `End-Adt` preserves arities and transports declared field types:
           instantiating the declared fields commutes with ending. -/
        subst_vars
        obtain ⟨hwfυs, hwfArgs, T_d, hd, hshape, hnnlt, hlenτs, hα, hηs, hfold, hlenF,
          hcompat, hhas, hpinW, hpinNone⟩ := hwf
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
              (hnone.1 υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.2.2.1 k hk')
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
        have hann := BC.AnnOk.of_ends hD hlenτs.symm hlenτ
          (fun j hj => hwfArgs _ (List.getElem_mem hj)) hends
        have hexArgs : BC.endLftArgs (Γ.killSet Alpha) (T_d.emptyExistsArgs nn) =
            T_d.emptyExistsArgs nn := by
          simp [BC.endLftArgs_eq_map, BC.TypeDecl.emptyExistsArgs, BC.LftCtx.endLft]
        have hηArgs : BC.endLftArgs (Γ.killSet Alpha) (ηs.map some) = ηs.map some := by
          rw [BC.endLftArgs_eq_map, List.map_map]
          conv_rhs => rw [← List.map_id (ηs.map some), List.map_map]
          apply List.map_congr_left
          intro η hη
          exact BC.endLifetime_eq_self' (hnone.2 η hη)
        have hendHeader : BC.Value.EndLifetimes D (Γ.killSet Alpha)
            (.adt T (αs.map BC.LftVar.ofOpt) τs)
            (.adt T ((BC.endLftArgs (Γ.killSet Alpha) αs).map BC.LftVar.ofOpt) ρs) :=
          .adt rfl rfl (by simp [BC.endLftArgs_eq_map])
            (fun i hi => by simp [BC.endLftArgs_eq_map]) hlenτ hends
        refine ⟨hfieldsWf, hargsρ, T_d, hd, by simp, hnnlt, by omega, ?_, hηs,
          fun h => hfold h, by omega, ?_, ?_, ?_, ?_⟩
        · intro lfts he
          have he' := Option.some.inj he
          subst lfts
          simpa only [BC.endLftArgs_eq_map, List.length_map] using hα αs rfl
        · dsimp only [Option.getD] at hcompat ⊢
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (D := D) (T_d := T_d)
              (n := nn) (αs := αs) (Γ := Γ.killSet Alpha)
              (γs := T_d.emptyExistsArgs nn)
              (hD.wellFormedCtors hd) hok hann hlenτ hends rfl
          simp only [hexArgs] at hlenf hendf
          intro k hk hk'
          exact CompatType.endLifetimes hD
            (hcompat k (by omega) (by omega))
            ((Values.WellFormed.get hwfυs k (by omega)).weak hD).toBCWF
            (hendυ k (by omega)) (hendf k (by omega))
        · rintro αs'' ⟨he, -⟩
          obtain rfl := Option.some.inj he
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (D := D) (T_d := T_d)
              (n := nn) (αs := αs) (Γ := Γ.killSet Alpha)
              (γs := ηs.map some)
              (hD.wellFormedCtors hd) hok hann hlenτ hends rfl
          simp only [hηArgs] at hlenf hendf
          dsimp only
          intro k hk hk'
          exact HasType.endLifetimesCtx hD hctx hΑ
            (hhas αs ⟨rfl, rfl⟩ k (by omega) (by omega))
            (Values.WellFormed.get hwfυs k (by omega)).bcWellFormed
            (hnone.1 υs[k] (List.getElem_mem (by omega)))
            (hendυ k (by omega)) (hendf k (by omega))
        · rintro αs'' ⟨he, -, hne⟩
          obtain rfl := Option.some.inj he
          obtain ⟨αs₀, τs₀, hpin₀, hsh, hpinWf⟩ := hpinW αs ⟨rfl, rfl, hne⟩
          rcases hpinE with ⟨h0, -⟩ | ⟨τ₀, τ₁, h0, rfl, hend₀⟩
          · rw [h0] at hpin₀
            cases hpin₀
          · rw [h0] at hpin₀
            obtain rfl := Option.some.inj hpin₀
            cases hend₀ with
            | adt hs ho hlenα₀ hαs₀ hlenτ₀ hends₀ =>
                injection hs with hT hα₀ hτ₀
                subst hT hα₀ hτ₀
                subst ho
                have hend₀' : BC.Value.EndLifetimes D (Γ.killSet Alpha)
                    (.adt T _ τs₀) (.adt T _ _) := .adt rfl rfl hlenα₀ hαs₀ hlenτ₀ hends₀
                refine ⟨_, _, rfl, ?_, hend₀'.wf_fwd hD hpinWf⟩
                rw [coe_list_ofOpt'] at hsh ⊢
                exact sharedEndWF hD hctx hsh hpinWf hend₀' hendHeader
            | _ => simp only [reduceCtorEq] at *
        · intro h
          rcases hpinE with ⟨-, h1⟩ | ⟨τ₀, τ₁, h0, -, -⟩
          · exact h1
          · rw [hpinNone h] at h0
            cases h0
    | @cons v v' T nn τs ρs υs υs' ηs τ_h_0?
        hsource htarget hlenτ hcompatτ hlenυ hendυ ih =>
        subst_vars
        obtain ⟨hwfυs, hwfArgs, T_d, hd, hshape, hnnlt, hlenArgs, hα, hηs, hfold, hlenF,
          hcompat, -, -, hpinNone⟩ := hwf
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
              (hnone.1 υs[k] (List.getElem_mem hk'))
              (Values.AllValidLifetimes.get hvalid.1 k hk')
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
        refine ⟨hfieldsWf, hargsρ, T_d, hd, by simp, hnnlt, by omega, ?_, hηs,
          fun h => hfold h, by omega, ?_, ?_, ?_, hpinNone⟩
        · intro lfts he
          cases he
        · dsimp only [Option.getD, BC.TypeDecl.emptyLftArgs] at hcompat ⊢
          intro k hk hk'
          have hkSource : k < υs.length := by omega
          have hkField :
              k < (T_d.fieldTypes nn (List.replicate T_d.lifetimes.length none) τs
                (T_d.emptyExistsArgs nn)).length := by
            simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk' ⊢
            exact hk'
          have hfieldCompat :=
            BC.TypeDecl.fieldTypes_compatRec hD hd hwfHeader hwfHeader'
              hargsShape (fun t h => (hwfArgs t h).closed) (fun t h => (hargsρ t h).closed)
              k hkField hk'
          have hvalueShape :=
            ((hendυ k hkSource).toBC (hnone.1 _ (List.getElem_mem hkSource))).shape
          exact BC.Compat.ofShapeRec
            (Values.WellFormed.get hfieldsWf k hk).toBC
            (BC.TypeDecl.fieldTypes_wellFormedL hD hd hwfHeader' k hk')
            ((Values.WellFormed.get hfieldsWf k hk).weak hD).toBC_closed
            (BC.TypeDecl.fieldTypes_closed hD hd (fun t h => (hargsρ t h).closed) _
              (List.getElem_mem hk'))
            (hvalueShape.trans ((hcompat k hkSource hkField).toShape.trans hfieldCompat.toShape))
        · rintro _ ⟨-, h⟩
          cases h
        · rintro _ ⟨-, h, -⟩
          cases h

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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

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
    {Ξ : LftCtx} {v : Value} {vis : Bool}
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
    {Ξ : LftCtx} {v v' : Value}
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
    {Ξ : LftCtx} {v v' : Value}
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
  | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ _ index _ Q _
      hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.noLifetimeFor] at hnone
      cases hendv with
      | @adt _ _ _ _ _ _ _ _ sourceValues targetValues _ _ _ hsource htarget hlenα hαs hlenτ' hτ'
          hlenυ hcomponents _
      | @cons _ _ _ _ _ _ sourceValues targetValues _ _ hsource htarget hlenτ' hτ' hlenυ
          hcomponents =>
          injection hsource
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          subst component
          have hiTarget : index < targetValues.length := by omega
          have hnoneComponent :=
            Values.noLifetimeFor_get hnone.1 index hi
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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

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
  | box hs ht | adt hs ht | cons hs ht | botNone hs ht | botSome hs ht | fnPtr hs ht => cases ht

private theorem Env.WellFormed.endLifetimes {Δ : TyVarCtx}
    {Γ Γ₀ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hvalid : Env.AllValidLifetimes Γ₀ Ω)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω' allowDead := by
  have hD : D.WellFormed := hwf.declsWf
  have hctx : BC.EndCtx (Γ.killSet Alpha) (Γ.killSet Alpha) (Γ.killSet Alpha) :=
    LftCtxWellFormed.endLifetimesCtx (Γ := Γ.toLftCtx) (Alpha := Alpha)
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
            subtypeEndWF hwf.declsWf hctx hpb hlw.2.2.2.2.2.2.2.2.2.1 hp hp_b,
            subtypeEndWF hwf.declsWf hctx hfb hbw.2.2.2.2.2.2.2.2.1 hf_b hf⟩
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
            subtypeEndWF hwf.declsWf hctx hpl hlw.2.2.2.2.2.2.2.2.2.1 hp_l hp,
            subtypeEndWF hwf.declsWf hctx hfl hbw.2.2.2.2.2.2.2.2.1 hf hf_l⟩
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
              hlw.2.2.2.1.bcWellFormed hnl.2.2 hc hp,
            subtypeEndWF hwf.declsWf hctx hfb hbw.2.2.2.2.2.1 hf_b hf⟩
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
              hlw.2.2.2.1.bcWellFormed hnl.2.2 hc hp,
            subtypeEndWF hwf.declsWf hctx hfl hbw.2.2.2.2.2.1 hf hf_l⟩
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
            subtypeEndWF hwf.declsWf hctx hrelated.2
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
            subtypeEndWF hwf.declsWf hctx hrelated.2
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
          hborrowNone.2 hcurrent hf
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
            ((Env.wellFormed_read_at hwf.bindingsWf hrootLoan).weak hwf.declsWf)
            (Env.wellFormed_read_at hwf.bindingsWf hborrow).2.2.1 hv_l h₀
            (hvalid.read hrootLoan)
        exact ⟨π_l, vis_l, β, _, hloan', hle', hsub'⟩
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
      (Γ.killSet Alpha) Ω' allowDead) {Γv : BC.LftCtx}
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
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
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
      (fun _ _ hlive => hlive) hnone hend
  have hwf' :=
    hinv.wellFormed.endLifetimes
      hnone hinv.allValid hend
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
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hclosed : Ω.ClosedCycles)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω' true ∧
      Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω' ∧ Ω'.ClosedCycles := by
  have hvalid' :=
    hinv.allValid.endLifetimes (Γ' := Γ.killSet Alpha)
      (fun _ _ hlive => hlive) hnone hend
  have hwf' := hinv.wellFormed.endLifetimes hnone hinv.allValid hend
  have hdrop' : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω' :=
    Env.AnonDroppable.endLifetimes hinv.anonDroppable hnone hend hinv.wellFormed hwf'
      hinv.allValid
  have hclosed' : Ω'.ClosedCycles := hclosed.endLifetimes hend
  exact ⟨{ toWellFormed := hwf', allLive := hvalid' }, hdrop', hclosed'⟩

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
  | ifThenElse | fnPtr => cases hborrow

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

/-- Lifetime ending keeps the hidden lists, hence `hidden_wf`, as long as the
    named bindings keep their BC views free of hidden lifetimes. -/
theorem Env.HiddenWf.endLifetimes {Γ Ξ : LftCtx} {Ω Ω' : Env}
    (h : Env.HiddenWf Γ Ω) (hend : Env.EndLifetimes D Ξ Ω Ω')
    (hnone : Ω.noLifetimeFor Ξ) (hlive : Γ.hidden ⊆ Ξ.live) :
    Env.HiddenWf Γ Ω' := by
  refine h.transferLists id ?_ (fun _ _ he => he) ?_
  · intro π T n cons αs? τs υs ηs τ_h_0? hr
    obtain ⟨v, hr₀, hm⟩ := hend.read_right hr
    obtain ⟨a₀, t₀, u₀, p₀, rfl⟩ := hm.adt_right_inv
    exact ⟨_, _, _, _, _, _, _, hr₀⟩
  · intro x v' hm
    have hback : ∀ (ps qs : List (BC.Binder × Value)),
        List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) ps qs →
        ∀ q ∈ qs, ∃ p ∈ ps, p.1 = q.1 ∧ Value.EndLifetimes D Ξ p.2 q.2 := by
      intro ps qs hall
      induction hall with
      | nil => intro q hq; cases hq
      | cons hr _ ih =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨_, List.mem_cons_self .., hr⟩
          · obtain ⟨p, hp, hr'⟩ := ih q hq
            exact ⟨p, List.mem_cons_of_mem _ hp, hr'⟩
    obtain ⟨⟨b, v⟩, hp, hb, hv⟩ := hback _ _ hend.2 _ hm
    simp only at hb hv
    subst hb
    have hold := h.2.2 x v hp
    have hbc := hv.toBC_clean (hnone _ hp)
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨hzl, hzh⟩ := Finset.mem_inter.mp hz
    have hz₀ : z ∈ v.toBC.lifetimes ∩ Γ.hidden :=
      Finset.mem_inter.mpr ⟨hbc.mem_lifetimes z (hlive hzh) hzl, hzh⟩
    rw [hold] at hz₀
    exact Finset.notMem_empty z hz₀

/-- Metadata ending establishes the simulation invariant, given the framing rule after the
    ending. Value well-formedness, droppability and closed cycles are transported by
    the existing ending proofs, at the same strict mode. -/
theorem Env.SimInvariant.of_metadataEnding {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hclosed : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hhid : Env.HiddenWf (Γ.killSet Alpha) Ω)
    (hview : Env.OuterFramesViewFrozen (Γ.killSet Alpha) Ω')
    (hkept : Env.OuterFramesInitsKept (Γ.killSet Alpha) Ω') :
    Env.SimInvariant D Δ (Γ.killSet Alpha) [] Ω' := by
  have hwf' := hwf.toWellFormed.endLifetimes hnone hwf.allLive hend
  have hall' : Env.AllValidLifetimes (Γ.killSet Alpha) Ω' :=
    hwf.allLive.endLifetimes (fun _ ha _ => ha) hnone hend
  refine ⟨⟨?_, hdrop.endLifetimes hnone hend hwf.toWellFormed hwf' hwf.allLive,
    by simpa only [Env.consAnonList_nil] using hview,
    by simpa only [Env.consAnonList_nil] using hkept,
    by simpa only [Env.consAnonList_nil] using hhid.endLifetimes hend hnone hhid.1.1⟩, ?_, ?_⟩
  · rw [Env.consAnonList_nil]
    exact { toWellFormed := hwf', allLive := hall' }
  · rw [Env.consAnonList_nil]
    exact hclosed.endLifetimes hend
  · rw [Env.consAnonList_nil]
    intro ℓ n hcycle
    exact hend.borrowDepAcyclic hacyc hcycle

/-- Ending preserves a payload's original frozen context whenever those
frozen lifetimes stay live in the actual ending context. -/
theorem Call.ending_preserves_frozen {Γ Ξ : LftCtx} {v v' : Value}
    (havoid : ∀ α ∈ Γ.hiddenFrozen.frozen, BC.LftLive Ξ α)
    (hend : Value.EndLifetimes D Ξ v v') (hf : v.Frozen Γ) :
    v'.Frozen Γ :=
  Value.Frozen.endLifetimes havoid hend hf

/-- Ending preserves `valuefrozen` whenever the frozen lifetimes stay live in the ending
    context. -/
theorem Call.ending_preserves_frozenValue {Γ Ξ : LftCtx} {v v' : Value}
    (havoid : ∀ α ∈ Γ.frozen, BC.LftLive Ξ α)
    (hend : Value.EndLifetimes D Ξ v v') (hf : v.FrozenValue Γ) :
    v'.FrozenValue Γ :=
  Value.FrozenValue.of_frozenIn (Finset.subset_empty.mp (hf.2.2.1 ▸ hend.hiddenLists_subset))
    (Value.FrozenIn.endLifetimes havoid hend hf.2.2.2)

/-- Metadata ending also preserves the weaker original outer-frame check,
which admits empty lifetimes and exempts bottom layouts. -/
theorem Call.ending_preserves_frozenLifetimes {Γ Ξ : LftCtx} {v v' : Value}
    (hnone : v.noLifetimeFor Ξ) (hend : Value.EndLifetimes D Ξ v v')
    (hf : v.FrozenLifetimes Γ) : v'.FrozenLifetimes Γ :=
  Value.AllValidLifetimes.endLifetimes (fun _ ha _ => ha) hf hnone.eraseHidden.eraseCyclicSets
    hend.eraseHidden.eraseCyclicSets

/-- A metadata ending lists no new hidden lifetime: every ADT value of the ended environment
    is the ending of an ADT value with the same hidden list. -/
theorem Env.EndLifetimes.hiddenLists_subset {Ξ : LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') : Ω'.hiddenLists ⊆ Ω.hiddenLists := by
  intro η hη
  obtain ⟨p', hp', hη'⟩ := Env.mem_hiddenLists.mp hη
  obtain ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
  have hi' : i < Ω.bindings.length := by
    rw [hend.2.length_eq]
    exact hi
  have hrel := hend.2.get hi' hi
  obtain ⟨r, hr₀, hm₀⟩ := hrel.2.read_right hr
  obtain ⟨a₀, t₀, u₀, p₀, rfl⟩ := hm₀.adt_right_inv
  exact Env.mem_hiddenLists.mpr ⟨Ω.bindings[i], List.getElem_mem hi',
    Value.mem_hiddenLists.mpr ⟨Pi, T, n, cons, a₀, t₀, u₀, ηs, p₀, hr₀, hm⟩⟩

/-! ### `inits_frozen` across a metadata ending -/

/-- **A metadata ending keeps `inits_kept`.** EndValue keeps the initial lifetimes, the
    hidden lists and the shape of every value `inits_kept` descends into. The kept set may
    shrink to its part live in the ending context: `no_lft` makes every checked initial
    lifetime live. -/
theorem Value.InitsKept.endLifetimes {D : BC.DeclCtx} {Ξ : LftCtx} {F F' : BC.LftCtx}
    (hF : F.frozen ⊆ F'.frozen) {v v' : Value} (hend : v.EndLifetimes D Ξ v') :
    ∀ {X X' : Finset Lifetime}, (∀ x ∈ X, x ∈ Ξ.live → x ∈ X') →
      v.noLifetimeFor Ξ → v.InitsKept F X → v'.InitsKept F' X' := by
  have hmem : ∀ {X X' : Finset Lifetime}, (∀ x ∈ X, x ∈ Ξ.live → x ∈ X') →
      ∀ {α : Lifetime}, α ∈ F.frozen ∪ X → α ∈ Ξ.live → α ∈ F'.frozen ∪ X' := by
    intro X X' hX α hα hl
    rcases Finset.mem_union.mp hα with hf | hx
    · exact Finset.mem_union_left _ (hF hf)
    · exact Finset.mem_union_right _ (hX α hx hl)
  induction hend with
  | lit _ hv' => intro _ _ _ _ _; exact .lit hv'
  | var _ hv' => intro _ _ _ _ _; exact .var hv'
  | mutLoan hv hv' =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .mutLoan rfl (hmem hX h.mutLoan_inv hnone.1)
  | cyclicMutLoan _ hv' => intro _ _ _ _ _; exact .cyclicMutLoan hv'
  | fakeMutLoan hv hv' _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .fakeMutLoan rfl (ih hX hnone.2 h.fakeMutLoan_inv)
  | shrLoan hv hv' _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .shrLoan rfl (ih hX hnone.2 h.shrLoan_inv)
  | shrBorrow _ hv' => intro _ _ _ _ _; exact .shrBorrow hv'
  | deadShrBorrow _ hv' => intro _ _ _ _ _; exact .deadShrBorrow hv'
  | resBorrow hv hv' =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .resBorrow rfl (hmem hX h.resBorrow_inv.1 hnone.1)
        (hmem hX h.resBorrow_inv.2 hnone.2.2.1)
  | activatedResBorrow hv hv' _ _ _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .activatedResBorrow rfl (ih hX hnone.2.2 h.activatedResBorrow_inv)
  | cyclicResBorrow _ hv' => intro _ _ _ _ _; exact .cyclicResBorrow hv'
  | resLoan hv hv' _ _ _ _ _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      obtain ⟨hα, hβ, hc⟩ := h.resLoan_inv
      exact .resLoan rfl (hmem hX hα hnone.1) (hmem hX hβ hnone.2.2.1)
        (ih hX hnone.2.2.2.2 hc)
  | activatedResLoan hv hv' _ _ _ _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .activatedResLoan rfl (ih hX hnone.2.2 h.activatedResLoan_inv)
  | cyclicResLoan hv hv' =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .cyclicResLoan rfl (hmem hX h.cyclicResLoan_inv hnone.1)
  | box hv hv' _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .box rfl (ih hX hnone h.box_inv)
  | botNone _ hv' => intro _ _ _ _ _; exact .bot hv'
  | botSome _ hv' => intro _ _ _ _ _; exact .bot hv'
  | tuple hv hv' hlen _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < _ := hlen ▸ hi
      exact ih i hi' hX (hnone _ (List.getElem_mem hi')) (h.tuple_inv i hi')
  | mutBorrow hv hv' _ _ _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      obtain ⟨hα, hc⟩ := h.mutBorrow_inv
      exact .mutBorrow rfl (hmem hX hα hnone.1) (ih hX hnone.2.2 hc)
  | deadMutBorrow _ hv' => intro _ _ _ _ _; exact .deadMutBorrow hv'
  | cyclicMutBorrow _ hv' => intro _ _ _ _ _; exact .cyclicMutBorrow hv'
  | virtualMutLoan hv hv' =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .virtualMutLoan rfl (hmem hX h.virtualMutLoan_inv.1 hnone.1)
        (hmem hX h.virtualMutLoan_inv.2 hnone.2.1)
  | adt hv hv' _ _ _ _ hlenυ _ _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      refine .adtFolded rfl (fun k hk => ?_)
      have hk' : k < _ := hlenυ ▸ hk
      refine ih k hk' ?_ (hnone.1 _ (List.getElem_mem hk')) (h.adtFolded_inv k hk')
      intro x hx hxl
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (hX x hx hxl)
      · exact Finset.mem_union_right _ hx
  | cons hv hv' _ _ hlenυ _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      refine .adt rfl (fun k hk => ?_)
      have hk' : k < _ := hlenυ ▸ hk
      exact ih k hk' hX (hnone.1 _ (List.getElem_mem hk')) (h.adt_inv k hk')
  | fnPtr _ hv' => intro _ _ _ _ _; exact .fnPtr hv'
  | ifThenElse hv hv' _ _ _ ih =>
      intro _ _ hX hnone h
      subst hv hv'
      simp only [Value.noLifetimeFor] at hnone
      exact .ifThenElse rfl (ih hX hnone h.ifThenElse_inv)

/-! ### The framing rule across a metadata ending -/

/-- A binding of the target of a pointwise relation between binding lists is related to a
    binding of the source with the same binder. -/
theorem Env.forall₂_exists_left_of_mem {P : Binder × Value → Binder × Value → Prop}
    {ps qs : List (Binder × Value)} (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ P p q) ps qs)
    {q : Binder × Value} (hq : q ∈ qs) : ∃ p ∈ ps, p.1 = q.1 ∧ P p q := by
  induction h with
  | nil => cases hq
  | cons hr _ ih =>
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨_, List.mem_cons_self .., hr⟩
      · obtain ⟨p, hp, hr'⟩ := ih hq
        exact ⟨p, List.mem_cons_of_mem _ hp, hr'⟩

/-- **The framing rule across a metadata ending** (`reports/selfref-frozen-avoidance.md`,
    §5.4), in an ending context `Ξ` which keeps the frozen lifetimes and the live hidden
    ones. EndValue keeps the frames, the binders and the hidden lists; it keeps
    `inits_frozen`, and a lifetime of an ended BC view, being live (the ended bindings are
    well formed and valid), is a lifetime of the original view. An initial lifetime in
    `hidden(Γ) ∖ lists(Ω)` stays in `hidden(Ξ) ∖ lists(Ω')`, since `no_lft` keeps it live. -/
theorem Env.OuterFramesViewFrozen.endLifetimes_of {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Ξ : LftCtx} {Ω Ω' : Env} {Α : BC.LftSet} {allowDead : Bool}
    (hframe : Env.OuterFramesViewFrozen Γ Ω)
    (hfr : Γ.frozen ⊆ Ξ.frozen) (hhid : ∀ z ∈ Γ.hidden, z ∈ Ξ.live → z ∈ Ξ.hidden)
    (hnone : Ω.noLifetimeFor Ξ)
    (hend : Env.EndLifetimes D Ξ Ω Ω')
    (hwf' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Ξ Α allowDead)
    (hlive' : Env.AllValidLifetimes Ξ.toLftCtx Ω') :
    Env.OuterFramesViewFrozen Ξ Ω' := by
  have houter : List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2)
      Ω.outFrames.bindings Ω'.outFrames.bindings :=
    Env.forall₂_outFrames_bindings Ω.elems Ω'.elems hend.1 hend.2
  intro x v' hm
  obtain ⟨⟨b, v⟩, hp, hb, hv⟩ := Env.forall₂_exists_left_of_mem houter hm
  simp only at hb hv
  subst hb
  have hmem := Env.mem_bindings_of_mem_outFrames hp
  have hmem' := Env.mem_bindings_of_mem_outFrames hm
  have hnonev : v.noLifetimeFor Ξ := hnone _ hmem
  obtain ⟨hview, hinits⟩ := hframe x v hp
  refine ⟨fun z hz => ?_, ?_⟩
  · have hzl := Value.toBC_lifetimes_live (sizeOf v' + 1) v' (Nat.lt_succ_self _)
      (hwf' _ hmem') (hlive' _ hmem') z hz
    exact hfr (hview ((hv.toBC_clean hnonev).mem_lifetimes z hzl hz))
  · refine Value.InitsFrozen.endLifetimes hfr ?_ hv hnonev hinits
    intro z hz hzl
    obtain ⟨hzh, hzn⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨hhid z hzh hzl, fun hz' => hzn (hend.hiddenLists_subset hz')⟩

/-- **The framing rule across the metadata ending of Reorg-EndLifetimes.** The frozen set is
    kept by `no_outlive_frozen`, and `hidden(Γ.killSet Α)` is the live part of `hidden(Γ)`. -/
theorem Env.OuterFramesViewFrozen.endLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env} {Α : BC.LftSet} {allowDead : Bool}
    (hframe : Env.OuterFramesViewFrozen Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ.toLftCtx Alpha)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hwf' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hlive' : Env.AllValidLifetimes (Γ.killSet Alpha).toLftCtx Ω') :
    Env.OuterFramesViewFrozen (Γ.killSet Alpha) Ω' := by
  have hfr : (Γ.killSet Alpha).frozen = Γ.frozen := hgroup.killSet_frozen
  refine hframe.endLifetimes_of (by rw [hfr]) ?_ hnone hend hwf' hlive'
  intro z hz hzl
  exact Finset.mem_inter.mpr ⟨hz, hzl⟩

/-- `Env.OuterFramesViewFrozen.endLifetimes_of` for the third conjunct of the framing rule
    (no well-formedness of the ended environment is needed: `inits_kept` does not read the
    BC view). -/
theorem Env.OuterFramesInitsKept.endLifetimes_of {D : BC.DeclCtx}
    {Γ Ξ : LftCtx} {Ω Ω' : Env}
    (hframe : Env.OuterFramesInitsKept Γ Ω)
    (hfr : Γ.frozen ⊆ Ξ.frozen) (hhid : ∀ z ∈ Γ.hidden, z ∈ Ξ.live → z ∈ Ξ.hidden)
    (hnone : Ω.noLifetimeFor Ξ)
    (hend : Env.EndLifetimes D Ξ Ω Ω') :
    Env.OuterFramesInitsKept Ξ Ω' := by
  have houter : List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2)
      Ω.outFrames.bindings Ω'.outFrames.bindings :=
    Env.forall₂_outFrames_bindings Ω.elems Ω'.elems hend.1 hend.2
  intro x v' hm
  obtain ⟨⟨b, v⟩, hp, hb, hv⟩ := Env.forall₂_exists_left_of_mem houter hm
  simp only at hb hv
  subst hb
  have hnonev : v.noLifetimeFor Ξ := hnone _ (Env.mem_bindings_of_mem_outFrames hp)
  refine Value.InitsKept.endLifetimes hfr hv ?_ hnonev (hframe x v hp)
  intro z hz hzl
  obtain ⟨hzh, hzn⟩ := Finset.mem_sdiff.mp hz
  exact Finset.mem_sdiff.mpr ⟨hhid z hzh hzl, fun hz' => hzn (hend.hiddenLists_subset hz')⟩

/-- `Env.OuterFramesViewFrozen.endLifetimes` for the third conjunct of the framing rule. -/
theorem Env.OuterFramesInitsKept.endLifetimes {D : BC.DeclCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hframe : Env.OuterFramesInitsKept Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ.toLftCtx Alpha)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.OuterFramesInitsKept (Γ.killSet Alpha) Ω' := by
  have hfr : (Γ.killSet Alpha).frozen = Γ.frozen := hgroup.killSet_frozen
  refine hframe.endLifetimes_of (by rw [hfr]) ?_ hnone hend
  intro z hz hzl
  exact Finset.mem_inter.mpr ⟨hz, hzl⟩

/-- **The framing rule after the metadata ending of a call entry** (`normalize_entry`, in
    `freeze(Γ)`): the entry facts on the environment before the ending
    (`Env.OuterFramesViewFrozen.of_entry`), transported across the ending. The borrows that
    BC sees as dead, with a hidden initial lifetime, must have it listed by no value (`hdet`,
    `Env.det_of_kept`). Replaces the outer-frame step of `Env.SimInvariant.of_metadataEnding`. -/
theorem Env.OuterFramesViewFrozen.of_metadataEnding {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hF : ∀ x ∈ (Γ.killSet Alpha).live, x ∉ (Γ.killSet Alpha).hidden →
      x ∈ (Γ.killSet Alpha).frozen)
    (hhid : Env.HiddenWf (Γ.killSet Alpha) Ω)
    (hdet : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (v_c : Value),
        Value.InitsPath v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
          α₀ ∈ (Γ.killSet Alpha).hidden → α₀ ∉ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen (Γ.killSet Alpha) Ω' := by
  have hwf' := hwf.toWellFormed.endLifetimes hnone hwf.allLive hend
  have hall' : Env.AllValidLifetimes (Γ.killSet Alpha).toLftCtx Ω' :=
    hwf.allLive.endLifetimes (fun _ ha _ => ha) hnone hend
  have hentry : Env.OuterFramesViewFrozen (Γ.killSet Alpha) Ω :=
    Env.OuterFramesViewFrozen.of_entry hhid.ctxWf hF
      (fun p hp => hwf.bindingsWf p (Env.mem_bindings_of_mem_outFrames hp))
      (fun p hp => hwf.allLive p (Env.mem_bindings_of_mem_outFrames hp))
      (fun x v hm => hhid.2.2 x v (Env.mem_bindings_of_mem_outFrames hm)) hdet
  exact hentry.endLifetimes_of (subset_refl _) (fun z hz _ => hz) hnone hend
    hwf'.bindingsWf hall'

/-- The first two conjuncts of the framing rule after the metadata ending of a call entry,
    from the same conjuncts before it (`callee_entry_outerFramesView`). -/
theorem Env.OuterFramesViewFrozen.of_metadataEnding_entry {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ (Γ.killSet Alpha) Ω)
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hview : Env.OuterFramesViewFrozen (Γ.killSet Alpha) Ω) :
    Env.OuterFramesViewFrozen (Γ.killSet Alpha) Ω' :=
  hview.endLifetimes_of (subset_refl _) (fun _ hz _ => hz) hnone hend
    (hwf.toWellFormed.endLifetimes hnone hwf.allLive hend).bindingsWf
    (hwf.allLive.endLifetimes (fun _ ha _ => ha) hnone hend)

/-- The third conjunct of the framing rule after the metadata ending of a call entry
    (`normalize_entry`, in `freeze(Γ)`): the entry fact on the environment before the ending
    (`callee_entry_outerFramesInitsKept`), transported across the ending. Replaces, with
    `Env.OuterFramesViewFrozen.of_metadataEnding`, the outer-frame step of
    `Env.SimInvariant.of_metadataEnding`. -/
theorem Env.OuterFramesInitsKept.of_metadataEnding {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (hnone : Ω.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω')
    (hkept : Env.OuterFramesInitsKept (Γ.killSet Alpha) Ω) :
    Env.OuterFramesInitsKept (Γ.killSet Alpha) Ω' :=
  hkept.endLifetimes_of (subset_refl _) (fun _ hz _ => hz) hnone hend

end BorrowCheck.LLBCA

end
