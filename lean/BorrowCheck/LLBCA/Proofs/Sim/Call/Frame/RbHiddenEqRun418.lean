module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RbHiddenEqExit418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqHide418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqCyc418
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsReorg
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

@[expose] public section

/-! # `rb_hidden_eq` across the End's runtime cleanup, metadata End and dead-hidden cleanup (round m418B)

Proof-only (`reports/bc3-wB-m418.md`). Along `Reorg-EndLifetimes` the hidden lifetimes are kept,
so the form `Env.RbOn_m418B H` is carried for the entry's hidden lifetimes `H`:
* every rule of `DirectReorgEnd` writes leaves (dead borrows, loans), nodes keeping their children,
  a reserved borrow keeping its two initial lifetimes, or a given-back value obtained by subtyping
  (`subtypedValSequence`) from a value of the source (`Value.RbEqOn.subtypedSeq`), possibly wrapped;
  the reserved borrows consumed by an activation or a cycle disappear;
* the metadata End keeps every reserved borrow's initial lifetimes
  (`Value.EndLifetimes.resBorrow_left_m418B`);
* the dead-hidden cleanup only erases shared loans (`Read.dropDeadHidden_corr`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Value level -/

/-- A child. -/
theorem Value.RbEqOn.child_m418B {H : List Lifetime} {v c : Value} {e : PathElem}
    (h : v.RbEqOn H) (hc : v.childAt e = some c) : c.RbEqOn H :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A node whose children are one value with the form, and which is no reserved borrow. -/
theorem Value.RbEqOn.ofChild_m418B {H : List Lifetime} {new c : Value}
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, new ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hc : ∀ e c', new.childAt e = some c' → c' = c) (hcv : c.RbEqOn H) : new.RbEqOn H :=
  Value.RbEqOn.of_childAt (.of_ne hn) fun e c' he => (hc e c' he) ▸ hcv

/-- A Boolean choice of two values with the form. -/
theorem Value.RbEqOn.ite_m418B {H : List Lifetime} {b : Bool} {x y : Value}
    (hx : b = true → x.RbEqOn H) (hy : b = false → y.RbEqOn H) :
    (if b then x else y).RbEqOn H := by
  cases b with
  | true => simpa using hx rfl
  | false => simpa using hy rfl

/-- **A subtyping sequence keeps the form** (every step is a `Subtype`). -/
theorem Value.RbEqOn.subtypedSeq_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {H : List Lifetime} :
    ∀ (τs : List BC.Ty) {Λ : Finset LoanId} {v v_f : Value},
      subtypedValSequence D Δ Γ Α Λ v τs v_f → v.RbEqOn H → v_f.RbEqOn H
  | [], _, _, _, h, hv => by
      simp only [subtypedValSequence] at h
      exact h ▸ hv
  | _ :: τs, _, _, _, h, hv => by
      obtain ⟨v', hs, -, -, hrest⟩ := h
      exact Value.RbEqOn.subtypedSeq_m418B τs hrest (hv.subtype hs)

/-- A fake mutable loan around a value with the form, or the value itself. -/
theorem Value.RbEqOn.fakeOpt_m418B {H : List Lifetime} {b : Bool} {α : Option Lifetime}
    {v : Value} (hv : v.RbEqOn H) : (if b then Value.fakeMutLoan α v else v).RbEqOn H :=
  Value.RbEqOn.ite_m418B (fun _ => .ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun e c he => by
      cases e with
      | loan => simpa [Value.childAt, eq_comm] using he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he) hv)
    fun _ => hv

/-- A leaf that is no reserved borrow. -/
theorem Value.RbEqOn.leaf_m418B {H : List Lifetime} {v : Value}
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, v ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hc : ∀ e, v.childAt e = none) : v.RbEqOn H :=
  Value.RbEqOn.of_leaf (.of_ne hn) hc

/-! ### Environment level -/

theorem Env.RbOn_m418B.envRead {H : List Lifetime} {Ω : Env} {π : Path} {v : Value}
    (h : Env.RbOn_m418B H Ω) (hr : EnvRead Ω π v) : v.RbEqOn H := by
  cases hr with
  | base hl hi =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
      exact (h _ hmem).read hi

theorem Env.RbOn_m418B.envWrite {H : List Lifetime} {Ω Ω' : Env} {π : Path} {w : Value}
    (h : Env.RbOn_m418B H Ω) (hw : EnvWrite Ω π w Ω') (hwv : w.RbEqOn H) :
    Env.RbOn_m418B H Ω' := by
  cases hw with
  | base hl hW hΩ =>
      subst hΩ
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
      intro p hp
      rcases Env.mem_bindings_update_m418B hp with h' | h'
      · exact h p h'
      · exact h' ▸ (h _ hmem).write hwv hW

/-- A node rewrite keeping the children (no reserved borrow written). -/
theorem Env.RbOn_m418B.rewrite {H : List Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.RbOn_m418B H Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hc : ∀ e, old.childAt e = new.childAt e)
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, new ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f) :
    Env.RbOn_m418B H Ω' :=
  h.envWrite hw ((h.envRead hr).sameChildren hc (.of_ne hn))

/-- All `PathElem`s, for the node rewrites keeping their children. -/
macro "rb_children_m418B" : tactic =>
  `(tactic| (intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))

/-- All `PathElem`s, for the leaves. -/
macro "rb_leaf_m418B" : tactic =>
  `(tactic| (intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))

/-! ### `DirectReorgEnd` -/

/-- **The form across one step of the End's runtime cleanup.** -/
theorem DirectReorgEnd.rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime} {Ω Ω' : Env}
    (hs : DirectReorgEnd D Δ Γ Ω Ω') (h : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω' := by
  cases hs with
  | @deadMutBorrow π α τ_p_0 τ_p τ_c_0 τ_c v? hr hw =>
      refine h.rewrite hr hw (fun e => ?_) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
      cases v? with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | pinnedMutBorrowReset hr _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | @deadShrBorrow π α τ₀ τ v? hr hw =>
      refine h.rewrite hr hw (fun e => ?_) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
      cases v? with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some w => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | shrBorrowKeep hr _ _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | shrBorrowKill _ _ hw =>
      exact h.envWrite hw (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B))
  | shrLoan hr _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | mutBorrowKeep hr _ _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | mutBorrowKill hb _ _ _ _ hw₁ _ _ hseq hw₂ =>
      have hvc := (h.envRead hb).child_m418B (e := .deref) rfl
      have h₁ := h.envWrite hw₁ (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B))
      exact h₁.envWrite hw₂ (Value.RbEqOn.subtypedSeq_m418B _ hseq hvc).fakeOpt_m418B
  | virtualMutLoan hl _ _ _ _ hseq hw =>
      have hvc := (h.envRead hl).child_m418B (e := .loan) rfl
      exact h.envWrite hw (Value.RbEqOn.fakeOpt_m418B (b := true)
        (Value.RbEqOn.subtypedSeq_m418B _ hseq hvc))
  | fakeMutLoan hr _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | cyclicMutBorrowKeep hr hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | cyclicMutLoan hr _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | mutBorrowCyclic hb _ _ _ hW hw =>
      have hvc := (h.envRead hb).child_m418B (e := .deref) rfl
      have hvc' := hvc.write (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B)) hW
      exact h.envWrite hw (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c he => by
          cases e with
          | cycle => simpa [Value.childAt, eq_comm] using he
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at he) hvc')
  | pinnedMutBorrowKill hb _ _ _ _ hw₁ _ _ hseq hw₂ =>
      have hvc := (h.envRead hb).child_m418B (e := .deref) rfl
      have h₁ := h.envWrite hw₁ (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B))
      exact h₁.envWrite hw₂ (Value.RbEqOn.subtypedSeq_m418B _ hseq hvc).fakeOpt_m418B
  | pinnedMutBorrowCyclic hb _ _ _ hW hw =>
      have hvc := (h.envRead hb).child_m418B (e := .deref) rfl
      have hvc' := hvc.write (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B)) hW
      exact h.envWrite hw (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c he => by
          cases e with
          | cycle => simpa [Value.childAt, eq_comm] using he
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at he) hvc')
  | cyclicMutBorrow hb _ _ hw₁ _ _ hseq hw₂ =>
      have hvc := (h.envRead hb).child_m418B (e := .cycle) rfl
      have h₁ := h.envWrite hw₁ (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B))
      exact h₁.envWrite hw₂ (Value.RbEqOn.subtypedSeq_m418B _ hseq hvc).fakeOpt_m418B
  | resBorrowKeep hr _ _ hw =>
      have hn := (h.envRead hr).node
      refine h.envWrite hw (.of_leaf ?_ (by rb_leaf_m418B))
      intro r l x y z w u v s t he hh
      simp only [Value.resBorrow.injEq] at he
      obtain ⟨-, -, h₁, -, -, -, h₂, -, -, -⟩ := he
      rw [← h₂] at hh
      rw [← h₁, ← h₂]
      exact hn _ _ _ _ _ _ _ _ _ _ rfl hh
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl _ _ _ _ _ hseq hvb hvb' _ _ hvl hvl' hvl'' hw₁ hw₂ =>
      have hvc := (h.envRead hl).child_m418B (e := .loan) rfl
      have hvp := Value.RbEqOn.subtypedSeq_m418B _ hseq hvc
      subst hvb hvb' hvl hvl' hvl''
      have hfml : ∀ (b : Bool) (α : Option Lifetime) (x : Value), x.RbEqOn H →
          (if b then Value.fakeMutLoan α x else x).RbEqOn H := fun _ _ _ hx => hx.fakeOpt_m418B
      have harl : ∀ (b : Bool) (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
          (τ_f : BC.Ty) (x : Value), x.RbEqOn H →
          (if b then Value.activatedResLoan α τ_p τ_c β τ_f x else x).RbEqOn H := by
        intro b α τ_p τ_c β τ_f x hx
        cases b with
        | false => simpa using hx
        | true =>
            simp only [if_true]
            refine Value.RbEqOn.of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
            intro e c he
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at he
                exact he ▸ hx
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
      have h₁ := h.envWrite hw₁ (harl _ _ _ _ _ _ _ (hfml _ _ _
        (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (by rb_leaf_m418B))))
      have hmb : (Value.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).RbEqOn H := by
        refine Value.RbEqOn.of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
        intro e c he
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at he
            exact he ▸ hvp
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
      refine h₁.envWrite hw₂ ?_
      cases res_b with
      | false => simpa using hmb
      | true =>
          simp only [if_true]
          refine Value.RbEqOn.of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
          intro e c he
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at he
              exact he ▸ hmb
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl _ _ hvb hvb' hW _ _ hvl hvl' hvl'' hw =>
      have hvc := (h.envRead hl).child_m418B (e := .loan) rfl
      subst hvb hvb' hvl hvl' hvl''
      have hcrb : (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).RbEqOn H :=
        .leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (by rb_leaf_m418B)
      have hb' : (if res_b then Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b
          τ_f_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
          else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).RbEqOn H := by
        cases res_b with
        | false => simpa using hcrb
        | true =>
            simp only [if_true]
            refine Value.RbEqOn.of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
            intro e c he
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at he
                exact he ▸ hcrb
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
      have hvc' := hvc.write hb' hW
      have hcrl : (Value.cyclicResLoan vis' ℓ Α_c β₀ β'_l τ_f_l τ_s_l v'_c).RbEqOn H := by
        refine Value.RbEqOn.of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
        intro e c he
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at he
            exact he ▸ hvc'
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
      have hl' := Value.RbEqOn.fakeOpt_m418B (b := vis && β_l.isNone) (α := none) hcrl
      refine h.envWrite hw ?_
      cases res_l with
      | false => simpa using hl'
      | true =>
          simp only [if_true]
          refine Value.RbEqOn.of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
          intro e c he
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at he
              exact he ▸ hl'
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  | cyclicResBorrow hl _ _ _ _ hseq hw₁ hw₂ =>
      have hvc := (h.envRead hl).child_m418B (e := .loan) rfl
      have h₁ := h.envWrite hw₁ (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B))
      exact h₁.envWrite hw₂ (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c he => by
          cases e with
          | deref => simpa [Value.childAt, eq_comm] using he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at he)
        (Value.RbEqOn.subtypedSeq_m418B _ hseq hvc))
  | cyclicResBorrowMutReturn hl _ _ hW hseq₁ _ _ hseq₂ _ hvf hw =>
      have hvc := (h.envRead hl).child_m418B (e := .loan) rfl
      have hvc' := hvc.write (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (by rb_leaf_m418B)) hW
      subst hvf
      exact h.envWrite hw (Value.RbEqOn.subtypedSeq_m418B _ hseq₂
        (Value.RbEqOn.subtypedSeq_m418B _ hseq₁ hvc')).fakeOpt_m418B
  | cyclicResBorrowKeep hr _ _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | activatedResBorrow hr _ _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | resLoanKeep hr _ _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | activatedResLoan hr _ _ hw =>
      exact h.rewrite hr hw (by rb_children_m418B) fun _ _ _ _ _ _ _ _ _ _ he => by cases he
  | enlargeCyclicSets he =>
      have heq := he.cyclicSetsEq
      intro p hp P res ℓ a₀ α τ_p τs b₀ β g f hr hh
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      have hr' : EnvRead Ω' ⟨i, P⟩ (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f) :=
        .base (by simp [Env.lookup, hi]) hr
      obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hr' heq.symm
      have hx' : x = .resBorrow res ℓ a₀ α τ_p τs b₀ β g f :=
        Value.eraseCyclicSets_eq_resBorrow_m418B (by rw [← hex]; rfl)
      subst hx'
      exact (h.envRead hx) [] res ℓ a₀ α τ_p τs b₀ β g f (.base rfl rfl) hh

/-- The form along the checked runtime cleanup. -/
theorem ReorgEnd.Checked.rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime}
    {Ω Ω' : Env} (hrun : ReorgEnd.Checked D Δ Γ Ω Ω') (h : Env.RbOn_m418B H Ω) :
    Env.RbOn_m418B H Ω' := by
  induction hrun with
  | refl => exact h
  | tail _ hlast ih => exact hlast.2.2.1.rb_m418B ih

/-- The form along the ending of the hard shared borrows (dead shared borrows written). -/
theorem ShrEnvEnd.rb_m418B {Γ : BC.LftCtx} {H : List Lifetime} {Ω Ω' : Env}
    (hs : ShrEnvEnd Γ Ω Ω') (h : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω' := by
  induction hs with
  | refl => exact h
  | tail _ hst ih =>
      cases hst with
      | kill _ _ hw =>
          exact ih.envWrite hw (.leaf_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
            (by rb_leaf_m418B))

/-! ### The metadata End and the dead-hidden cleanup -/

/-- A value ending as a reserved borrow was a reserved borrow with the same initial lifetimes. -/
theorem Value.EndLifetimes.resBorrow_left_m418B {Ξ : BC.LftCtx} {v : Value} {res_b : Bool}
    {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime} {p g f : BC.Ty} {ts : List BC.Ty}
    (h : v.EndLifetimes D Ξ (.resBorrow res_b ℓ a₀ α p ts b₀ β g f)) :
    ∃ p₀ ts₀ g₀ f₀, v = .resBorrow res_b ℓ a₀ α p₀ ts₀ b₀ β g₀ f₀ := by
  cases h with
  | ifThenElse hs ht => cases ht
  | resBorrow hs ht =>
      cases ht
      exact ⟨_, _, _, _, hs⟩
  | var hs ht | lit hs ht | tuple hs ht | mutLoan hs ht | mutBorrow hs ht
  | deadMutBorrowNone hs ht | deadMutBorrowSome hs ht | cyclicMutLoan hs ht | cyclicMutBorrow hs ht
  | pinnedMutBorrow hs ht
  | virtualMutLoan hs ht | fakeMutLoan hs ht | shrLoan hs ht | shrBorrow hs ht
  | deadShrBorrowNone hs ht | deadShrBorrowSome hs ht | resLoan hs ht
  | activatedResLoan hs ht | activatedResBorrow hs ht | cyclicResLoan hs ht | cyclicResBorrow hs ht
  | box hs ht | adt hs ht | cons hs ht | variants hs ht | botNone hs ht | botSome hs ht
  | fnPtr hs ht => cases ht

/-- **The metadata End keeps the form.** -/
theorem Value.RbEqOn.endLifetimes_m418B {Γ : BC.LftCtx} {H : List Lifetime} {v v' : Value}
    (hv : v.RbEqOn H) (h : Value.EndLifetimes D Γ v v') : v'.RbEqOn H := by
  refine hv.back fun P res ℓ a₀ α τ_p τs b₀ β g f hr => ?_
  obtain ⟨r, hr₀, hrel⟩ := Value.EndLifetimes.read_back_tu P h hr
  obtain ⟨p₀, ts₀, g₀, f₀, rfl⟩ := hrel.resBorrow_left_m418B
  exact ⟨P, res, ℓ, α, p₀, ts₀, β, g₀, f₀, hr₀⟩

theorem List.Forall₂.mem_right_m418B {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, _, hy => by cases hy
  | _, _, .cons hr ht, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨_, List.mem_cons_self .., hr⟩
      · obtain ⟨x, hx, hxy⟩ := List.Forall₂.mem_right_m418B ht y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem Env.RbOn_m418B.endLifetimes {Γ : BC.LftCtx} {H : List Lifetime} {Ω Ω' : Env}
    (h : Env.RbOn_m418B H Ω) (hE : Env.EndLifetimes D Γ Ω Ω') : Env.RbOn_m418B H Ω' := by
  intro p' hp'
  obtain ⟨p, hp, -, hrel⟩ := List.Forall₂.mem_right_m418B hE.2.1 p' hp'
  exact (h p hp).endLifetimes_m418B hrel

/-- A value whose dead-hidden cleanup is a reserved borrow, and which is no erased loan, is that
    reserved borrow. -/
theorem Value.dropDeadHidden_eq_resBorrow_m418B {u : Value} {res : Bool} {ℓ : LoanId}
    {a₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty} {b₀ : Lifetime} {β : Option Lifetime}
    {g f : BC.Ty} (he : u.dropDeadHidden = .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hn : ∀ ℓ' w, u ≠ .shrLoan false ℓ' none w) :
    u = .resBorrow res ℓ a₀ α τ_p τs b₀ β g f := by
  cases u with
  | resBorrow => simpa only [Value.dropDeadHidden] using he
  | shrLoan vis ℓ' γ w =>
      cases vis with
      | true => simp [Value.dropDeadHidden] at he
      | false =>
          cases γ with
          | none => exact absurd rfl (hn ℓ' w)
          | some a => simp [Value.dropDeadHidden] at he
  | deadMutBorrow _ _ _ _ _ o => cases o <;> simp [Value.dropDeadHidden] at he
  | deadShrBorrow _ _ _ o => cases o <;> simp [Value.dropDeadHidden] at he
  | bot o _ => cases o <;> simp [Value.dropDeadHidden] at he
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse =>
      simp [Value.dropDeadHidden] at he

/-- **The dead-hidden cleanup keeps the form.** -/
theorem Value.RbEqOn.dropDeadHidden_m418B {H : List Lifetime} {v : Value} (hv : v.RbEqOn H) :
    v.dropDeadHidden.RbEqOn H := by
  refine hv.back fun P res ℓ a₀ α τ_p τs b₀ β g f hr => ?_
  obtain ⟨Q', u', hr', -, hu⟩ := Read.dropDeadHidden_corr P hr
  rcases hu with hu | ⟨hu, hn⟩
  · exact ⟨Q', res, ℓ, α, τ_p, τs, β, g, f, hu ▸ hr'⟩
  · have := Value.dropDeadHidden_eq_resBorrow_m418B hu.symm hn
    subst this
    exact ⟨Q', res, ℓ, α, τ_p, τs, β, g, f, hr'⟩

theorem Env.RbOn_m418B.dropDeadHidden {H : List Lifetime} {Ω : Env} (h : Env.RbOn_m418B H Ω) :
    Env.RbOn_m418B H Ω.dropDeadHidden := by
  intro p hp
  rw [Env.bindings_dropDeadHidden] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h q hq).dropDeadHidden_m418B

/-! ### The post-phase walk -/

/-- A field replaced in a folded value (with any header) keeps the form. -/
theorem Value.RbEqOn.adtSet_m418B {H : List Lifetime} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {f' : Value}
    (hK : (Value.adt T n false h τs vs ηs ζ φ).RbEqOn H) (hf : f'.RbEqOn H) :
    (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).RbEqOn H := by
  refine .of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => ?_
  cases e with
  | field j =>
      simp only [Value.childAt] at he
      by_cases hj : j = k
      · subst hj
        rw [List.getElem?_set_self'] at he
        obtain ⟨w, -, hwc⟩ := Option.map_eq_some_iff.mp he
        rw [← hwc]
        exact hf
      · rw [List.getElem?_set_ne (Ne.symm hj)] at he
        exact hK.child_m418B (e := .field j) (by simpa [Value.childAt] using he)
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at he

/-- The field `k` of a folded value. -/
theorem Value.RbEqOn.field_m418B {H : List Lifetime} {T : String} {n : Nat} {c : Bool}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hK : (Value.adt T n c h τs vs ηs ζ φ).RbEqOn H) : vs[k].RbEqOn H :=
  hK.child_m418B (e := .field k) (by simp [Value.childAt, hk])

/-- **A wrap below a chain of folded values keeps the form.** -/
theorem Value.RaiseWrap.rbEqOn_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {H : List Lifetime} {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : K.RbEqOn H → K'.RbEqOn H := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hvk := hK.field_m418B hk
      exact hK.adtSet_m418B (hvk.write (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c he => by
          cases e with
          | bot => simpa [Value.childAt, eq_comm] using he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
        (hvk.read hrc)) hwP)
  | leafVml hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hvk := hK.field_m418B hk
      exact hK.adtSet_m418B (hvk.write (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c he => by
          cases e with
          | loan => simpa [Value.childAt, eq_comm] using he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he)
        (hvk.read hrc)) hwP)
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hvk := hK.field_m418B hk
      exact hK.adtSet_m418B (hvk.write ((hvk.read hrc).sameChildren (by rb_children_m418B)
        (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he)) hwP)
  | leafArl hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hvk := hK.field_m418B hk
      exact hK.adtSet_m418B (hvk.write (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c he => by
          cases e with
          | loan => simpa [Value.childAt, eq_comm] using he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he)
        (hvk.read hrc)) hwP)
  | step hk _ _ _ _ _ hR _ hW _ _ _ ih =>
      intro hK
      have hvk := hK.field_m418B hk
      exact hK.adtSet_m418B (hvk.write (ih (hvk.read hR)) hW)

/-- **A raise chain ending in a Dead-Right leaf keeps the form.** -/
theorem Value.RaiseDR_m385I.rbEqOn_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {H : List Lifetime} {K K' C : Value} {P : PathElems}
    (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    K.RbEqOn H → K'.RbEqOn H := by
  induction h with
  | leafDR hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hvk := hK.field_m418B hk
      exact hK.adtSet_m418B (hvk.write (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e c he => by
          cases e with
          | bot => simpa [Value.childAt, eq_comm] using he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
        (hvk.read hrc)) hwP)
  | step hk _ _ _ _ _ hR _ hW _ ih =>
      intro hK
      have hvk := hK.field_m418B hk
      exact hK.adtSet_m418B (hvk.write (ih (hvk.read hR)) hW)
  | arbLeaf _ _ _ _ hrc hwP =>
      intro hK
      have hvk := hK.read Read.arbLoan_m428B
      refine .ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => ?_)
        (hvk.write (.ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
          (fun e c he => by
            cases e with
            | bot => simpa [Value.childAt, eq_comm] using he
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he)
          (hvk.read hrc)) hwP)
      cases e with
      | loan => simpa [Value.childAt, eq_comm] using he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  | arbStep _ _ _ _ hR _ hW _ ih =>
      intro hK
      have hvk := hK.read Read.arbLoan_m428B
      refine .ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => ?_)
        (hvk.write (ih (hvk.read hR)) hW)
      cases e with
      | loan => simpa [Value.childAt, eq_comm] using he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  | arbLeafA _ _ _ _ _ hrc hleaf hwP =>
      intro hK
      have hvk := hK.read Read.arbLoan_m428B
      refine .ofChild_m418B (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun e c he => ?_)
        (hvk.write ((hleaf.actLeaf (D := D) (Δ := Δ) (Γh := Γ)).rbEqOn_m507A (hvk.read hrc)) hwP)
      cases e with
      | loan => simpa [Value.childAt, eq_comm] using he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he

/-- A root update by a write whose new node has the form when the old one has. -/
theorem Env.RbOn_m418B.updateRoot {H : List Lifetime} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out old new : Value} {W : PathElems} (h : Env.RbOn_m418B H Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root W old) (hw : Write root W new out)
    (hnew : old.RbEqOn H → new.RbEqOn H) : Env.RbOn_m418B H (Ω.update i out) := by
  have hroot : root.RbEqOn H := h (b, root) (List.mem_of_getElem? hget)
  intro p hp
  rcases Env.mem_bindings_update_m418B hp with h' | h'
  · exact h p h'
  · exact h' ▸ hroot.write (hnew (hroot.read hr)) hw

/-- **The form across a step of the post-phase walk** (W, gated DEAD-RIGHT-F, ARL-LIFT, AW,
    RAISE-DR). -/
theorem Env.PostWalkStep.rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {H : List Lifetime} {Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (h : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω' := by
  rcases hs with hW | ⟨i, hfd, -⟩ | hAL | hAW | hRD | hFF | hRC
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
      -, -, -, -, -, -, -, hwK, rfl, -⟩ := hW
    exact h.updateRoot hget hrK hwK hrw.rbEqOn_m418B
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
      β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    exact h.updateWrap hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => by
      cases e with
      | bot => simpa [Value.childAt, eq_comm] using he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p', τ_c',
      X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, hsub, -, -, -, -, -, -, rfl, -⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrN hwP
    exact h.updateRoot hget hr hw fun ho => ho.subtype hsub
  · obtain ⟨-, π, n, d, hr, hw, hdw, -⟩ := hAW
    have hn := h.envRead hr
    exact h.envWrite hw (hdw.rbEqOn_m507A hn)
  · obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, -, hrK, hwK, hRD, -, rfl, -⟩ := hRD
    exact h.updateRoot hget hrK hwK hRD.rbEqOn_m418B
  · /- round m605B: FF-NORM keeps the reserved borrows' initial lifetimes -/
    obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, -, -, hrK, hwK, -, -, hlr,
      -, -, -, -, -, rfl⟩ := hFF
    exact h.updateRoot hget hrK hwK (Env.PostWalkStepFF_m605B.rbEqOn_m605B hlr)
  · /- round m620A: RC-W keeps the reserved borrows' initial lifetimes (its conjunct) -/
    obtain ⟨i, x, root, out, hget, hrb, rfl⟩ := hRC.rbData
    exact h.updateRoot hget (.base rfl rfl) (.base rfl rfl) (hrb H)

/-- The form along the post-phase walk. -/
theorem Env.postWalk_rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {H : List Lifetime} {Ω Ω_w : Env}
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (h : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω_w := by
  induction hwalk with
  | refl => exact h
  | tail _ hs ih => exact hs.rb_m418B ih

end BorrowCheck.LLBCA

end
