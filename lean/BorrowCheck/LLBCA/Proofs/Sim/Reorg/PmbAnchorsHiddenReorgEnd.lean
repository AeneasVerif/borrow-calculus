module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenRename
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd

/-!
# `Env.PmbAnchorsHidden` along every single `ReorgEnd` step

Proof-only (`reports/bc3-hcs-design-v17.md` R27.10 §3, `PmbAnchorsHidden.reorgEndStep`). The conjunct
holds at every state of an End trace: each single `ReorgEnd` step keeps it in the killed context
`kill(Γ, Α)`, with `hidden_wf_end(Γ, Α, Ω)` at the source of the step
(`Env.PmbAnchorsHidden.reorgEndStep`).

* The resets rewrite a header and keep the content.
* The give-backs (`-MutableBorrow-Kill`, `-PinnedMutableBorrow-Kill`, `-VirtualMutableLoan`,
  `-CyclicMutableBorrow`, `-ReservedBorrow-Activate`, `-CyclicReservedBorrow`,
  `-CyclicReservedBorrow-MutReturn`) write a value obtained by subtyping (`subtypedValSequence`)
  from the content of the ended container. Its pinned mutable borrows are the content's
  (`subtypedValSequence.pmbAnchorsHidden`, via `Subtype.pmbExactOrigins`), and its fold anchors
  are dead in the killed context: the content's are (`Value.MovedContainer.anchorsDead`, from the
  contained fold anchors of `hidden_wf_end`, which reach below bottoms: on a bottom-free path they
  are the binding's dead anchors, inside a bottom payload they are dead in `kill(Γ^Ω, α₀)` for the
  dying `α₀`, i.e. in the killed context), and subtyping keeps dead anchors
  (`subtypedValSequence.anchors`).
* The cyclic conversions write a cyclic loan (a leaf) inside the content.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Helpers -/

/-- A subtyped sequence keeps the value-level form (its pinned mutable borrows are those of its
    source, `Subtype.pmbExactOrigins`). -/
theorem subtypedValSequence.pmbAnchorsHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {G : Lifetime → Prop} {K : BC.LftCtx} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty}
    {v_f : Value},
    subtypedValSequence D Δ Γ Α Λ v τs v_f →
      Value.PmbAnchorsHiddenG G K v → Value.PmbAnchorsHiddenG G K v_f
  | _, _, [], _, h => h ▸ id
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩ =>
      fun h => subtypedValSequence.pmbAnchorsHidden hrest (h.subtype hs)

/-- A node that is not a pinned mutable borrow, whose children have the value-level form, has
    it. -/
theorem Value.PmbAnchorsHiddenG.of_children {G : Lifetime → Prop} {K : BC.LftCtx} {v : Value}
    (hroot : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, v ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (hch : ∀ e c, v.childAt e = some c → Value.PmbAnchorsHiddenG G K c) :
    Value.PmbAnchorsHiddenG G K v := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
  cases Q with
  | nil => exact absurd (Read.det (Read.base rfl rfl) hr) (hroot ℓ α₀ β τ_p_0 τ_p τ_c u)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hch e c hc Q ℓ α₀ β τ_p_0 τ_p τ_c u hrc hα

/-- `Value.PmbAnchorsHiddenG.of_children` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.of_children {K : BC.LftCtx} {v : Value}
    (hroot : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, v ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (hch : ∀ e c, v.childAt e = some c → Value.PmbAnchorsHidden K c) :
    Value.PmbAnchorsHidden K v :=
  Value.PmbAnchorsHiddenG.of_children hroot hch

/-- A fake mutable loan has the value-level form of its content. -/
theorem Value.PmbAnchorsHiddenG.fakeMutLoan {G : Lifetime → Prop} {K : BC.LftCtx}
    {α : Option Lifetime} {v : Value}
    (h : Value.PmbAnchorsHiddenG G K v) : Value.PmbAnchorsHiddenG G K (.fakeMutLoan α v) :=
  Value.PmbAnchorsHiddenG.of_children (by intros; simp) fun e c hc => by
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact h
    | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `Value.PmbAnchorsHiddenG.fakeMutLoan` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.fakeMutLoan {K : BC.LftCtx} {α : Option Lifetime} {v : Value}
    (h : Value.PmbAnchorsHidden K v) : Value.PmbAnchorsHidden K (.fakeMutLoan α v) :=
  Value.PmbAnchorsHiddenG.fakeMutLoan h

/-- A value written at a loan position by a give-back, possibly behind a fake mutable loan. -/
theorem Value.PmbAnchorsHiddenG.ite_fake {G : Lifetime → Prop} {K : BC.LftCtx} {c : Bool}
    {α : Option Lifetime}
    {v : Value} (h : Value.PmbAnchorsHiddenG G K v) :
    Value.PmbAnchorsHiddenG G K (if c then .fakeMutLoan α v else v) := by
  cases c with
  | true => exact h.fakeMutLoan
  | false => exact h

/-- `Value.PmbAnchorsHiddenG.ite_fake` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.ite_fake {K : BC.LftCtx} {c : Bool} {α : Option Lifetime}
    {v : Value} (h : Value.PmbAnchorsHidden K v) :
    Value.PmbAnchorsHidden K (if c then .fakeMutLoan α v else v) :=
  Value.PmbAnchorsHiddenG.ite_fake h

/-- Dead fold anchors of a value written at a loan position, possibly behind a fake mutable
    loan. -/
theorem Value.AnchorsDead.ite_fake {K : BC.LftCtx} {c : Bool} {α : Option Lifetime}
    {v : Value} (h : v.AnchorsDead K) : (if c then Value.fakeMutLoan α v else v).AnchorsDead K := by
  cases c with
  | true => exact h
  | false => exact h

/-- A node with the children of a pinned mutable borrow, its initial lifetime kept. -/
theorem Value.PmbAnchorsHiddenG.pinnedMutBorrow_header {G : Lifetime → Prop} {K : BC.LftCtx}
    {ℓ ℓ' : LoanId}
    {α₀ : Lifetime} {β β' : Option Lifetime} {τ_p_0 τ_p τ_c σ_p_0 σ_p σ_c : BC.Ty} {v : Value}
    (h : Value.PmbAnchorsHiddenG G K (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v)) :
    Value.PmbAnchorsHiddenG G K (.pinnedMutBorrow ℓ' α₀ β' σ_p_0 σ_p σ_c v) := by
  intro Q ℓ'' α₀' β'' τ_p_0' τ_p' τ_c' u hread hα
  cases Q with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      injection heq with _ h₂ _ _ _ _ h₇
      subst h₂ h₇
      exact h [] ℓ _ β τ_p_0 τ_p τ_c _ (Read.base rfl rfl) hα
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hread
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h (.deref :: Q) ℓ'' α₀' β'' τ_p_0' τ_p' τ_c' u
            (Read.pinnedMutBorrow rfl rfl hrc) hα
      | var | loan | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `Value.PmbAnchorsHiddenG.pinnedMutBorrow_header` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.pinnedMutBorrow_header {K : BC.LftCtx} {ℓ ℓ' : LoanId}
    {α₀ : Lifetime} {β β' : Option Lifetime} {τ_p_0 τ_p τ_c σ_p_0 σ_p σ_c : BC.Ty} {v : Value}
    (h : Value.PmbAnchorsHidden K (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v)) :
    Value.PmbAnchorsHidden K (.pinnedMutBorrow ℓ' α₀ β' σ_p_0 σ_p σ_c v) :=
  Value.PmbAnchorsHiddenG.pinnedMutBorrow_header h

/-- The loan shells written by `ReorgEnd-ReservedBorrow-Activate` and
    `ReorgEnd-ReservedBorrow-Cyclic` at the reserved loan: an (activated) reserved loan wrapping a
    (fake) loan around `v`. -/
theorem Value.PmbAnchorsHiddenG.activatedResLoan {G : Lifetime → Prop} {K : BC.LftCtx}
    {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {v : Value} (h : Value.PmbAnchorsHiddenG G K v) :
    Value.PmbAnchorsHiddenG G K (.activatedResLoan α τ_p τ_c β τ_f v) :=
  Value.PmbAnchorsHiddenG.of_children (by intros; simp) fun e c hc => by
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact h
    | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `Value.PmbAnchorsHiddenG.activatedResLoan` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.activatedResLoan {K : BC.LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {v : Value} (h : Value.PmbAnchorsHidden K v) :
    Value.PmbAnchorsHidden K (.activatedResLoan α τ_p τ_c β τ_f v) :=
  Value.PmbAnchorsHiddenG.activatedResLoan h

theorem Value.PmbAnchorsHiddenG.activatedResBorrow {G : Lifetime → Prop} {K : BC.LftCtx}
    {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v : Value} (h : Value.PmbAnchorsHiddenG G K v) :
    Value.PmbAnchorsHiddenG G K (.activatedResBorrow α τ_p β τ_f v) :=
  Value.PmbAnchorsHiddenG.of_children (by intros; simp) fun e c hc => by
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact h
    | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `Value.PmbAnchorsHiddenG.activatedResBorrow` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.activatedResBorrow {K : BC.LftCtx} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v : Value} (h : Value.PmbAnchorsHidden K v) :
    Value.PmbAnchorsHidden K (.activatedResBorrow α τ_p β τ_f v) :=
  Value.PmbAnchorsHiddenG.activatedResBorrow h

theorem Value.PmbAnchorsHiddenG.mutBorrow {G : Lifetime → Prop} {K : BC.LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value} (h : Value.PmbAnchorsHiddenG G K v) :
    Value.PmbAnchorsHiddenG G K (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) :=
  Value.PmbAnchorsHiddenG.of_children (by intros; simp) fun e c hc => by
    cases e with
    | deref =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact h
    | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `Value.PmbAnchorsHiddenG.mutBorrow` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.mutBorrow {K : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value} (h : Value.PmbAnchorsHidden K v) :
    Value.PmbAnchorsHidden K (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) :=
  Value.PmbAnchorsHiddenG.mutBorrow h

theorem Value.PmbAnchorsHiddenG.cyclicMutBorrow {G : Lifetime → Prop} {K : BC.LftCtx} {ℓ : LoanId}
    {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (h : Value.PmbAnchorsHiddenG G K v) :
    Value.PmbAnchorsHiddenG G K (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) :=
  Value.PmbAnchorsHiddenG.of_children (by intros; simp) fun e c hc => by
    cases e with
    | cycle =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact h
    | var | loan | deref | bot | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `Value.PmbAnchorsHiddenG.cyclicMutBorrow` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.cyclicMutBorrow {K : BC.LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (h : Value.PmbAnchorsHidden K v) :
    Value.PmbAnchorsHidden K (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) :=
  Value.PmbAnchorsHiddenG.cyclicMutBorrow h

theorem Value.PmbAnchorsHiddenG.cyclicResLoan {G : Lifetime → Prop} {K : BC.LftCtx} {vis : Bool}
    {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
    (h : Value.PmbAnchorsHiddenG G K v) :
    Value.PmbAnchorsHiddenG G K (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) :=
  Value.PmbAnchorsHiddenG.of_children (by intros; simp) fun e c hc => by
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact h
    | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc

/-- `Value.PmbAnchorsHiddenG.cyclicResLoan` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Value.PmbAnchorsHidden.cyclicResLoan {K : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value}
    (h : Value.PmbAnchorsHidden K v) :
    Value.PmbAnchorsHidden K (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) :=
  Value.PmbAnchorsHiddenG.cyclicResLoan h

/-! ### Give-backs -/

/-- **A give-back keeps the fixed-context form** (`PmbAnchorsHidden.giveBack`): the container `c`
    at `π_b` is overwritten by a leaf, and the value `v_f`, obtained by subtyping from the content
    `v_c` of `c`, is written at the loan position `π_l`. The pinned mutable borrows of `v_f` are
    those of `v_c` (`subtypedValSequence.pmbAnchorsHidden`), so the value-level form of `v_f` comes
    from the source environment. The write below a pinned borrow needs `v_f`'s fold anchors dead,
    i.e. `v_c`'s (`hd`): in the End phase they are, by the contained fold anchors of
    `hidden_wf_end` (`Value.MovedContainer.anchorsDead`): along a bottom-free path they are the
    binding's dead anchors, inside a bottom payload they are dead in `kill(K, α₀)` for the dying
    initial lifetime `α₀`, which is `K`. -/
theorem Env.PmbAnchorsHiddenGIn.giveBack {Δ : TyVarCtx} {Γ' K : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {τs : List BC.Ty} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {e : PathElem}
    {c nt_b old_l v_c v_f : Value} (h : Env.PmbAnchorsHiddenGIn G K Ω)
    (hb : EnvRead Ω π_b c) (hc : c.childAt e = some v_c) (hw₀ : EnvWrite Ω π_b nt_b Ω₁)
    (hroot_b : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, nt_b ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (hch_b : ∀ e, nt_b.childAt e = none) (hnd_b : nt_b.AnchorsDead K)
    (hl : EnvRead Ω₁ π_l old_l) (hw₁ : EnvWrite Ω₁ π_l v_f Ω')
    (hseq : subtypedValSequence D Δ Γ' Α Λ v_c τs v_f) (hd : v_c.AnchorsDead K) :
    Env.PmbAnchorsHiddenGIn G K Ω' :=
  have hvc : Value.PmbAnchorsHiddenG G K v_c :=
    (h.envRead hb).read (Read.cons_iff.mpr ⟨v_c, hc, Read.base rfl rfl⟩)
  have h₁ := h.envWrite hw₀ hb (Value.PmbAnchorsHiddenG.of_leaf hroot_b hch_b) (fun _ _ => hnd_b)
  h₁.envWrite hw₁ hl (hseq.pmbAnchorsHidden hvc) (fun _ _ => hseq.anchors hd)

/-- `Env.PmbAnchorsHiddenGIn.giveBack` at the guard of `Value.PmbAnchorsHidden`. -/
theorem Env.PmbAnchorsHiddenIn.giveBack {Δ : TyVarCtx} {Γ' K : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {τs : List BC.Ty} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {e : PathElem}
    {c nt_b old_l v_c v_f : Value} (h : Env.PmbAnchorsHiddenIn K Ω)
    (hb : EnvRead Ω π_b c) (hc : c.childAt e = some v_c) (hw₀ : EnvWrite Ω π_b nt_b Ω₁)
    (hroot_b : ∀ ℓ α₀ β τ_p_0 τ_p τ_c u, nt_b ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
    (hch_b : ∀ e, nt_b.childAt e = none) (hnd_b : nt_b.AnchorsDead K)
    (hl : EnvRead Ω₁ π_l old_l) (hw₁ : EnvWrite Ω₁ π_l v_f Ω')
    (hseq : subtypedValSequence D Δ Γ' Α Λ v_c τs v_f) (hd : v_c.AnchorsDead K) :
    Env.PmbAnchorsHiddenIn K Ω' :=
  Env.PmbAnchorsHiddenGIn.giveBack h hb hc hw₀ hroot_b hch_b hnd_b hl hw₁ hseq hd

/-! ### One `ReorgEnd` step -/

/-- **Every single `ReorgEnd` step keeps `Env.PmbAnchorsHiddenGIn`** in the killed context
    `kill(Γ, Α)^Ω`, for every guard `G` (the write obligations do not depend on it), given
    `hidden_wf_end(Γ, Α, Ω)` at its source and a step context `Ξ` with the live lifetimes of
    `kill(Γ, Α)^Ω`. -/
theorem Env.PmbAnchorsHiddenGIn.reorgEndStep {G : Lifetime → Prop} {Δ : TyVarCtx}
    {Ξ Γ : BC.LftCtx} {Α : Finset Lifetime} {Ω Ω' : Env}
    (hK : ∀ x, x ∈ Ξ.live ↔ x ∈ (Env.hctx (Γ.kill Α) Ω).live)
    (hwf : Env.HiddenWfEnd Γ Α Ω) (hstep : DirectReorgEnd D Δ Ξ Ω Ω')
    (hin : Env.PmbAnchorsHiddenGIn G (Env.hctx (Γ.kill Α) Ω) Ω) :
    Env.PmbAnchorsHiddenGIn G (Env.hctx (Γ.kill Α) Ω) Ω' := by
  have hdK : ∀ {a : Option Lifetime}, BC.LftDead Ξ a → BC.LftDead (Env.hctx (Γ.kill Α) Ω) a :=
    fun ha => by
      cases ha with
      | dead hα_eq hn => exact .dead hα_eq fun hl => hn ((hK _).mpr hl)
      | emptyDead h => exact .emptyDead h
  have hallC := hwf.2.2.2.2
  have hsame : ∀ {π : Path} {old nt : Value}, EnvRead Ω π old → EnvWrite Ω π nt Ω' →
      (∀ e, nt.childAt e = old.childAt e) →
      (∀ ℓ α₀ β τ_p_0 τ_p τ_c u, nt ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) →
      (old.AnchorsDead (Env.hctx (Γ.kill Α) Ω) → nt.AnchorsDead (Env.hctx (Γ.kill Α) Ω)) →
      Env.PmbAnchorsHiddenGIn G (Env.hctx (Γ.kill Α) Ω) Ω' := fun hr hw hch hroot hnd =>
    hin.envWrite hw hr ((hin.envRead hr).of_sameChildren hch hroot) (fun _ => hnd)
  have hleaf : ∀ {π : Path} {old nt : Value}, EnvRead Ω π old → EnvWrite Ω π nt Ω' →
      (∀ e, nt.childAt e = none) →
      (∀ ℓ α₀ β τ_p_0 τ_p τ_c u, nt ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) →
      nt.AnchorsDead (Env.hctx (Γ.kill Α) Ω) →
      Env.PmbAnchorsHiddenGIn G (Env.hctx (Γ.kill Α) Ω) Ω' := fun hr hw hch hroot hnd =>
    hin.envWrite hw hr (Value.PmbAnchorsHiddenG.of_leaf hroot hch) (fun _ _ => hnd)
  cases hstep with
  | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          exact hleaf hr hw (fun e => by
            cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
            (by intros; simp) trivial
      | some w =>
          exact hin.envWrite hw hr (Value.PmbAnchorsHiddenG.of_sameChildren
            (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ h => by cases h) (hin.envRead hr))
            (fun _ _ => trivial)
  | pinnedMutBorrowReset hr _ hw =>
      exact hin.envWrite hw hr (hin.envRead hr).pinnedMutBorrow_header
        (fun _ => by simp only [Value.AnchorsDead]; exact id)
  | @deadShrBorrow _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          exact hleaf hr hw (fun e => by
            cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
            (by intros; simp) trivial
      | some w =>
          exact hin.envWrite hw hr (Value.PmbAnchorsHiddenG.of_sameChildren
            (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ h => by cases h) (hin.envRead hr))
            (fun _ _ => trivial)
  | shrBorrowKeep hr _ _ hw =>
      exact hleaf hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) trivial
  | shrBorrowKill hr _ hw =>
      exact hleaf hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) trivial
  | shrLoan hr _ hw =>
      exact hsame hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) (by simp only [Value.AnchorsDead]; exact id)
  | mutBorrowKeep hr _ _ hw =>
      exact hsame hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) (by simp only [Value.AnchorsDead]; exact id)
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hα₀ _ hw₀ _ _ hseq hw₁ =>
      have hd : v_c.AnchorsDead (Env.hctx (Γ.kill Α) Ω) :=
        Value.MovedContainer.anchorsDead (c := .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) (hdK hα₀)
          (hb.anchorsContained hallC)
      have hvc := (hin.envRead hb).read (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      have h₁ := hin.envWrite hw₀ hb (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
        (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
        (fun _ _ => trivial)
      exact h₁.envWrite hw₁ ((hw₀.read_disjoint hdisj).mpr hl)
        (hseq.pmbAnchorsHidden hvc).ite_fake (fun _ _ => (hseq.anchors hd).ite_fake)
  | @virtualMutLoan π_l π_src α₀ α α' v v_f v_src τ_f τs Α_l P_src hr _ _ _ _ hseq hw =>
      have hv := (hin.envRead hr).read (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact hin.envWrite hw hr (hseq.pmbAnchorsHidden hv).fakeMutLoan
        (fun _ hd => hseq.anchors hd)
  | fakeMutLoan hr _ hw =>
      exact hsame hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) (by simp only [Value.AnchorsDead]; exact id)
  | cyclicMutBorrowKeep hr hw =>
      exact hsame hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) (by simp only [Value.AnchorsDead]; exact id)
  | cyclicMutLoan hr _ hw =>
      exact hleaf hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) trivial
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl _ _ hwi
      hw =>
      have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
      have hvc := (hin.envRead hb).read (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      have hv' := Value.PmbAnchorsHiddenG.write hwi hri hvc
        (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
        (fun _ _ => trivial)
      exact hin.envWrite hw hb hv'.cyclicMutBorrow (fun _ hd => hwi.anchorsDead trivial hd)
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β_c α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src
      Ω₁ Α_l P_src hb hl hdisj hα₀ _ hw₀ _ _ hseq hw₁ =>
      have hd : v_c.AnchorsDead (Env.hctx (Γ.kill Α) Ω) :=
        Value.MovedContainer.anchorsDead (c := .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)
          (hdK hα₀) (hb.anchorsContained hallC)
      have hvc := (hin.envRead hb).read (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      have h₁ := hin.envWrite hw₀ hb (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
        (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
        (fun _ _ => trivial)
      exact h₁.envWrite hw₁ ((hw₀.read_disjoint hdisj).mpr hl)
        (hseq.pmbAnchorsHidden hvc).ite_fake (fun _ _ => (hseq.anchors hd).ite_fake)
  | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l β_c α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl
      _ _ hwi hw =>
      have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hb.child_read rfl hl
      have hvc := (hin.envRead hb).read (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      have hv' := Value.PmbAnchorsHiddenG.write hwi hri hvc
        (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
        (fun _ _ => trivial)
      exact hin.envWrite hw hb hv'.cyclicMutBorrow (fun _ hd => hwi.anchorsDead trivial hd)
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₀ _ _ hseq hw₁ =>
      have hd : v_c.AnchorsDead (Env.hctx (Γ.kill Α) Ω) := (hb.anchorsContained hallC).1
      have hvc := (hin.envRead hb).read (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      have h₁ := hin.envWrite hw₀ hb (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
        (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
        (fun _ _ => trivial)
      exact h₁.envWrite hw₁ ((hw₀.read_disjoint hdisj).mpr hl)
        (hseq.pmbAnchorsHidden hvc).ite_fake (fun _ _ => (hseq.anchors hd).ite_fake)
  | resBorrowKeep hr _ _ hw =>
      exact hleaf hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) trivial
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l
      τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hd : v_c.AnchorsDead (Env.hctx (Γ.kill Α) Ω) :=
        Value.MovedContainer.anchorsDead
          (c := .resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) (hdK hα₀)
          (hl.anchorsContained hallC)
      have hvc := (hin.envRead hl).read (Read.resLoan rfl rfl (Read.base rfl rfl))
      have hml : ∀ {vis'' : Bool} {β'' : Lifetime},
          Value.PmbAnchorsHiddenG G (Env.hctx (Γ.kill Α) Ω)
            (Value.mutLoan vis'' ℓ β₀ β'' τ_f_l τ_s_l) := fun {_ _} =>
        Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
      have hshell : Value.PmbAnchorsHiddenG G (Env.hctx (Γ.kill Α) Ω)
          (if res_l then .activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
            (if (vis && β_l.isNone) then .fakeMutLoan none
              (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
            else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else (if (vis && β_l.isNone) then .fakeMutLoan none
              (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
            else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)) := by
        cases res_l with
        | true => exact (Value.PmbAnchorsHiddenG.ite_fake hml).activatedResLoan
        | false => exact Value.PmbAnchorsHiddenG.ite_fake hml
      have h₁ := hin.envWrite hw₀ hl hshell (fun _ _ => by
        cases res_l with
        | true => exact Value.AnchorsDead.ite_fake (v := Value.mutLoan _ _ _ _ _ _) trivial
        | false => exact Value.AnchorsDead.ite_fake (v := Value.mutLoan _ _ _ _ _ _) trivial)
      have hvp := (hseq.pmbAnchorsHidden hvc).mutBorrow (ℓ := ℓ) (α₀ := β₀) (α := β_b)
        (τ_p_0 := τ_f_b_0) (τ_p := τ_f_b)
      have hdp : (Value.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).AnchorsDead
          (Env.hctx (Γ.kill Α) Ω) := hseq.anchors hd
      refine h₁.envWrite hw₁ ((hw₀.read_disjoint hdisj).mpr hb) ?_ (fun _ _ => ?_)
      · cases res_b with
        | true => exact hvp.activatedResBorrow
        | false => exact hvp
      · cases res_b with
        | true => exact hdp
        | false => exact hdp
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l hl hrb _ hvb hv'b hwi
      hβ' hvis' hvl hv'l hv''l hw =>
      subst hvb hv'b hβ' hvis' hvl hv'l hv''l
      have hvc := (hin.envRead hl).read (Read.resLoan rfl rfl (Read.base rfl rfl))
      have hcrb : Value.PmbAnchorsHiddenG G (Env.hctx (Γ.kill Α) Ω)
          (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) :=
        Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
      have hb' : Value.PmbAnchorsHiddenG G (Env.hctx (Γ.kill Α) Ω)
          (if res_b then .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
            (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
          else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) := by
        cases res_b with
        | true => exact hcrb.activatedResBorrow
        | false => exact hcrb
      have hv' := Value.PmbAnchorsHiddenG.write hwi hrb hvc hb' (fun _ _ => by
        cases res_b with
        | true => trivial
        | false => trivial)
      have hwd : v_c.AnchorsDead (Env.hctx (Γ.kill Α) Ω) →
          v'_c.AnchorsDead (Env.hctx (Γ.kill Α) Ω) :=
        fun hc => hwi.anchorsDead (by
          cases res_b with
          | true => trivial
          | false => trivial) hc
      have hcl := hv'.cyclicResLoan (vis := vis && β_l.isSome) (ℓ := ℓ) (Α_c := Α_c) (β₀ := β₀)
        (β := β_l.getD β₀) (τ_f := τ_f_l) (τs := τ_s_l)
      refine hin.envWrite hw hl ?_ (fun _ hc => ?_)
      · cases res_l with
        | true => exact (Value.PmbAnchorsHiddenG.ite_fake hcl).activatedResLoan
        | false => exact Value.PmbAnchorsHiddenG.ite_fake hcl
      · have hc' : (Value.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l
            v'_c).AnchorsDead (Env.hctx (Γ.kill Α) Ω) := hwd hc
        cases res_l with
        | true => exact Value.AnchorsDead.ite_fake hc'
        | false => exact Value.AnchorsDead.ite_fake hc'
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj _ _ hseq hw₀ hw₁ =>
      have hd : v_c.AnchorsDead (Env.hctx (Γ.kill Α) Ω) := (hl.anchorsContained hallC).1
      have hvc := (hin.envRead hl).read (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))
      have h₁ := hin.envWrite hw₀ hl (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
        (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
        (fun _ _ => trivial)
      exact h₁.envWrite hw₁ ((hw₀.read_disjoint hdisj).mpr hb)
        (hseq.pmbAnchorsHidden hvc).mutBorrow (fun _ _ => hseq.anchors hd)
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrb _ hwi hseq₁ _ _ hseq₂ hβ' hv'f hw =>
      subst hβ' hv'f
      have hvc := (hin.envRead hl).read (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))
      have hv' := Value.PmbAnchorsHiddenG.write hwi hrb hvc
        (Value.PmbAnchorsHiddenG.of_leaf (by intros; simp)
          (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl))
        (fun _ _ => trivial)
      exact hin.envWrite hw hl (hseq₂.pmbAnchorsHidden (hseq₁.pmbAnchorsHidden hv')).ite_fake
        (fun _ hc => (hseq₂.anchors (hseq₁.anchors (hwi.anchorsDead trivial hc))).ite_fake)
  | cyclicResBorrowKeep hr _ _ hw =>
      exact hleaf hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) trivial
  | activatedResBorrow hr _ _ hw =>
      exact hsame hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) (by simp only [Value.AnchorsDead]; exact id)
  | resLoanKeep hr _ _ hw =>
      exact hsame hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) (by simp only [Value.AnchorsDead]; exact id)
  | activatedResLoan hr _ _ hw =>
      exact hsame hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (by intros; simp) (by simp only [Value.AnchorsDead]; exact id)
  | enlargeCyclicSets he => exact hin.enlargeCyclicSetsG he

/-- **`PmbAnchorsHidden.reorgEndStep`** (design R27.10 §3): every single `ReorgEnd` step keeps
    `Env.PmbAnchorsHidden` in the killed context `kill(Γ, Α)`, given `hidden_wf_end(Γ, Α, Ω)` at
    its source and a step context `Ξ` with the live lifetimes of `kill(Γ, Α)^Ω` (in an End trace,
    `Ξ = kill(Γ, Α)^Ω₀` and `Γ^Ω` is invariant, `ReorgEnd.hctx_eq`):
    `Env.PmbAnchorsHiddenGIn.reorgEndStep` at the guard "live in `kill(Γ, Α)^Ω`". -/
theorem Env.PmbAnchorsHidden.reorgEndStep {Δ : TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : Finset Lifetime}
    {Ω Ω' : Env} (hK : ∀ x, x ∈ Ξ.live ↔ x ∈ (Env.hctx (Γ.kill Α) Ω).live)
    (hwf : Env.HiddenWfEnd Γ Α Ω) (hstep : DirectReorgEnd D Δ Ξ Ω Ω')
    (h : Env.PmbAnchorsHidden (Γ.kill Α) Ω) : Env.PmbAnchorsHidden (Γ.kill Α) Ω' := by
  have hW : Env.hctx (Γ.kill Α) Ω' = Env.hctx (Γ.kill Α) Ω :=
    (DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hstep).hctx_eq
  have key := Env.PmbAnchorsHiddenGIn.reorgEndStep hK hwf hstep (Env.pmbAnchorsHidden_iff_in.mp h)
  rw [Env.pmbAnchorsHidden_iff_in, hW]
  exact key

end BorrowCheck.LLBCA

end
