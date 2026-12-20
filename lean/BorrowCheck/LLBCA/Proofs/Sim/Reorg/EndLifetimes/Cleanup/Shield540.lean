module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Route
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre

/-!
# SHIELD: a hidden member of a fold's LLBCα index that never meets a view filter (round m540A)

Port of attacker m536C's kernel-checked scratch `Tests/M536CShieldScratch.lean` (in `w4`,
`reports/bc3-wC-m536.md` cp. 3–4), names unchanged. A hidden member `η` of a fold's LLBCα index is
harmless for the view filter of a selected crossing / trigger `MB(ℓ, α₀, a, …)` (`a ≤ α₀`, `α₀` hidden
and unprotected) when no anchor pair ends in `η` and `η ∉ {α₀} ∪ chain α₀` (`Env.Shielded_m536C`):
`BC.LftSet.filterLe_shield_m536C`. Case (A) (the hiding fold on the spine above the loan) gives it
(`Env.shielded_of_spineFold_m536C`, `Env.filterLe_hidSL_m536C`); the remainder is case (B)
(`Env.hidSL_remainder_m536C`). Read by the dead-node test `Env.TrigDeadNodeG_m540`
(`Cleanup/PostWalkKit.lean`, round m540A) and its refutation `Env.trigDeadNode_falseG_m466B`.
The two generic lemmas `BC.LftLe.dead_of_le_dead_m540`, `BC.LftSet.filterLe_dead_m540` and the
anchor descent `Value.AnchorsHidden.childNB_m540` / `.readNB_m540` are copies of upstream-of-here
unreachable lemmas (`Cleanup/VisDeadIdx497.lean`, `Sim/Environment/HidingShapesResInCong.lean`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck

variable {D : BC.DeclCtx}

/-- Hidden fold anchors descend to every child except the content of a `⊥` / dead borrow
    (`.bot`) (copy of `Value.AnchorsHidden.child_m82A`, `Sim/Environment/HidingShapesResInCong.lean`,
    which lies downstream of the walk dispatcher this file serves). -/
theorem Value.AnchorsHidden.childNB_m540 {v c : Value} {e : PathElem} (h : v.AnchorsHidden)
    (hc : v.childAt e = some c) (he : e ≠ .bot) : c.AnchorsHidden := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var x w =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow ℓ α₀ α τp0 τp w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τp0 τp τc w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Αc α₀ α τp0 τp τc w =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan α₀ α w τf τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan α w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α τp w vis β₀ β τf τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan α τp τc β τf w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow α τp β τf w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan vis ℓ Αc β₀ β τf τs w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan vis ℓ α w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse s bb w τ₀ τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | bot o τ =>
      cases e with
      | bot => exact absurd rfl he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow α τp0 τp τc0 τc o =>
      cases e with
      | bot => exact absurd rfl he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow α τ0 τ o =>
      cases e with
      | bot => exact absurd rfl he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h j hj
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cs hd τs vs ηs ζ φ =>
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h.2 j hj
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h j hj
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- Hidden fold anchors descend along a read crossing no `.bot` (copy of
    `Value.AnchorsHidden.read_m82A`). -/
theorem Value.AnchorsHidden.readNB_m540 : ∀ {R : PathElems} {v y : Value}, v.AnchorsHidden →
    PathElem.bot ∉ R → Read v R y → y.AnchorsHidden
  | [], _, _, h, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact h
  | e :: R, _, _, h, hb, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [List.mem_cons, not_or] at hb
      exact Value.AnchorsHidden.readNB_m540 (Value.AnchorsHidden.childNB_m540 h hc fun he => hb.1 he.symm)
        hb.2 hcr


/-- Below a non-live lifetime there are only dead lifetimes (copy of
    `BC.LftLe.dead_of_le_dead_m495I`, `Cleanup/VisDeadIdx497.lean`, which lies downstream of the
    dead-node test this file serves). -/
theorem BC.LftLe.dead_of_le_dead_m540 {Γ : BC.LftCtx} {s t : Option Lifetime}
    (h : BC.LftLe Γ s t) : BC.LftDead Γ t → BC.LftDead Γ s := by
  induction h with
  | refl heq => exact fun hd => heq ▸ hd
  | assum hc =>
      intro hd
      cases hd with
      | dead heq hnl =>
          cases heq
          exact absurd (Γ.liveValid _ hc).2 hnl
      | emptyDead heq => cases heq
  | trans _ _ ih₁ ih₂ => exact fun hd => ih₁ (ih₂ hd)
  | deadLe hd => exact fun _ => hd

/-- The content index of a borrow with a dead view is empty (copy of
    `BC.LftSet.filterLe_dead_m495I`). -/
theorem BC.LftSet.filterLe_dead_m540 {Γ : BC.LftCtx} {a : Option Lifetime}
    (ha : BC.LftDead Γ a) (Α : BC.LftSet) : BC.LftSet.filterLe Γ a Α = ∅ := by
  cases a with
  | none => rfl
  | some a =>
      unfold BC.LftSet.filterLe
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, iff_false, not_exists,
        not_and]
      intro γ ⟨hγ, hle, _⟩ _
      have hd := BC.LftLe.dead_of_le_dead_m540 hle ha
      cases hd with
      | dead heq hnl =>
          cases heq
          exact hnl hγ
      | emptyDead heq => cases heq

/-- `η` is *shielded* for `α₀`: no anchor pair of `Ω` ends in `η`, and `η` is neither `α₀` nor in its
    anchor chain. -/
def Env.Shielded_m536C (Ω : Env) (α₀ η : Lifetime) : Prop :=
  (∀ ζ, (ζ, η) ∉ Ω.anchors) ∧ η ≠ α₀ ∧ η ∉ Env.chain Ω α₀

/-- `x` is *good* for `α₀` in `G`: if hidden it is shielded for `α₀`, and if non-hidden it lies
    above no upward hidden constraint target. -/
def Env.LftGood_m536C (G : BC.LftCtx) (Ω : Env) (α₀ x : Lifetime) : Prop :=
  (x ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ x) ∧
  (x ∉ Ω.hidden → ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe G (some c.longer) (some x))

/-- Every member of `Α` is good for `α₀` in `G`. -/
def BC.LftSet.Good_m536C (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime) (Α : BC.LftSet) : Prop :=
  ∀ β, some β ∈ Α → Env.LftGood_m536C G Ω α₀ β

/-- Below a shielded hidden `β` (no anchor pair into `β`), a hidden `γ ≤ β` is `β` itself. -/
theorem Env.eq_of_le_noIn_m536C {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) {γ β : Lifetime}
    (hγ : γ ∈ Ω.hidden) (hβ : β ∈ Ω.hidden)
    (hle : BC.LftLe (Env.hctx Γ Ω) (some γ) (some β)) (hno : ∀ ζ, (ζ, β) ∉ Ω.anchors) :
    γ = β := by
  by_contra hne
  obtain ⟨ζ, hs⟩ := Env.hctx_lftLe_hidden_anchored hnl hup hγ hle hβ (Ne.symm hne)
  exact hno ζ hs.1

/-- An anchor-pair chain from a hidden lifetime is a hidden anchor chain (every source is hidden). -/
theorem Env.chainStep_of_anchorStep_m536C {Ω : Env} {γ η : Lifetime} (hγ : γ ∈ Ω.hidden)
    (h : Relation.TransGen (Env.AnchorStep Ω) γ η) : Relation.TransGen (Env.ChainStep Ω) γ η := by
  induction h with
  | single h => exact .single ⟨h.1, hγ⟩
  | tail h₁ h₂ ih => exact .tail ih ⟨h₂.1, Env.AnchorStep.transGen_hidden_g19 h₁⟩

/-- `filterLe` keeps `Good`. -/
theorem BC.LftSet.filterLe_good_m536C {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) {α₀ : Lifetime}
    (c : Option Lifetime) {Α : BC.LftSet} (h : BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω α₀ Α) :
    BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω α₀ (BC.LftSet.filterLe (Env.hctx Γ Ω) c Α) := by
  intro β hβ
  unfold BC.LftSet.filterLe at hβ
  split at hβ
  · simp at hβ
  · simp only [Finset.mem_image, Finset.mem_filter, Option.some.injEq] at hβ
    obtain ⟨γ, ⟨-, -, b, hb, hγb⟩, rfl⟩ := hβ
    refine ⟨fun hγh => ?_, fun hγnh cu hcu hcuγ => ?_⟩
    · rcases Env.hctx_lftLe_hidden hnl hup hγb γ rfl hγh with ⟨y, hy, hyh⟩ | ⟨cu, hcu, y, hy, hcy⟩
      · cases hy
        have hsh := (h b hb).1 hyh
        have := Env.eq_of_le_noIn_m536C hnl hup hγh hyh hγb hsh.1
        subst this
        exact hsh
      · cases hy
        have hyn : b ∉ Ω.hidden := fun hyh => hnl b hyh (hcy.live (hup.1 cu hcu).2)
        exact absurd (Env.lftLe_hctx_of_live hcy cu.longer rfl (hup.1 cu hcu).2)
          ((h b hb).2 hyn cu hcu)
    · have hcub : BC.LftLe (Env.hctx Γ Ω) (some cu.longer) (some b) := hcuγ.trans hγb
      by_cases hyh : b ∈ Ω.hidden
      · have hsh := (h b hb).1 hyh
        have hno_in : ∀ a, (⟨a, b⟩ : BC.LftConstraint) ∉ (Env.hctx Γ Ω).constraints := by
          intro a hc
          rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hpa, -⟩ | ⟨-, -, hll, -⟩
          · exact hnl b hyh (Γ.liveValid _ hc).2
          · exact hsh.1 a hpa
          · exact hnl b hyh hll
        have hstep : ∀ {u w : Option Lifetime}, BC.LftLe (Env.hctx Γ Ω) u w →
            w = some b → ¬ BC.LftDead (Env.hctx Γ Ω) u → u = some b := by
          intro u w hle
          induction hle with
          | refl heq => intro hw _; exact heq.trans hw
          | @assum a d hc =>
              intro hw _
              cases hw
              exact absurd hc (hno_in a)
          | @trans u m w h₁ h₂ ih₁ ih₂ =>
              intro hw hnd
              have hm : ¬ BC.LftDead (Env.hctx Γ Ω) m := fun hd => hnd (BC.LftDead.leDead hd h₁)
              exact ih₁ (ih₂ hw hm) hnd
          | deadLe hd => intro _ hnd; exact absurd hd hnd
        have heq := Option.some.inj (hstep hcub rfl
          (fun hd => BC.LftDead.not_live hd (Finset.mem_union_left _ (hup.1 cu hcu).2)))
        exact hnl b hyh (heq ▸ (hup.1 cu hcu).2)
      · exact (h b hb).2 hyh cu hcu hcub

/-- `alphaS` keeps `Good`. -/
theorem BC.Ty.alphaS_good_m536C {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) {α₀ : Lifetime}
    (Α : BC.LftSet) (σ : BC.Ty) (Q : BC.PathElems)
    (h : BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω α₀ Α) :
    BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω α₀ (BC.Ty.alphaS (Env.hctx Γ Ω) Α σ Q) := by
  fun_induction BC.Ty.alphaS (Env.hctx Γ Ω) Α σ Q with
  | case1 Α τ P ih => exact ih h
  | case2 Α a _ τ_c P ih => exact ih (BC.LftSet.filterLe_good_m536C hnl hup _ h)
  | case3 Α τs i P τ _ ih => exact ih h
  | case4 => exact h
  | case5 Α _ _ _ υs k P υ _ ih => exact ih h
  | case6 => exact h
  | case7 => exact h

/-- **SHIELD**: the view filter of a mutable borrow `MB(ℓ, α₀, a, …)` with `a ≤ α₀`, `α₀` hidden and
    unprotected, is EMPTY at any index whose members are good for `α₀`. -/
theorem BC.LftSet.filterLe_shield_m536C {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    (hup : Env.UpWf Γ Ω)
    {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hap : α₀ ∉ Env.prot Γ Ω) {a : Option Lifetime}
    (hle : BC.LftLe (Env.hctx Γ Ω) a (some α₀)) {Α : BC.LftSet}
    (h : BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω α₀ Α) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) a Α = ∅ := by
  by_cases hd : BC.LftDead (Env.hctx Γ Ω) a
  · exact BC.LftSet.filterLe_dead_m540 hd Α
  · obtain ⟨a', rfl, -, -⟩ := Env.lftLe_unprot_m99B hnl hle rfl hα₀ hap hd
    unfold BC.LftSet.filterLe
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨γ, ⟨hγl, hγa, b, hb, hγb⟩, rfl⟩ := hx
    have hγd : ¬ BC.LftDead (Env.hctx Γ Ω) (some γ) := fun hd' => by
      cases hd' with
      | dead hdeq hn => cases hdeq; exact hn hγl
      | emptyDead h => cases h
    have hγα : BC.LftLe (Env.hctx Γ Ω) (some γ) (some α₀) := .trans hγa hle
    obtain ⟨g, hg, hgh, -⟩ := Env.lftLe_unprot_m99B hnl hγα rfl hα₀ hap hγd
    have hγh : γ ∈ Ω.hidden := (Option.some_injective _ hg) ▸ hgh
    rcases Env.hctx_lftLe_hidden hnl hup hγb γ rfl hγh with ⟨y, hy, hyh⟩ | ⟨cu, hcu, y, hy, hcy⟩
    · cases hy
      have hsh := (h b hb).1 hyh
      have := Env.eq_of_le_noIn_m536C hnl hup hγh hyh hγb hsh.1
      subst this
      rcases Env.hctx_lftLe_hidden_chain hhw hγα hγh hα₀ hap with rfl | hch
      · exact hsh.2.1 rfl
      · exact hsh.2.2 hch
    · cases hy
      have hyn : b ∉ Ω.hidden := fun hyh => hnl b hyh (hcy.live (hup.1 cu hcu).2)
      exact (h b hb).2 hyn cu hcu (Env.lftLe_hctx_of_live hcy cu.longer rfl (hup.1 cu hcu).2)

theorem Value.alphaAt_good_m536C {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) (κ₀ : Lifetime) :
    ∀ (Q : PathElems) (v : Value) (Α : BC.LftSet), v.FoldedSpineAlong Q →
      BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω κ₀ Α →
      (∀ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ →
        Read v Q₁ (.shrLoan true ℓ (some η) u) → Env.LftGood_m536C (Env.hctx Γ Ω) Ω κ₀ η) →
      BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω κ₀ (Value.alphaAt (Env.hctx Γ Ω) Α v Q)
  | [], _, _, _, hΑ, _ => by simpa only [Value.alphaAt] using hΑ
  | e :: Q, v, Α, hs, hΑ, hsl => by
      /- the path below a child `c` of `v` (read by `e`) inherits the shared-loan premise -/
      have hdown : ∀ c, v.childAt e = some c →
          ∀ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ →
            Read c Q₁ (.shrLoan true ℓ (some η) u) → Env.LftGood_m536C (Env.hctx Γ Ω) Ω κ₀ η :=
        fun c hc Q₁ Q₂ ℓ η u he hr =>
          hsl (e :: Q₁) Q₂ ℓ η u (by rw [he]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)
      cases v with
      | box d =>
          cases e with
          | deref =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q d Α hs hΑ (hdown d rfl)
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q d _ hs
                (BC.LftSet.filterLe_good_m536C hnl hup _ hΑ) (hdown d rfl)
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from hs).elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [Value.alphaAt, hc]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q c Α hs' hΑ (hdown c (by simp [Value.childAt, hc]))
          | var | loan | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [Value.alphaAt, hc]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q c Α hs' hΑ (hdown c (by simp [Value.childAt, hc]))
          | var | loan | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | fakeMutLoan a d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | shrLoan vis ℓ a d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              refine Value.alphaAt_good_m536C hnl hup κ₀ Q d _ hs ?_ (hdown d rfl)
              cases vis with
              | false => simpa only [Bool.false_eq_true, if_false] using hΑ
              | true =>
                  simp only [if_true]
                  intro β hβ
                  rcases Finset.mem_insert.mp hβ with hβ | hβ
                  · subst hβ
                    exact hsl [] Q ℓ β d rfl (.base rfl rfl)
                  · exact hΑ β hβ
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | resLoan res ℓ α₀ α τ_p d l₁ l₂ l₃ l₄ l₅ =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  simp only [Value.alphaAt]
                  exact Value.alphaAt_good_m536C hnl hup κ₀ Q d _ hs
                    (BC.LftSet.filterLe_good_m536C hnl hup _ hΑ) (hdown d rfl)
              | false => exact (show False from hs).elim
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | activatedResLoan a b c τ σ d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | activatedResBorrow a b c τ d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | ifThenElse a b d c f =>
          cases e with
          | ifThenElse =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | loan => exact (show False from hs).elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [Value.alphaAt, hc]
              exact Value.alphaAt_good_m536C hnl hup κ₀ Q c Α hs' hΑ (hdown c (by simp [Value.childAt, hc]))
          | var | loan | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | _ => cases e with | _ => exact (show False from hs).elim


/-- A folded spine crosses no `⊥`. -/
theorem Value.FoldedSpineAlong.noBot_m536C : ∀ {Q : PathElems} {v : Value},
    v.FoldedSpineAlong Q → PathElem.bot ∉ Q
  | [], _, _ => by simp
  | e :: Q, v, hs => by
      simp only [List.mem_cons, not_or]
      cases v with
      | box d => cases e with
        | deref => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
        | _ => exact (show False from hs).elim
      | mutBorrow _ _ _ _ _ d => cases e with
        | deref => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
        | _ => exact (show False from hs).elim
      | tuple vs => cases e with
        | field i =>
            obtain ⟨c, -, hc⟩ := hs
            exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C hc⟩
        | _ => exact (show False from hs).elim
      | adt _ _ _ _ _ vs _ _ _ => cases e with
        | field i =>
            obtain ⟨c, -, hc⟩ := hs
            exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C hc⟩
        | _ => exact (show False from hs).elim
      | variants _ _ _ vs _ => cases e with
        | field i =>
            obtain ⟨c, -, hc⟩ := hs
            exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C hc⟩
        | _ => exact (show False from hs).elim
      | fakeMutLoan _ d => cases e with
        | loan => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
        | _ => exact (show False from hs).elim
      | shrLoan _ _ _ d => cases e with
        | loan => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
        | _ => exact (show False from hs).elim
      | resLoan res _ _ _ _ d _ _ _ _ _ => cases e with
        | loan => cases res with
          | true => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
          | false => exact (show False from hs).elim
        | _ => exact (show False from hs).elim
      | activatedResLoan _ _ _ _ _ d => cases e with
        | loan => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
        | _ => exact (show False from hs).elim
      | activatedResBorrow _ _ _ _ d => cases e with
        | loan => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
        | _ => exact (show False from hs).elim
      | ifThenElse _ _ d _ _ => cases e with
        | ifThenElse => exact ⟨by simp, Value.FoldedSpineAlong.noBot_m536C (v := d) hs⟩
        | _ => exact (show False from hs).elim
      | _ => cases e with | _ => exact (show False from hs).elim

/-- **Case (A) of cp. 2 gives SHIELD's premise** (round m536C): a hidden `η` in the hidden list of a
    fold read at a prefix `Qf` of a named binding's folded spine, with the position `⟨i, Qf ++ e :: S⟩`
    not inside a fold hiding `α₀`'s chain, is shielded for `α₀`: the fold is outside every `⊥`, so its
    anchor is `none` (`Value.AnchorsHidden`, `Env.HiddenWf`'s last conjunct), and by `hidden.Nodup` no
    other fold hides `η`, so no anchor pair ends in `η`; `η ∉ {α₀} ∪ chain α₀` is `hnch` at the fold. -/
theorem Env.shielded_of_spineFold_m536C {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    {Qf : PathElems} (hnb : PathElem.bot ∉ Qf) {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrF : Read root Qf (.adt T n false hd τs vs ηs ζ φ)) {η : Lifetime} (hη : η ∈ ηs)
    {α₀ : Lifetime} {e : PathElem} {S : PathElems}
    (hnch : ¬ Ω.InsideFoldedHidingChain ⟨i, Qf ++ e :: S⟩ α₀) :
    Env.Shielded_m536C Ω α₀ η := by
  have hEr : EnvRead Ω ⟨i, Qf⟩ (.adt T n false hd τs vs ηs ζ φ) :=
    .base (by simp [Env.lookup, hb]) hrF
  refine ⟨?_, ?_, ?_⟩
  · intro ζ' hmem
    have hAH : root.AnchorsHidden := hhw.2.2.2 _ _ (List.mem_of_getElem? hb)
    have hF : (Value.adt T n false hd τs vs ηs ζ φ).AnchorsHidden :=
      Value.AnchorsHidden.readNB_m540 hAH hnb hrF
    have hζ : ζ = none := hF.1
    have hFr : ((ηs, ζ) : List Lifetime × Option Lifetime) ∈ root.folds :=
      Read.folds_subset hrF _ (by simp [Value.folds])
    have hFΩ : ((ηs, ζ) : List Lifetime × Option Lifetime) ∈ Ω.folds := by
      unfold Env.folds
      exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hb, hFr⟩
    rw [hζ] at hFΩ
    exact Env.not_anchor_target_of_fold_none hhw.1 hFΩ hη ζ' hmem
  · rintro rfl
    exact hnch ⟨⟨i, Qf⟩, e, S, T, n, hd, τs, vs, ηs, ζ, φ, rfl, rfl, hEr, .inl hη⟩
  · intro hc
    exact hnch ⟨⟨i, Qf⟩, e, S, T, n, hd, τs, vs, ηs, ζ, φ, rfl, rfl, hEr, .inr ⟨η, hη, hc⟩⟩

/-- **HIDDEN-MEMBER SHIELD at a crossing / trigger** (round m536C): at a named binding, a mutable
    borrow with view `a ≤ α₀`, `α₀` hidden and unprotected, at a position `⟨i, Q ++ S⟩` below the
    folded spine `Q`, not inside a fold hiding `α₀`'s chain: if every visible shared loan of a hidden
    lifetime on `Q` lies below a fold (on `Q`) that hides that lifetime (case (A)), the view filter of
    the borrow at ANY index tracked from the fold's LLBCα index `alphaAt ∅ root Q` is empty. -/
theorem Env.filterLe_hidSL_m536C {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    {Q : PathElems} (hQ : root.FoldedSpineAlong Q) {α₀ : Lifetime}
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) {a : Option Lifetime}
    (hle : BC.LftLe (Env.hctx Γ Ω) a (some α₀)) {S : PathElems}
    (hnch : ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ S⟩ α₀)
    (hA : ∀ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ →
      Read root Q₁ (.shrLoan true ℓ (some η) u) →
      (η ∈ Ω.hidden →
        ∃ (Qf : PathElems) (e : PathElem) (S' : PathElems) (T : String) (n : Nat)
          (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
          (ζ : Option Lifetime) (φ : Bool),
          Q₁ = Qf ++ e :: S' ∧ Read root Qf (.adt T n false hd τs vs ηs ζ φ) ∧ η ∈ ηs) ∧
      (η ∉ Ω.hidden → ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some η)))
    (σ : BC.Ty) (P : BC.PathElems) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) a
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ P) = ∅ := by
  obtain ⟨hαh, hαp⟩ := Finset.mem_sdiff.mp hα
  have hnl := hhw.not_live
  have hhw2 : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅ := hhw.2.1
  refine BC.LftSet.filterLe_shield_m536C hnl hhw2 hup (List.mem_toFinset.mp hαh) hαp hle
    (BC.Ty.alphaS_good_m536C hnl hup _ σ P
      (Value.alphaAt_good_m536C hnl hup α₀ Q root ∅ hQ (by intro β hβ; simp at hβ) ?_))
  intro Q₁ Q₂ ℓ η u hQe hr
  refine ⟨fun hηh => ?_, (hA Q₁ Q₂ ℓ η u hQe hr).2⟩
  obtain ⟨Qf, e, S', T, n, hd, τs, vs, ηs, ζ, φ, hQ₁, hrF, hη⟩ := (hA Q₁ Q₂ ℓ η u hQe hr).1 hηh
  have hnbQ := Value.FoldedSpineAlong.noBot_m536C hQ
  have hnb : PathElem.bot ∉ Qf := fun h => hnbQ (by rw [hQe, hQ₁]; simp [h])
  refine Env.shielded_of_spineFold_m536C hhw hb hnb hrF hη (e := e)
    (S := S' ++ .loan :: Q₂ ++ S) ?_
  have : Q ++ S = Qf ++ e :: (S' ++ .loan :: Q₂ ++ S) := by
    rw [hQe, hQ₁]; simp
  rw [← this]
  exact hnch


/-- **The narrowed remainder (case (B))** (round m536C). -/
theorem Env.hidSL_remainder_m536C {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    {Q : PathElems} (hQ : root.FoldedSpineAlong Q) {α₀ : Lifetime} {S : PathElems}
    (hnch : ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ S⟩ α₀)
    (hng : ¬ BC.LftSet.Good_m536C (Env.hctx Γ Ω) Ω α₀ (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)) :
    ∃ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ ∧
      Read root Q₁ (.shrLoan true ℓ (some η) u) ∧
      ((η ∈ Ω.hidden ∧
        ∀ (Qf : PathElems) (e : PathElem) (S' : PathElems) (T : String) (n : Nat)
          (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
          (ζ : Option Lifetime) (φ : Bool),
          Q₁ = Qf ++ e :: S' → Read root Qf (.adt T n false hd τs vs ηs ζ φ) → η ∉ ηs) ∨
        (η ∉ Ω.hidden ∧ ∃ c ∈ Ω.upConstraints, BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some η))) := by
  by_contra hn
  refine hng (Value.alphaAt_good_m536C hhw.not_live hup α₀ Q root ∅ hQ
    (by intro β hβ; simp at hβ) ?_)
  intro Q₁ Q₂ ℓ η u hQe hr
  refine ⟨fun hηh => ?_, fun hηnh c hcu hle => hn ⟨Q₁, Q₂, ℓ, η, u, hQe, hr, .inr ⟨hηnh, c, hcu, hle⟩⟩⟩
  by_contra hsh
  refine hn ⟨Q₁, Q₂, ℓ, η, u, hQe, hr, .inl ⟨hηh, ?_⟩⟩
  intro Qf e S' T n hd τs vs ηs ζ φ hQ₁ hrF hη
  have hnbQ := Value.FoldedSpineAlong.noBot_m536C hQ
  have hnb : PathElem.bot ∉ Qf := fun h => hnbQ (by rw [hQe, hQ₁]; simp [h])
  refine hsh (Env.shielded_of_spineFold_m536C hhw hb hnb hrF hη (e := e)
    (S := S' ++ .loan :: Q₂ ++ S) ?_)
  have : Q ++ S = Qf ++ e :: (S' ++ .loan :: Q₂ ++ S) := by
    rw [hQe, hQ₁]; simp
  rw [← this]
  exact hnch



end BorrowCheck.LLBCA

end
