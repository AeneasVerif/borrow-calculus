module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained

@[expose] public section

/-! # Contained fold anchors along a cyclic representation

`anchors_dead` and `anchors_contained` (`doc/Proofs/llbca.typ`, § Self-referential values) are
characterized by the reads of a value: the anchor of every ADT read along a bottom-free path, and
the clause of every container read anywhere. A cyclic representation relates the reads node by
node, keeping every container, its initial lifetime and the anchor of every folded ADT; a folded
ADT may become a constructor application, whose anchor is `∅` by well-formedness. -/

namespace BorrowCheck.LLBCA

/-- Dead fold anchors from the anchor of the value itself and the dead fold anchors of its
    children other than a bottom's content. -/
theorem Value.AnchorsDead.of_children {Γ : BC.LftCtx} {v : Value}
    (hζ : ∀ T n q αs τs vs ηs ζ φ, v = .adt T n q αs τs vs ηs ζ φ → BC.LftDead Γ ζ)
    (hc : ∀ e c, e ≠ .bot → v.childAt e = some c → c.AnchorsDead Γ) : v.AnchorsDead Γ := by
  cases v with
  | var _ u => exact hc .var u (by simp) rfl
  | box u => exact hc .deref u (by simp) rfl
  | mutBorrow _ _ _ _ _ u => exact hc .deref u (by simp) rfl
  | pinnedMutBorrow _ _ _ _ _ _ u => exact hc .deref u (by simp) rfl
  | cyclicMutBorrow _ _ _ _ _ _ _ u => exact hc .cycle u (by simp) rfl
  | virtualMutLoan _ _ u _ _ => exact hc .loan u (by simp) rfl
  | fakeMutLoan _ u => exact hc .loan u (by simp) rfl
  | resLoan _ _ _ _ _ u _ _ _ _ _ => exact hc .loan u (by simp) rfl
  | activatedResLoan _ _ _ _ _ u => exact hc .loan u (by simp) rfl
  | activatedResBorrow _ _ _ _ u => exact hc .loan u (by simp) rfl
  | cyclicResLoan _ _ _ _ _ _ _ u => exact hc .loan u (by simp) rfl
  | shrLoan _ _ _ u => exact hc .loan u (by simp) rfl
  | ifThenElse _ _ u _ _ => exact hc .ifThenElse u (by simp) rfl
  | tuple vs =>
      exact Values.AnchorsDead.of_get fun k hk =>
        hc (.field k) _ (by simp) (by simp [Value.childAt, hk])
  | adt T n q αs τs vs ηs ζ φ =>
      exact ⟨hζ T n q αs τs vs ηs ζ φ rfl, Values.AnchorsDead.of_get fun k hk =>
        hc (.field k) _ (by simp) (by simp [Value.childAt, hk])⟩
  | variants T n τs vs V =>
      exact Values.AnchorsDead.of_get fun k hk =>
        hc (.field k) _ (by simp) (by simp [Value.childAt, hk])
  | lit | mutLoan | deadMutBorrow | cyclicMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | cyclicResBorrow | bot | fnPtr => trivial

/-- Dead fold anchors from the anchors of the ADT values read along bottom-free paths. -/
theorem Value.AnchorsDead.of_reads {Γ : BC.LftCtx} :
    ∀ {v : Value}, (∀ P T n q αs τs vs ηs ζ φ, PathElem.bot ∉ P →
      Read v P (.adt T n q αs τs vs ηs ζ φ) → BC.LftDead Γ ζ) → v.AnchorsDead Γ := by
  have key : ∀ n (v : Value), sizeOf v < n → (∀ P T n q αs τs vs ηs ζ φ, PathElem.bot ∉ P →
      Read v P (.adt T n q αs τs vs ηs ζ φ) → BC.LftDead Γ ζ) → v.AnchorsDead Γ := by
    intro n
    induction n with
    | zero => intro v hs; omega
    | succ n ih =>
        intro v hs h
        refine Value.AnchorsDead.of_children (fun T n q αs τs vs ηs ζ φ he => ?_)
          (fun e c he hc => ih c (by have := Value.sizeOf_childAt hc; omega)
            (fun P T n q αs τs vs ηs ζ φ hP hr => h (e :: P) T n q αs τs vs ηs ζ φ
              (by simp only [List.mem_cons, not_or]; exact ⟨fun hb => he hb.symm, hP⟩)
              (Read.cons_iff.mpr ⟨c, hc, hr⟩)))
        subst he
        exact h [] T n q αs τs vs ηs ζ φ (by simp) (.base rfl rfl)
  intro v h
  exact key _ v (Nat.lt_succ_self _) h

/-- The clause `anchors_contained` puts on a container itself. -/
def Value.ContainedClause (K : BC.LftCtx) : Value → Prop
  | .mutBorrow _ α₀ _ _ _ v_c => v_c.AnchorsDead (K.killOpt (some α₀))
  | .pinnedMutBorrow _ α₀ _ _ _ _ v_c => v_c.AnchorsDead (K.killOpt (some α₀))
  | .resLoan _ _ α₀ _ _ v_c _ _ _ _ _ => v_c.AnchorsDead (K.killOpt (some α₀))
  | .virtualMutLoan α₀ _ v _ _ => v.AnchorsDead (K.killOpt (some α₀))
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_c => v_c.AnchorsDead K
  | .cyclicResLoan _ _ _ _ _ _ _ v_c => v_c.AnchorsDead K
  | _ => True

/-- Contained fold anchors from the clause of the value itself and the contained fold anchors of
    its children. -/
theorem Value.AnchorsContained.of_children {K : BC.LftCtx} {v : Value}
    (hself : v.ContainedClause K)
    (hc : ∀ e c, v.childAt e = some c → c.AnchorsContained K) : v.AnchorsContained K := by
  cases v with
  | var _ u => exact hc .var u rfl
  | box u => exact hc .deref u rfl
  | mutBorrow _ _ _ _ _ u => exact ⟨hself, hc .deref u rfl⟩
  | pinnedMutBorrow _ _ _ _ _ _ u => exact ⟨hself, hc .deref u rfl⟩
  | cyclicMutBorrow _ _ _ _ _ _ _ u => exact ⟨hself, hc .cycle u rfl⟩
  | resLoan _ _ _ _ _ u _ _ _ _ _ => exact ⟨hself, hc .loan u rfl⟩
  | cyclicResLoan _ _ _ _ _ _ _ u => exact ⟨hself, hc .loan u rfl⟩
  | virtualMutLoan _ _ u _ _ => exact ⟨hself, hc .loan u rfl⟩
  | fakeMutLoan _ u => exact hc .loan u rfl
  | activatedResLoan _ _ _ _ _ u => exact hc .loan u rfl
  | activatedResBorrow _ _ _ _ u => exact hc .loan u rfl
  | shrLoan _ _ _ u => exact hc .loan u rfl
  | ifThenElse _ _ u _ _ => exact hc .ifThenElse u rfl
  | tuple vs =>
      exact Values.AnchorsContained.of_get fun k hk =>
        hc (.field k) _ (by simp [Value.childAt, hk])
  | adt T n q αs τs vs ηs ζ φ =>
      exact Values.AnchorsContained.of_get fun k hk =>
        hc (.field k) _ (by simp [Value.childAt, hk])
  | variants T n τs vs V =>
      exact Values.AnchorsContained.of_get fun k hk =>
        hc (.field k) _ (by simp [Value.childAt, hk])
  | bot v τ =>
      cases v with
      | none => trivial
      | some u => exact hc .bot u rfl
  | deadMutBorrow _ _ _ _ _ v | deadShrBorrow _ _ _ v =>
      cases v with
      | none => trivial
      | some u => exact hc .bot u rfl
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr => trivial

/-- Contained fold anchors from the clauses of the containers read anywhere. -/
theorem Value.AnchorsContained.of_reads {K : BC.LftCtx} :
    ∀ {v : Value}, (∀ P c, Read v P c → c.ContainedClause K) → v.AnchorsContained K := by
  have key : ∀ n (v : Value), sizeOf v < n → (∀ P c, Read v P c → c.ContainedClause K) →
      v.AnchorsContained K := by
    intro n
    induction n with
    | zero => intro v hs; omega
    | succ n ih =>
        intro v hs h
        exact Value.AnchorsContained.of_children (h [] v (.base rfl rfl))
          (fun e c hc => ih c (by have := Value.sizeOf_childAt hc; omega)
            (fun P r hr => h (e :: P) r (Read.cons_iff.mpr ⟨c, hc, hr⟩)))
  intro v h
  exact key _ v (Nat.lt_succ_self _) h

/-- A read container has its clause. -/
theorem Read.containedClause {K : BC.LftCtx} {w c : Value} {P : PathElems} (hr : Read w P c)
    (h : w.AnchorsContained K) : c.ContainedClause K := by
  have hc := hr.anchorsContained h
  cases c with
  | mutBorrow | pinnedMutBorrow | resLoan | cyclicMutBorrow | cyclicResLoan | virtualMutLoan =>
    exact hc.1
  | _ => trivial

/-- A cyclic representation keeps the dead fold anchors when every constructor application read
    in the target has the anchor `∅`. -/
theorem CyclicRepr.anchorsDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γa : BC.LftCtx}
    {v v' : Value} (h : CyclicRepr D Δ Γ v v')
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read v' P (.adt T n true αs τs vs ηs ζ φ) → ζ = none)
    (hd : v.AnchorsDead Γa) : v'.AnchorsDead Γa := by
  refine Value.AnchorsDead.of_reads fun P T n q αs τs vs ηs ζ φ hP hr => ?_
  obtain ⟨r, hr₀, hrel⟩ := h.read_back hr
  have hdr := hr₀.anchorsDead hP hd
  cases r with
  | adt T₀ n₀ q₀ αs₀ τs₀ vs₀ ηs₀ ζ₀ φ₀ =>
      simp only [CyclicRepr] at hrel
      obtain ⟨-, -, -, -, -, -, hζ⟩ := hrel
      cases q with
      | false => exact (hζ rfl).1 ▸ hdr.1
      | true => exact hcons P T n αs τs vs ηs ζ φ hr ▸ .emptyDead rfl
  | variants T₀ n₀ τs₀ vs₀ V₀ =>
      simp only [CyclicRepr] at hrel
      obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := hrel
      exact .emptyDead rfl
  | _ => simp [CyclicRepr] at hrel

/-- A cyclic representation keeps the contained fold anchors when every constructor application
    read in the target has the anchor `∅`. -/
theorem CyclicRepr.anchorsContained {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {v v' : Value} (h : CyclicRepr D Δ Γ v v')
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read v' P (.adt T n true αs τs vs ηs ζ φ) → ζ = none)
    (hc : v.AnchorsContained K) : v'.AnchorsContained K := by
  refine Value.AnchorsContained.of_reads fun P c' hr => ?_
  obtain ⟨c, hr₀, hrel⟩ := h.read_back hr
  have hcl := hr₀.containedClause hc
  have hcons' : ∀ e d, c'.childAt e = some d → ∀ Q T n αs τs vs ηs ζ φ,
      Read d Q (.adt T n true αs τs vs ηs ζ φ) → ζ = none := fun e d hd Q T n αs τs vs ηs ζ φ hq =>
    hcons (P ++ e :: Q) T n αs τs vs ηs ζ φ (hr.append (Read.cons_iff.mpr ⟨d, hd, hq⟩))
  cases c' with
  | mutBorrow ℓ' a' α' p₀' p' u' =>
      cases c with
      | mutBorrow ℓ a α p₀ p u =>
          simp only [CyclicRepr] at hrel
          obtain ⟨-, rfl, -, -, -, hu⟩ := hrel
          exact hu.anchorsDead (hcons' .deref u' rfl) hcl
      | _ => simp [CyclicRepr] at hrel
  | pinnedMutBorrow ℓ' a' b' p₀' p' t' u' =>
      cases c with
      | pinnedMutBorrow ℓ a b p₀ p t u =>
          simp only [CyclicRepr] at hrel
          obtain ⟨-, rfl, -, -, -, -, hu⟩ := hrel
          exact hu.anchorsDead (hcons' .deref u' rfl) hcl
      | _ => simp [CyclicRepr] at hrel
  | cyclicMutBorrow ℓ' A' β' p₀' p' c₀' t' u' =>
      cases c with
      | cyclicMutBorrow ℓ A β p₀ p c₀ t u =>
          simp only [CyclicRepr] at hrel
          exact hrel.2.2.2.2.2.2.2.anchorsDead (hcons' .cycle u' rfl) hcl
      | _ => simp [CyclicRepr] at hrel
  | resLoan res' ℓ' a' α' p' u' vis' b' β' f' ts' =>
      cases c with
      | resLoan res ℓ a α p u vis b β f ts =>
          simp only [CyclicRepr, Prod.mk.injEq] at hrel
          obtain ⟨⟨-, -, rfl, -⟩, -, hu⟩ := hrel
          exact hu.anchorsDead (hcons' .loan u' rfl) hcl
      | _ => simp [CyclicRepr] at hrel
  | cyclicResLoan vis' ℓ' A' b' β' f' ts' u' =>
      cases c with
      | cyclicResLoan vis ℓ A b β f ts u =>
          simp only [CyclicRepr] at hrel
          exact hrel.2.2.anchorsDead (hcons' .loan u' rfl) hcl
      | _ => simp [CyclicRepr] at hrel
  | virtualMutLoan a₀' a' u' f' ts' =>
      cases c with
      | virtualMutLoan a₀ a u f ts =>
          simp only [CyclicRepr] at hrel
          obtain ⟨rfl, -, -, -, hu⟩ := hrel
          exact hu.anchorsDead (hcons' .loan u' rfl) hcl
      | _ => simp [CyclicRepr] at hrel
  | _ => trivial

/-- A well-formed value reads only constructor applications with the anchor `∅`. -/
theorem Value.WellFormed.cons_anchor {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α ad) :
    ∀ P T n αs τs vs ηs ζ φ, Read v P (.adt T n true αs τs vs ηs ζ φ) → ζ = none := by
  intro P T n αs τs vs ηs ζ φ hr
  obtain ⟨_, hr'⟩ := hwf.read hr hD
  obtain ⟨_, -, -, -, -, -, hcons, -⟩ := hr'
  exact (hcons rfl).2.1

/-- A well-formed constructor application hides no lifetime. -/
theorem Value.WellFormed.cons_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α ad) :
    ∀ P T n αs τs vs ηs ζ φ, Read v P (.adt T n true αs τs vs ηs ζ φ) → ηs = [] := by
  intro P T n αs τs vs ηs ζ φ hr
  obtain ⟨_, hr'⟩ := hwf.read hr hD
  obtain ⟨_, -, -, -, -, -, hcons, -⟩ := hr'
  exact (hcons rfl).1

/-! ### Anchor pairs along reads -/

/-- The anchor pairs of a child are anchor pairs of its parent. -/
theorem Value.anchorList_childAt {v c : Value} {e : PathElem} (h : v.childAt e = some c) :
    ∀ p ∈ c.anchorList, p ∈ v.anchorList := by
  intro p hp
  cases v with
  | tuple vs =>
      cases e with
      | field k =>
          rw [Value.anchorList_tuple]
          exact List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? h, hp⟩
      | _ => simp [Value.childAt] at h
  | adt T n q αs τs vs ηs ζ φ =>
      cases e with
      | field k =>
          simp only [Value.anchorList, Value.folds, List.flatMap_cons, List.mem_append]
          refine .inr ?_
          rw [Values.folds_eq_flatMap, List.flatMap_assoc]
          exact List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? h, hp⟩
      | _ => simp [Value.childAt] at h
  | variants T n τs vs V =>
      cases e with
      | field k =>
          simp only [Value.anchorList, Value.folds, List.flatMap_cons, List.mem_append]
          refine .inr ?_
          rw [Values.folds_eq_flatMap, List.flatMap_assoc]
          exact List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? h, hp⟩
      | _ => simp [Value.childAt] at h
  | var _ u | box u | mutBorrow _ _ _ _ _ u | pinnedMutBorrow _ _ _ _ _ _ u
  | cyclicMutBorrow _ _ _ _ _ _ _ u | virtualMutLoan _ _ u _ _ | fakeMutLoan _ u
  | resLoan _ _ _ _ _ u _ _ _ _ _ | activatedResLoan _ _ _ _ _ u | activatedResBorrow _ _ _ _ u
  | cyclicResLoan _ _ _ _ _ _ _ u | shrLoan _ _ _ u | ifThenElse _ _ u _ _ =>
      cases e <;> simp only [Value.childAt, reduceCtorEq, Option.some.injEq] at h
      subst h
      exact hp
  | bot u τ =>
      cases u with
      | none => cases e <;> simp [Value.childAt] at h
      | some u =>
          cases e <;> simp only [Value.childAt, reduceCtorEq, Option.some.injEq] at h
          subst h
          exact hp
  | deadMutBorrow _ _ _ _ _ u | deadShrBorrow _ _ _ u =>
      cases u with
      | none =>
          cases e with
          | bot => simp [Value.childAt] at h
          | _ => simp [Value.childAt] at h
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              exact hp
          | _ => simp [Value.childAt] at h
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr => cases e <;> simp [Value.childAt] at h

/-- The anchor pairs of a value read in `w` are anchor pairs of `w`. -/
theorem Read.anchorList_sub {w r : Value} {P : PathElems} (h : Read w P r) :
    ∀ p ∈ r.anchorList, p ∈ w.anchorList := by
  induction P generalizing w with
  | nil =>
      have heq := h.det (.base rfl rfl)
      subst heq
      exact fun _ hp => hp
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      exact fun p hp => Value.anchorList_childAt hc p (ih hr p hp)

/-- An anchor pair of a value is the value's own, or one of a child. -/
theorem Value.mem_anchorList_cases {v : Value} {ζ η : Lifetime} (hp : (ζ, η) ∈ v.anchorList) :
    (∃ T n q αs τs vs ηs φ, v = .adt T n q αs τs vs ηs (some ζ) φ ∧ η ∈ ηs) ∨
      ∃ e c, v.childAt e = some c ∧ (ζ, η) ∈ c.anchorList := by
  cases v with
  | tuple vs =>
      rw [Value.anchorList_tuple, List.mem_flatMap] at hp
      obtain ⟨c, hc, hp⟩ := hp
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
      exact .inr ⟨.field k, c, by simp [Value.childAt, hk], hp⟩
  | adt T n q αs τs vs ηs ζ' φ =>
      simp only [Value.anchorList, Value.folds, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨hζ, hη⟩ := mem_foldAnchors.mp hp
        simp only at hζ hη
        subst hζ
        exact .inl ⟨T, n, q, αs, τs, vs, ηs, φ, rfl, hη⟩
      · rw [Values.folds_eq_flatMap, List.flatMap_assoc, List.mem_flatMap] at hp
        obtain ⟨c, hc, hp⟩ := hp
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
        exact .inr ⟨.field k, c, by simp [Value.childAt, hk], hp⟩
  | variants T n τs vs V =>
      simp only [Value.anchorList, Value.folds, List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨hζ, -⟩ := mem_foldAnchors.mp hp
        cases hζ
      · rw [Values.folds_eq_flatMap, List.flatMap_assoc, List.mem_flatMap] at hp
        obtain ⟨c, hc, hp⟩ := hp
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
        exact .inr ⟨.field k, c, by simp [Value.childAt, hk], hp⟩
  | var _ u => exact .inr ⟨.var, u, rfl, hp⟩
  | box u => exact .inr ⟨.deref, u, rfl, hp⟩
  | mutBorrow _ _ _ _ _ u => exact .inr ⟨.deref, u, rfl, hp⟩
  | pinnedMutBorrow _ _ _ _ _ _ u => exact .inr ⟨.deref, u, rfl, hp⟩
  | cyclicMutBorrow _ _ _ _ _ _ _ u => exact .inr ⟨.cycle, u, rfl, hp⟩
  | virtualMutLoan _ _ u _ _ => exact .inr ⟨.loan, u, rfl, hp⟩
  | fakeMutLoan _ u => exact .inr ⟨.loan, u, rfl, hp⟩
  | resLoan _ _ _ _ _ u _ _ _ _ _ => exact .inr ⟨.loan, u, rfl, hp⟩
  | activatedResLoan _ _ _ _ _ u => exact .inr ⟨.loan, u, rfl, hp⟩
  | activatedResBorrow _ _ _ _ u => exact .inr ⟨.loan, u, rfl, hp⟩
  | cyclicResLoan _ _ _ _ _ _ _ u => exact .inr ⟨.loan, u, rfl, hp⟩
  | shrLoan _ _ _ u => exact .inr ⟨.loan, u, rfl, hp⟩
  | ifThenElse _ _ u _ _ => exact .inr ⟨.ifThenElse, u, rfl, hp⟩
  | bot u τ =>
      cases u with
      | none => simp [Value.anchorList, Value.folds] at hp
      | some u => exact .inr ⟨.bot, u, rfl, hp⟩
  | deadMutBorrow _ _ _ _ _ u | deadShrBorrow _ _ _ u =>
      cases u with
      | none => simp [Value.anchorList, Value.folds] at hp
      | some u => exact .inr ⟨.bot, u, rfl, hp⟩
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr => simp [Value.anchorList, Value.folds] at hp

/-- Every anchor pair of a value is the fold anchor and a hidden lifetime of an ADT read in it. -/
theorem Value.anchor_read {ζ η : Lifetime} :
    ∀ {v : Value}, (ζ, η) ∈ v.anchorList →
      ∃ P T n q αs τs vs ηs φ, Read v P (.adt T n q αs τs vs ηs (some ζ) φ) ∧ η ∈ ηs := by
  have key : ∀ m (v : Value), sizeOf v < m → (ζ, η) ∈ v.anchorList →
      ∃ P T n q αs τs vs ηs φ, Read v P (.adt T n q αs τs vs ηs (some ζ) φ) ∧ η ∈ ηs := by
    intro m
    induction m with
    | zero => intro v hs; omega
    | succ m ih =>
        intro v hs hp
        rcases Value.mem_anchorList_cases hp with ⟨T, n, q, αs, τs, vs, ηs, φ, rfl, hη⟩ |
            ⟨e, c, hc, hpc⟩
        · exact ⟨[], T, n, q, αs, τs, vs, ηs, φ, .base rfl rfl, hη⟩
        · obtain ⟨P, T, n, q, αs, τs, vs, ηs, φ, hr, hη⟩ :=
            ih c (by have := Value.sizeOf_childAt hc; omega) hpc
          exact ⟨e :: P, T, n, q, αs, τs, vs, ηs, φ, Read.cons_iff.mpr ⟨c, hc, hr⟩, hη⟩
  intro v hp
  exact key _ v (Nat.lt_succ_self _) hp

/-- A cyclic representation keeps the anchor pairs when no constructor application read in the
    target hides a lifetime. -/
theorem CyclicRepr.anchorList_sub {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (h : CyclicRepr D Δ Γ v v')
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read v' P (.adt T n true αs τs vs ηs ζ φ) → ηs = []) :
    ∀ p ∈ v.anchorList, p ∈ v'.anchorList := by
  rintro ⟨ζ, η⟩ hp
  obtain ⟨P, T, n, q, αs, τs, vs, ηs, φ, hr, hη⟩ := Value.anchor_read hp
  obtain ⟨s, hs, hrel⟩ := h.read hr
  cases s with
  | adt T' n' q' αs' τs' vs' ηs' ζ' φ' =>
      simp only [CyclicRepr] at hrel
      obtain ⟨-, -, -, -, -, hηs, hζ⟩ := hrel
      subst hηs
      cases q' with
      | true =>
          rw [hcons P _ _ _ _ _ _ _ _ hs] at hη
          simp at hη
      | false =>
          obtain ⟨rfl, -⟩ := hζ rfl
          refine Read.anchorList_sub hs _ ?_
          simp only [Value.anchorList, Value.folds, List.flatMap_cons, List.mem_append]
          exact .inl (mem_foldAnchors.mpr ⟨rfl, hη⟩)
  | _ => simp [CyclicRepr] at hrel

/-- A cyclic representation creates no anchor pair when no constructor application read in the
    target hides a lifetime: a fold of the target is related to a fold of the source with the
    same anchor and hidden list. -/
theorem CyclicRepr.anchorList_sup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (h : CyclicRepr D Δ Γ v v')
    (hcons : ∀ P T n αs τs vs ηs ζ φ, Read v' P (.adt T n true αs τs vs ηs ζ φ) → ηs = []) :
    ∀ p ∈ v'.anchorList, p ∈ v.anchorList := by
  rintro ⟨ζ, η⟩ hp
  obtain ⟨P, T, n, q, αs, τs, vs, ηs, φ, hs, hη⟩ := Value.anchor_read hp
  obtain ⟨r, hr, hrel⟩ := h.read_back hs
  cases r with
  | adt T' n' q' αs' τs' vs' ηs' ζ' φ' =>
      simp only [CyclicRepr] at hrel
      obtain ⟨-, -, -, -, -, hηs, hζ⟩ := hrel
      subst hηs
      cases q with
      | true =>
          rw [hcons P _ _ _ _ _ _ _ _ hs] at hη
          simp at hη
      | false =>
          obtain ⟨rfl, -⟩ := hζ rfl
          refine Read.anchorList_sub hr _ ?_
          simp only [Value.anchorList, Value.folds, List.flatMap_cons, List.mem_append]
          exact .inl (mem_foldAnchors.mpr ⟨rfl, hη⟩)
  | _ => simp [CyclicRepr] at hrel

end BorrowCheck.LLBCA

end
