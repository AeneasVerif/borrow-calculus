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
  | .mutBorrow _ α₀ _ _ _ v_c => v_c.AnchorsDead (K.kill (some α₀))
  | .pinnedMutBorrow _ α₀ _ _ _ _ v_c => v_c.AnchorsDead (K.kill (some α₀))
  | .resLoan _ _ α₀ _ _ v_c _ _ _ _ _ => v_c.AnchorsDead (K.kill (some α₀))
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
  | virtualMutLoan _ _ u _ _ => exact hc .loan u rfl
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
  | bot v τ =>
      cases v with
      | none => trivial
      | some u => exact hc .bot u rfl
  | lit | mutLoan | deadMutBorrow | cyclicMutLoan | shrBorrow | deadShrBorrow | resBorrow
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
  | mutBorrow | pinnedMutBorrow | resLoan | cyclicMutBorrow | cyclicResLoan => exact hc.1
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
      | true => exact hcons P T n αs τs vs ηs ζ φ hr ▸ .empty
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

end BorrowCheck.LLBCA

end
