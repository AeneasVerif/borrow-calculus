module

public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: the anchor facts (v17.1 §3.1′, lemma 13)

At a Forget-MB of a borrow of live, non-hidden lifetime `β` hiding `H`, the new anchor pairs are
`(β, h)` for `h ∈ H`; `β` stays live in `kill(Γ, H)`. The protected set only grows, and the new
pairs leave a non-hidden lifetime, so they close no anchor cycle. -/

/-- **`prot(Γ, Ω) ∪ H ⊆ prot(Γ', Ω')`** (`Env.prot_forget_superset`): `Γ'` keeps the live
    lifetimes outside `H` and `β`; `Ω'` keeps the anchor pairs and adds `(β, h)` with `h` hidden. -/
theorem Env.prot_forget_superset {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {H : Finset Lifetime}
    {β : Lifetime} (hlive : ∀ x ∈ Γ.live, x ∉ H → x ∈ Γ'.live) (hβ : β ∈ Γ'.live)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hnew : ∀ h ∈ H, (β, h) ∈ Ω'.anchors) :
    Env.prot Γ Ω ∪ H ⊆ Env.prot Γ' Ω' := by
  have step : ∀ {a b}, Env.AnchorStep Ω a b → Env.AnchorStep Ω' a b :=
    fun h => ⟨ha _ h.1, Env.mem_hidden_of_mem_anchors (ha _ h.1)⟩
  have hβh : ∀ h ∈ H, Env.AnchorStep Ω' β h :=
    fun h hh => ⟨hnew h hh, Env.mem_hidden_of_mem_anchors (hnew h hh)⟩
  intro η hη
  rcases Finset.mem_union.mp hη with hη | hη
  · obtain ⟨ζ, hζ, hr'⟩ := Env.mem_reach.mp
      (Env.reach_mono_of_anchors (Z := Γ.live) (Z' := Γ.live) subset_rfl ha hη)
    by_cases hζH : ζ ∈ H
    · exact Env.mem_reach.mpr ⟨β, hβ, Relation.TransGen.head (hβh ζ hζH) hr'⟩
    · exact Env.mem_reach.mpr ⟨ζ, hlive ζ hζ hζH, hr'⟩
  · exact Env.mem_reach.mpr ⟨β, hβ, .single (hβh η hη)⟩

/-- **`AnchorsAcyclic.addSource`**: new anchor pairs leaving a lifetime that no pair enters close
    no cycle. -/
theorem Env.AnchorsAcyclic.addSource {Ω Ω' : Env} {β : Lifetime} (h : Env.AnchorsAcyclic Ω)
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors ∨ p.1 = β)
    (hβ : ∀ p ∈ Ω'.anchors, p.2 ≠ β) : Env.AnchorsAcyclic Ω' := by
  have key : ∀ {a b}, Relation.TransGen (fun a b => (a, b) ∈ Ω'.anchors) a b → a ≠ β →
      Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) a b := by
    intro a b hab
    induction hab using Relation.TransGen.head_induction_on with
    | single hs =>
        intro ha
        exact .single ((hsub _ hs).resolve_right ha)
    | head hs _ ih =>
        intro ha
        exact .head ((hsub _ hs).resolve_right ha) (ih (hβ _ hs))
  intro ζ hc
  by_cases hζ : ζ = β
  · subst hζ
    cases hc with
    | single hs => exact hβ _ hs rfl
    | tail _ hs => exact hβ _ hs rfl
  · exact h ζ (key hc hζ)


/-! ### Lemma 15: `anchors_contained` of the new bottom

At Reorg-Forget-MutableBorrow the borrow `MB(ℓ, β₀, β, …, v₀)` becomes the bottom
`⊥(MB(ℓ, β₀, β, …, vs[n]))`, where `vs[n]` is `v₀` with constructor values folded at the anchor `β`
along no-borrow-loan paths (boxes, tuples, constructor values: no borrow, no bottom). The new
anchors are `β`, dead in `kill(Γ, β₀)` (`β ≤ β₀`); the folds keep the fields, so
`anchors_contained` is unchanged. -/

/-- A write along a no-borrow-loan path keeps `anchors_dead` and `anchors_contained` when the
    written node does. -/
theorem Write.anchors_of_noBorrowLoanPath {Γ Γk : BC.LftCtx} {v new out old : Value} {P : PathElems}
    (hw : Write v P new out) (hfp : v.NoBorrowLoanPath P) (hr : Read v P old)
    (hdn : old.AnchorsDead Γk → new.AnchorsDead Γk)
    (hcn : old.AnchorsContained Γ → new.AnchorsContained Γ) :
    (v.AnchorsDead Γk → out.AnchorsDead Γk) ∧
      (v.AnchorsContained Γ → out.AnchorsContained Γ) := by
  induction hw generalizing old with
  | base hP hout =>
      subst hP hout
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨hdn, hcn⟩
  | @derefBox v new out v₀ out' projs Pi hv hP hout hinner ih =>
      subst hv hP hout
      have h := ih hfp (hr.after_child rfl) hdn hcn
      exact ⟨fun hd => h.1 hd, fun hc => h.2 hc⟩
  | @fieldTuple v new out v_i v_i' vs i projs Pi hv hget hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨u, hu, hfu⟩ := hfp
      rw [hget] at hu
      cases hu
      have h := ih hfu (hr.after_child (by simp [Value.childAt, hget])) hdn hcn
      have hi := (List.getElem?_eq_some_iff.mp hget)
      refine ⟨fun hd => ?_, fun hc => ?_⟩
      · have hd' : Values.AnchorsDead Γk vs := hd
        have hvi : v_i.AnchorsDead Γk := by
          have := hd'.get i hi.1
          rwa [hi.2] at this
        exact Values.AnchorsDead.set hd' (h.1 hvi)
      · have hc' : Values.AnchorsContained Γ vs := hc
        have hvi : v_i.AnchorsContained Γ := by
          have := hc'.get i hi.1
          rwa [hi.2] at this
        exact Values.AnchorsContained.set hc' (h.2 hvi)
  | fieldVariants hv _ hP _ _ _ =>
      subst hv hP
      exact absurd hfp (by simp [Value.NoBorrowLoanPath])
  | @fieldAdt v new out υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hget hP hout hinner ih =>
      subst hv hP hout
      cases cons with
      | false => exact absurd hfp (by simp [Value.NoBorrowLoanPath])
      | true =>
          obtain ⟨u, hu, hfu⟩ := hfp
          rw [hget] at hu
          cases hu
          have h := ih hfu (hr.after_child (by simp [Value.childAt, hget])) hdn hcn
          have hi := (List.getElem?_eq_some_iff.mp hget)
          refine ⟨fun hd => ?_, fun hc => ?_⟩
          · obtain ⟨hζ, hd'⟩ := hd
            have hvi : υ_f.AnchorsDead Γk := by
              have := hd'.get f hi.1
              rwa [hi.2] at this
            exact ⟨hζ, Values.AnchorsDead.set hd' (h.1 hvi)⟩
          · have hc' : Values.AnchorsContained Γ υs := hc
            have hvi : υ_f.AnchorsContained Γ := by
              have := hc'.get f hi.1
              rwa [hi.2] at this
            exact Values.AnchorsContained.set hc' (h.2 hvi)
  | var hv hP | derefMutBorrow hv hP | cyclicMutBorrow hv hP | pinnedMutBorrow hv hP
  | virtualMutLoan hv hP | fakeMutLoan hv hP | bot hv hP | deadMutBorrow hv hP
  | deadShrBorrow hv hP | shrLoan hv hP
  | activatedResBorrow hv hP | resLoan hv hP | activatedResLoan hv hP | cyclicResLoan hv hP
  | ifThenElse hv hP =>
      subst hv hP
      exact absurd hfp (by simp [Value.NoBorrowLoanPath])

/-- A fold at the anchor `ζ` replaces a constructor value by a folded value with the same fields. -/
theorem FoldValue.anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ Γk : BC.LftCtx}
    {ζ : Option Lifetime} {γs : List Lifetime} {u u' : Value}
    (h : FoldValue D Δ Γ₀ ζ γs u u') (hζ : BC.LftDead Γk ζ) :
    (u.AnchorsDead Γk → u'.AnchorsDead Γk) ∧
      (u.AnchorsContained Γ → u'.AnchorsContained Γ) := by
  cases h with
  | value hu hu' =>
      subst hu hu'
      exact ⟨fun hd => ⟨hζ, hd.2⟩, fun hc => hc⟩

/-- **Lemma 15** (v17.1 §6 Q4): the folds of Reorg-Forget-MutableBorrow keep `anchors_dead` in
    `kill(Γ, β₀)` and `anchors_contained` of the borrow's content; hence the new bottom
    `⊥(MB(ℓ, β₀, β, …, vs[n]))` is anchor-contained when the borrow was. -/
theorem Value.AnchorsContained.forgetMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {ℓ : LoanId} {β₀ β : Lifetime} {τ_p_0 τ_p : BC.Ty} {τ_b : BC.Ty}
    {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
    (hlenPi : Pis.length = n) (hlenγ : γss.length = n) (hlenv : vs.length = n + 1)
    (hlenu : us.length = n) (hlenu' : us'.length = n)
    (hsteps : ∀ k (hk : k < n),
      vs[k].NoBorrowLoanPath Pis[k] ∧
      Read vs[k] Pis[k] us[k] ∧
      FoldValue D Δ Γ₀ (some β) γss[k] us[k] us'[k] ∧
      Write vs[k] Pis[k] us'[k] vs[k + 1])
    (hβ : BC.LftDead (Γ.killOpt (some β₀)) (some β))
    (hac : (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[0]).AnchorsContained Γ) :
    (Value.bot (some (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[n])) τ_b).AnchorsContained Γ := by
  obtain ⟨hd₀, hc₀⟩ := hac
  have key : ∀ k (hk : k ≤ n), vs[k].AnchorsDead (Γ.killOpt (some β₀)) ∧ vs[k].AnchorsContained Γ := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hd₀, hc₀⟩
    | succ k ih =>
        intro hk
        obtain ⟨hd, hc⟩ := ih (by omega)
        obtain ⟨hfp, hr, hfv, hw⟩ := hsteps k (by omega)
        have hnode := hfv.anchors (Γ := Γ) hβ
        have h := hw.anchors_of_noBorrowLoanPath hfp hr hnode.1 hnode.2
        exact ⟨h.1 hd, h.2 hc⟩
  exact key n le_rfl

end BorrowCheck.LLBCA

end
