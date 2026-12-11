module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchWrite

@[expose] public section

/-!
# `outer_anchor`: the peeled stored form (rounds m155I, m158I, m160A)

The stored conjunct `Env.OuterAnchStoredP_m155I` reads the per-root form `Value.AnchStored_m151D`
on the root with every shared-loan and conditional layer peeled (`Value.peelW_m155I`,
`Environment/OuterAnchStored.lean`). This module ports the kernel-checked part of m155I's and
m158I's scratch files (`Tests/M155IPeelScratch.lean`, `Tests/M158IPeelAdapterScratch.lean` in
`int`):
* the peeled form gives the unpeeled one (`Value.AnchStoredP_m155I.toStored`), hence OAV and
  (C1′) as they are read today (`Env.OuterAnchStoredP_m155I.views`, `.child`);
* **the write adapter** (`Write.peelW_m158I`): a write of a root is a write of the peeled root, at
  the path with the wrapper steps removed, of the peeled node; reads transport, and the stripped
  path is visible in the peeled root only if the path is visible in the root;
* a write of a node with the peel of the overwritten one is the identity on the peeled root
  (`Write.peelW_eq_m155I`: the hidden shared-loan wrapper of a shared reborrow, the reset of a
  shared loan's lifetime);
* a leaf write keeps the peeled form (`Value.AnchStoredP_m155I.write_leaf_m158I`), with (C1′) of
  the written node asked against the target set only, and its instances (Reorg-Pin, the shared
  borrow of a checked view refinement, the wrapper, a folded value over a folded value, m155's
  `anchStep_leaf` / `anchStep_fold`).
-/

namespace BorrowCheck.LLBCA

/-! ### Lists -/

theorem Values.peelW_set_m155I : ∀ (vs : List Value) (i : Nat) (v v' : Value),
    vs[i]? = some v → v'.peelW_m155I = v.peelW_m155I →
    Values.peelW_m155I (vs.set i v') = Values.peelW_m155I vs
  | [], _, _, _, h, _ => by simp at h
  | w :: vs, 0, v, v', h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.peelW_m155I, he]
  | w :: vs, i + 1, v, v', h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.peelW_m155I, Values.peelW_set_m155I vs i v v' h he]

theorem Values.peelW_set'_m158I : ∀ (vs : List Value) (i : Nat) (x : Value),
    Values.peelW_m155I (vs.set i x) = (Values.peelW_m155I vs).set i x.peelW_m155I
  | [], _, _ => by simp [Values.peelW_m155I]
  | v :: vs, 0, x => by simp [Values.peelW_m155I]
  | v :: vs, i + 1, x => by simp [Values.peelW_m155I, Values.peelW_set'_m158I vs i x]

theorem Values.peelW_getElem?_m155I : ∀ (vs : List Value) (i : Nat),
    (Values.peelW_m155I vs)[i]? = (vs[i]?).map Value.peelW_m155I
  | [], _ => by simp [Values.peelW_m155I]
  | v :: vs, 0 => by simp [Values.peelW_m155I]
  | v :: vs, i + 1 => by
      simp only [Values.peelW_m155I, List.getElem?_cons_succ]
      exact Values.peelW_getElem?_m155I vs i

theorem Values.peelW_length_m160A : ∀ (vs : List Value),
    (Values.peelW_m155I vs).length = vs.length
  | [] => rfl
  | v :: vs => by simp [Values.peelW_m155I, Values.peelW_length_m160A vs]

/-! ### A write of a node with the same peel -/

/-- **A write of a node with the peeled form of the overwritten one is the identity on the
    peeled root**: the hidden wrapper of `shrBorrowBorrow` (`nt = shrLoan vis ℓ α old`), the reset
    of a shared loan's lifetime, the removal of a wrapper. -/
theorem Write.peelW_eq_m155I {root out old nt : Value} {W : PathElems}
    (hw : Write root W nt out) (hr : Read root W old)
    (h : nt.peelW_m155I = old.peelW_m155I) : out.peelW_m155I = root.peelW_m155I := by
  induction hw generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hr.det (.base rfl rfl)
      subst old
      exact h
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | resLoan hv hP hout hinner ih =>
      subst_vars
      simp only [Value.peelW_m155I, ih (hr.after_child rfl) h]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hr.after_child (by simpa [Value.childAt] using hget)) h
      simp only [Value.peelW_m155I, Values.peelW_set_m155I _ _ _ _ hget hb]
  | fieldAdt hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hr.after_child (by simpa [Value.childAt] using hget)) h
      simp only [Value.peelW_m155I, Values.peelW_set_m155I _ _ _ _ hget hb]
  | fieldVariants hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hr.after_child (by simpa [Value.childAt] using hget)) h
      simp only [Value.peelW_m155I, Values.peelW_set_m155I _ _ _ _ hget hb]

/-- The hidden wrapper of a shared reborrow is the identity on the peeled root, at any
    position. -/
theorem Value.AnchStep_shrWrap_m155I {root out m : Value} {W : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read root W m)
    (hw : Write root W (.shrLoan vis ℓ α m) out) : out.peelW_m155I = root.peelW_m155I :=
  hw.peelW_eq_m155I hr (by simp only [Value.peelW_m155I])

/-! ### The peeled form gives the unpeeled one -/

/-- A visible step of `v` is a wrapper layer (peeled away) or a visible step of the peeled
    value. -/
theorem Value.visibleChildAt_peelW_m155I {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) :
    v.peelW_m155I = c.peelW_m155I ∨
      (v.peelW_m155I.visibleChildAt e = some c.peelW_m155I ∧
        v.peelW_m155I.childAt e = some c.peelW_m155I) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          right
          simp [Value.peelW_m155I, Value.visibleChildAt, Value.childAt,
            Values.peelW_getElem?_m155I, h]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | mutBorrow ℓ α₀ α p₀ p w =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          right
          simp [Value.peelW_m155I, Value.visibleChildAt, Value.childAt]
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | fakeMutLoan γ w =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          right
          simp [Value.peelW_m155I, Value.visibleChildAt, Value.childAt]
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | shrLoan vis ℓ α w =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          left
          simp [Value.peelW_m155I]
      | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | resLoan rsv ℓ α₀ α p w vis β₀ β f ts =>
      cases rsv with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              right
              simp [Value.peelW_m155I, Value.visibleChildAt, Value.childAt]
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box w =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          right
          simp [Value.peelW_m155I, Value.visibleChildAt, Value.childAt]
      | var | field | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | adt T n cons αs ts vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              right
              simp [Value.peelW_m155I, Value.visibleChildAt, Value.childAt,
                Values.peelW_getElem?_m155I, h]
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | variants T n ts vs V =>
      cases e with
      | field i =>
          have h' : n < V.length ∧ vs[i]? = some c := by simpa [Value.visibleChildAt] using h
          right
          simp [Value.peelW_m155I, Value.visibleChildAt, Value.childAt,
            Values.peelW_getElem?_m155I, h'.1, h'.2]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at h
  | ifThenElse s b w τ₀ τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          left
          simp [Value.peelW_m155I]
      | var | field | deref | loan | cycle | bot => simp [Value.visibleChildAt] at h
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      simp [Value.visibleChildAt] at h

/-- A read along a visible path is a read of the peeled root along a visible path. -/
theorem Read.peelW_vis_m155I : ∀ {Q : PathElems} {root x : Value}, Read root Q x →
    root.VisibleAlong Q →
    ∃ Q', Read root.peelW_m155I Q' x.peelW_m155I ∧ root.peelW_m155I.VisibleAlong Q'
  | [], root, x, hr, _ => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨[], .base rfl rfl, Value.visibleAlong_nil _⟩
  | e :: Q, root, x, hr, hv => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hcx⟩ := Read.cons_iff.mp hr
      have hcc : c' = c :=
        Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      subst hcc
      obtain ⟨Q', hr', hv'⟩ := Read.peelW_vis_m155I hcx hcv
      rcases Value.visibleChildAt_peelW_m155I hc with heq | ⟨hvc, hch⟩
      · exact ⟨Q', heq ▸ hr', heq ▸ hv'⟩
      · exact ⟨e :: Q', Read.cons_iff.mpr ⟨_, hch, hr'⟩,
          Value.visibleAlong_cons.mpr ⟨_, hvc, hv'⟩⟩

/-- A read along a structural path is a read of the peeled value along the same path. -/
theorem Read.peelW_struct_m155I : ∀ {R : PathElems} {v x : Value}, Read v R x →
    v.StructAlong R → Read v.peelW_m155I R x.peelW_m155I ∧ v.peelW_m155I.StructAlong R
  | [], v, x, hr, _ => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨.base rfl rfl, trivial⟩
  | e :: R, v, x, hr, hs => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
              obtain ⟨hr', hs''⟩ := Read.peelW_struct_m155I hcx hs'
              exact ⟨Read.cons_iff.mpr ⟨_, by
                  simp [Value.peelW_m155I, Value.childAt, Values.peelW_getElem?_m155I, hc], hr'⟩,
                by
                  simp only [Value.peelW_m155I, Value.StructAlong]
                  exact ⟨_, by simp [Values.peelW_getElem?_m155I, hc], hs''⟩⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨hr', hs''⟩ := Read.peelW_struct_m155I hcx hs
              exact ⟨Read.cons_iff.mpr ⟨_, by simp [Value.peelW_m155I, Value.childAt], hr'⟩, by
                simp only [Value.peelW_m155I, Value.StructAlong]
                exact hs''⟩
          | var | field | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α p₀ p w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨hr', hs''⟩ := Read.peelW_struct_m155I hcx hs
              exact ⟨Read.cons_iff.mpr ⟨_, by simp [Value.peelW_m155I, Value.childAt], hr'⟩, by
                simp only [Value.peelW_m155I, Value.StructAlong]
                exact hs''⟩
          | var | field | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
      | adt T n cons αs ts vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
                  obtain ⟨hr', hs''⟩ := Read.peelW_struct_m155I hcx hs'
                  exact ⟨Read.cons_iff.mpr ⟨_, by
                      simp [Value.peelW_m155I, Value.childAt, Values.peelW_getElem?_m155I, hc],
                      hr'⟩,
                    by
                      simp only [Value.peelW_m155I, Value.StructAlong]
                      exact ⟨_, by simp [Values.peelW_getElem?_m155I, hc], hs''⟩⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
          | false => simp [Value.StructAlong] at hs
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
      | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot
      | fnPtr | ifThenElse | variants =>
          simp [Value.StructAlong] at hs

/-- (C1′) on the peeled child gives (C1′) on the child (a wrapper is acceptable as such). -/
theorem Value.anchChildOk_of_peelW_m155I {S : Lifetime → Prop} :
    ∀ {c : Value}, c.peelW_m155I.AnchChildOk_m148I S → c.AnchChildOk_m148I S
  | .mutLoan .., h | .virtualMutLoan .., h | .resLoan .., h | .cyclicResLoan .., h => by
      simp only [Value.peelW_m155I, Value.AnchChildOk_m148I] at h ⊢
      exact h
  | .cyclicMutLoan .., h => by simp only [Value.peelW_m155I, Value.AnchChildOk_m148I] at h
  | .lit .., _ | .var .., _ | .tuple .., _ | .mutBorrow .., _ | .cyclicMutBorrow .., _
  | .pinnedMutBorrow .., _ | .fakeMutLoan .., _ | .shrLoan .., _ | .shrBorrow .., _
  | .resBorrow .., _ | .activatedResBorrow .., _ | .cyclicResBorrow .., _
  | .activatedResLoan .., _ | .box .., _ | .adt .., _ | .fnPtr .., _ | .ifThenElse .., _
  | .bot .., _ | .deadMutBorrow .., _ | .deadShrBorrow .., _ | .variants .., _ => trivial

/-- **The peeled form gives the unpeeled stored form** (hence `Env.OuterAnchViews_m147D`,
    `Env.OuterAnchChild_m148I` and OSV exactly as they are read today). -/
theorem Value.AnchStoredP_m155I.toStored {G : Finset Lifetime} {root : Value}
    (h : root.AnchStoredP_m155I G) : root.AnchStored_m151D G := by
  refine ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis hr => ?_,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm => ?_⟩
  · obtain ⟨Q', hr', hv'⟩ := Read.peelW_vis_m155I hr hvis
    simp only [Value.peelW_m155I] at hr'
    exact Value.anchChildOk_of_peelW_m155I (h.child Q' a τ_p₁ τ_c₁ β τ_f _ hv' hr')
  · obtain ⟨Q', hr', hv'⟩ := Read.peelW_vis_m155I hr hvis
    simp only [Value.peelW_m155I] at hr'
    obtain ⟨hm', hR'⟩ := Read.peelW_struct_m155I hm hR
    simp only [Value.peelW_m155I] at hm'
    exact h.mb Q' a τ_p₁ τ_c₁ β τ_f γ _ R ℓ α₀ α τ_p_0 τ_p _ hv' hr' hR' hm'

theorem Env.OuterAnchStoredP_m155I.toStored {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStoredP_m155I Γ Ω) : Env.OuterAnchStored_m151D Γ Ω :=
  fun x root hm => (h x root hm).toStored

/-- The stored conjunct gives m147's OAV. -/
theorem Env.OuterAnchStoredP_m155I.views {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStoredP_m155I Γ Ω) : Env.OuterAnchViews_m147D Γ Ω :=
  h.toStored.views

/-- The stored conjunct gives m148's (C1′). -/
theorem Env.OuterAnchStoredP_m155I.child {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterAnchStoredP_m155I Γ Ω) : Env.OuterAnchChild_m148I Γ Ω :=
  h.toStored.child

/-! ### The write adapter (round m158I) -/

/-- **The write adapter.** A write of a root is a write of the peeled root (at the path with the
    wrapper steps removed) of the peeled node; reads at the written path transport, and the
    stripped path is visible in the peeled root only if the path is visible in the root. -/
theorem Write.peelW_m158I {root out nt : Value} {W : PathElems} (hw : Write root W nt out) :
    ∃ W', Write root.peelW_m155I W' nt.peelW_m155I out.peelW_m155I ∧
      (∀ old, Read root W old → Read root.peelW_m155I W' old.peelW_m155I) ∧
      (root.peelW_m155I.VisibleAlong W' → root.VisibleAlong W) := by
  induction hw with
  | base hP hout =>
      subst hP hout
      refine ⟨[], .base rfl rfl, fun old hr => ?_, fun _ => Value.visibleAlong_nil _⟩
      obtain rfl := Read.det hr (.base rfl rfl)
      exact .base rfl rfl
  | shrLoan hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨W', by simpa only [Value.peelW_m155I] using hw', fun old hr => ?_, fun h => ?_⟩
      · simpa only [Value.peelW_m155I] using hr' old (hr.after_child rfl)
      · simp only [Value.peelW_m155I] at h
        exact Value.visibleAlong_cons.mpr ⟨_, rfl, hv' h⟩
  | ifThenElse hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨W', by simpa only [Value.peelW_m155I] using hw', fun old hr => ?_, fun h => ?_⟩
      · simpa only [Value.peelW_m155I] using hr' old (hr.after_child rfl)
      · simp only [Value.peelW_m155I] at h
        exact Value.visibleAlong_cons.mpr ⟨_, rfl, hv' h⟩
  | var hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.var :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .var rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.cycle :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .cyclicMutBorrow rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | pinnedMutBorrow hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.deref :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .pinnedMutBorrow rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | virtualMutLoan hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.loan :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .virtualMutLoan rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | activatedResLoan hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.loan :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .activatedResLoan rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | activatedResBorrow hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.loan :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .activatedResBorrow rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | cyclicResLoan hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.loan :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .cyclicResLoan rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | bot hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.bot :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .bot rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | deadMutBorrow hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.bot :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .deadMutBorrow rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | deadShrBorrow hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', -⟩ := ih
      refine ⟨.bot :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .deadShrBorrow rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.peelW_m155I, Value.visibleChildAt] at hc
  | derefBox hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨.deref :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .derefBox rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
        simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at hc
        subst hc
        exact Value.visibleAlong_cons.mpr ⟨_, rfl, hv' hcv⟩
  | derefMutBorrow hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨.deref :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .derefMutBorrow rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
        simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at hc
        subst hc
        exact Value.visibleAlong_cons.mpr ⟨_, rfl, hv' hcv⟩
  | fakeMutLoan hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨.loan :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .fakeMutLoan rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
        simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at hc
        subst hc
        exact Value.visibleAlong_cons.mpr ⟨_, rfl, hv' hcv⟩
  | @resLoan v v_n out v_c v'_c rsv vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨.loan :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I]
        exact .resLoan rfl rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, rfl, hr' old (hr.after_child rfl)⟩
      · obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
        cases rsv with
        | false => simp [Value.peelW_m155I, Value.visibleChildAt] at hc
        | true =>
            simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at hc
            subst hc
            exact Value.visibleAlong_cons.mpr ⟨_, rfl, hv' hcv⟩
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hget hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨.field i :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I, Values.peelW_set'_m158I]
        exact .fieldTuple rfl (by rw [Values.peelW_getElem?_m155I, hget]; rfl) rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, by
            simp [Value.childAt, Values.peelW_getElem?_m155I, hget],
          hr' old (hr.after_child (by simpa [Value.childAt] using hget))⟩
      · obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
        simp only [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I, hget,
          Option.map_some, Option.some.injEq] at hc
        subst hc
        exact Value.visibleAlong_cons.mpr ⟨_, by simpa [Value.visibleChildAt] using hget, hv' hcv⟩
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hget hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨.field f :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I, Values.peelW_set'_m158I]
        exact .fieldAdt rfl (by rw [Values.peelW_getElem?_m155I, hget]; rfl) rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, by
            simp [Value.childAt, Values.peelW_getElem?_m155I, hget],
          hr' old (hr.after_child (by simpa [Value.childAt] using hget))⟩
      · obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
        cases cons with
        | false => simp [Value.peelW_m155I, Value.visibleChildAt] at hc
        | true =>
            simp only [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I, hget,
              Option.map_some, Option.some.injEq] at hc
            subst hc
            exact Value.visibleAlong_cons.mpr
              ⟨_, by simpa [Value.visibleChildAt] using hget, hv' hcv⟩
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hget hP hout hinner ih =>
      subst hv hP hout
      obtain ⟨W', hw', hr', hv'⟩ := ih
      refine ⟨.field f :: W', ?_, fun old hr => ?_, fun h => ?_⟩
      · simp only [Value.peelW_m155I, Values.peelW_set'_m158I]
        exact .fieldVariants rfl (by rw [Values.peelW_getElem?_m155I, hget]; rfl) rfl rfl hw'
      · simp only [Value.peelW_m155I]
        exact Read.cons_iff.mpr ⟨_, by
            simp [Value.childAt, Values.peelW_getElem?_m155I, hget],
          hr' old (hr.after_child (by simpa [Value.childAt] using hget))⟩
      · obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
        have hc' : n < V.length ∧ υ_f.peelW_m155I = c := by
          simpa [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I,
            hget] using hc
        obtain ⟨hn, rfl⟩ := hc'
        exact Value.visibleAlong_cons.mpr
          ⟨_, by simp [Value.visibleChildAt, hn, hget], hv' hcv⟩

/-! ### Leaf writes (round m158I) -/

/-- `Value.AnchStored_m151D.write_noCfg_m154D` with `hdir` asked against the target set only. -/
theorem Value.AnchStored_m151D.write_noCfgG_m158I {G : Finset Lifetime} {root out old nt : Value}
    {W : PathElems} (h : root.AnchStored_m151D G) (hr : Read root W old)
    (hw : Write root W nt out)
    (hvis : ∀ e c, nt.visibleChildAt e = some c → e = .loan ∧ c = old)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hfml : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hdir : nt.AnchChildOk_m148I (· ∈ G)) :
    out.AnchStored_m151D G := by
  refine ⟨fun Q a τ_p₁ τ_c₁ β τ_f c hvis' hrQ => ?_,
    fun Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis' hrQ hR hrM => ?_⟩
  · obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := Value.anchor_back_noCfg_m154D hr hw hvis harl hvis' hrQ
    have hd := h.child Q₀ a τ_p₁ τ_c₁ β τ_f c₀ hv₀ hr₀
    rcases hrel with rfl | ⟨Z, -, hwc⟩
    · exact hd
    · cases Z with
      | nil =>
          have hc : nt = c := Read.det hwc.readback (.base rfl rfl)
          rw [← hc]
          exact hdir
      | cons e Z => exact Write.anchChildOk_of_cons_m154D hwc _ hd
  · obtain ⟨Q₀, c₀, hv₀, hr₀, hrel⟩ := Value.anchor_back_noCfg_m154D hr hw hvis harl hvis' hrQ
    rcases hrel with rfl | ⟨Z, -, hwc⟩
    · exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR hrM
    · cases Z with
      | nil =>
          have hc : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
          exact absurd hc (hfml γ v)
      | cons e Z =>
          obtain ⟨v₀, rfl, hwv, -⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
          rcases hwv.read_cases hrM with ⟨hdisj, hr₁⟩ | ⟨S, rfl, hnS⟩ |
            ⟨S, hZS, hSne, m, hm, hwm⟩
          · have hR₀ : v₀.StructAlong R :=
              (hwv.structAlong_iff_m637 R fun e S he => hdisj.left ⟨e :: S, he.symm⟩).mp
                hR
            exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w hv₀ hr₀ hR₀ hr₁
          · cases S with
            | nil =>
                exact absurd (Read.det (.base rfl rfl) hnS) (hmb ℓ α₀ α τ_p_0 τ_p w)
            | cons e' S =>
                have hvz := (Read.visibleAlong_append hwv.readback (e' :: S)).mp
                  hR.visibleAlong_m151D
                obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvz.right
                have he' := (hvis e' c' hc').left
                rcases hR.edges_m151D e' (List.mem_append_right Z List.mem_cons_self) with
                  h1 | ⟨i, h1⟩
                · rw [he'] at h1
                  cases h1
                · rw [he'] at h1
                  cases h1
          · cases S with
            | nil => exact absurd rfl hSne
            | cons e' S =>
                obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwm
                have hR₀ : v₀.StructAlong R :=
                  (hwv.structAlong_iff_m637 R fun e'' S'' he => by
                    have := congrArg List.length he
                    rw [hZS] at this
                    simp at this).mp hR
                exact h.mb Q₀ a τ_p₁ τ_c₁ β τ_f γ v₀ R ℓ α₀ α τ_p_0 τ_p w₀ hv₀ hr₀ hR₀ hm

/-- The peel of a node with no visible child keeps that property. -/
theorem Value.leaf_peelW_vis_m160A {nt : Value} (hv : ∀ e, nt.visibleChildAt e = none) :
    ∀ e, nt.peelW_m155I.visibleChildAt e = none := by
  intro e
  cases nt with
  | shrLoan vis ℓ α w => exact absurd (hv .loan) (by simp [Value.visibleChildAt])
  | ifThenElse s b w τ₀ τ => exact absurd (hv .ifThenElse) (by simp [Value.visibleChildAt])
  | mutBorrow ℓ α₀ α p₀ p w => exact absurd (hv .deref) (by simp [Value.visibleChildAt])
  | fakeMutLoan γ w => exact absurd (hv .loan) (by simp [Value.visibleChildAt])
  | box w => exact absurd (hv .deref) (by simp [Value.visibleChildAt])
  | tuple vs =>
      cases e with
      | field i =>
          have := hv (.field i)
          simp only [Value.visibleChildAt] at this
          simp [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I, this]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.visibleChildAt]
  | adt T n cons αs ts vs ηs ζ φ =>
      cases cons with
      | false => simp [Value.peelW_m155I, Value.visibleChildAt]
      | true =>
          cases e with
          | field i =>
              have := hv (.field i)
              simp only [Value.visibleChildAt] at this
              simp [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I, this]
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.peelW_m155I, Value.visibleChildAt]
  | variants T n ts vs V =>
      cases e with
      | field i =>
          have := hv (.field i)
          simpa [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I] using this
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.visibleChildAt]
  | resLoan rsv ℓ α₀ α p w vis β₀ β f ts =>
      cases rsv with
      | true => exact absurd (hv .loan) (by simp [Value.visibleChildAt])
      | false => simp [Value.peelW_m155I, Value.visibleChildAt]
  | bot ov τ =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.visibleChildAt]
      | some w => simp [Value.peelW_m155I, Value.visibleChildAt]
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.visibleChildAt]
      | some w => simp [Value.peelW_m155I, Value.visibleChildAt]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.visibleChildAt]
      | some w => simp [Value.peelW_m155I, Value.visibleChildAt]
  | activatedResLoan | mutLoan | virtualMutLoan | cyclicResLoan | cyclicMutLoan | lit | var
  | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | fnPtr =>
      simp [Value.peelW_m155I, Value.visibleChildAt]

/-- A node that is not a wrapper (shared loan or conditional) has a peel with the same head:
    the facts the per-root form reads of a written node transport to its peel. -/
theorem Value.head_peelW_m160A {nt : Value}
    (hsl : ∀ vis ℓ α w, nt ≠ .shrLoan vis ℓ α w)
    (hite : ∀ s b w τ₀ τ, nt ≠ .ifThenElse s b w τ₀ τ) :
    ((∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c) →
      ∀ a τ_p₁ τ_c₁ β τ_f c, nt.peelW_m155I ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c) ∧
    ((∀ γ v, nt ≠ .fakeMutLoan γ v) → ∀ γ v, nt.peelW_m155I ≠ .fakeMutLoan γ v) ∧
    ((∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∀ ℓ α₀ α τ_p_0 τ_p w, nt.peelW_m155I ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    (∀ S : Lifetime → Prop, nt.AnchChildOk_m148I S → nt.peelW_m155I.AnchChildOk_m148I S) := by
  cases nt with
  | shrLoan vis ℓ α w => exact absurd rfl (hsl vis ℓ α w)
  | ifThenElse s b w τ₀ τ => exact absurd rfl (hite s b w τ₀ τ)
  | activatedResLoan a p c β f w =>
      exact ⟨fun h => absurd rfl (h a p c β f w), fun _ _ _ he => by
          simp [Value.peelW_m155I] at he,
        fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩
  | fakeMutLoan γ w =>
      exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun h => absurd rfl (h γ w), fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ => trivial⟩
  | mutBorrow ℓ α₀ α p₀ p w =>
      exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun h => absurd rfl (h ℓ α₀ α p₀ p w), fun _ _ => trivial⟩
  | mutLoan | virtualMutLoan | resLoan | cyclicResLoan =>
      exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ h => by simpa [Value.peelW_m155I, Value.AnchChildOk_m148I] using h⟩
  | cyclicMutLoan =>
      exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ h => by simp [Value.AnchChildOk_m148I] at h⟩
  | bot ov τ =>
      cases ov with
      | none =>
          exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩
      | some w =>
          exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none =>
          exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩
      | some w =>
          exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩
      | some w =>
          exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩
  | lit | var | tuple | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | box | adt | fnPtr | variants =>
      exact ⟨fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ => trivial⟩

/-- A leaf node (no visible child) is not a wrapper. -/
theorem Value.leaf_not_wrapper_m160A {nt : Value} (hv : ∀ e, nt.visibleChildAt e = none) :
    (∀ vis ℓ α w, nt ≠ .shrLoan vis ℓ α w) ∧ (∀ s b w τ₀ τ, nt ≠ .ifThenElse s b w τ₀ τ) :=
  ⟨fun vis ℓ α w he => by
      have := hv .loan
      rw [he] at this
      simp [Value.visibleChildAt] at this,
    fun s b w τ₀ τ he => by
      have := hv .ifThenElse
      rw [he] at this
      simp [Value.visibleChildAt] at this⟩

/-- **A leaf write keeps the peeled per-root form**, at any position of the root (below wrappers
    included), with (C1′) of the written node asked against the target set only. -/
theorem Value.AnchStoredP_m155I.write_leaf_m158I {G : Finset Lifetime}
    {root out old nt : Value} {W : PathElems} (h : root.AnchStoredP_m155I G)
    (hw : Write root W nt out) (hr : Read root W old)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hdir : nt.AnchChildOk_m148I (· ∈ G)) : out.AnchStoredP_m155I G := by
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  have hv' := Value.leaf_peelW_vis_m160A hv
  obtain ⟨hsl, hite⟩ := Value.leaf_not_wrapper_m160A hv
  obtain ⟨harl', -, -, hdir'⟩ := Value.head_peelW_m160A hsl hite
  unfold Value.AnchStoredP_m155I at h ⊢
  refine h.write_noCfgG_m158I (hr' old hr) hw' (fun e c hc => ?_) (harl' harl)
    (fun γ v he => ?_) (fun ℓ α₀ α τ_p_0 τ_p w he => ?_) (hdir' _ hdir)
  · rw [hv' e] at hc
    cases hc
  · have := hv' .loan
    rw [he] at this
    simp [Value.visibleChildAt] at this
  · have := hv' .deref
    rw [he] at this
    simp [Value.visibleChildAt] at this

/-- **Reorg-Pin keeps the peeled per-root form**: a mutable borrow becomes a pinned one. -/
theorem Value.AnchStoredP_m155I.pin_m160A {G : Finset Lifetime} {root out : Value}
    {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
    {w : Value} (h : root.AnchStoredP_m155I G)
    (hr : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : Write root W (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p τ_c w) out) :
    out.AnchStoredP_m155I G :=
  h.write_leaf_m158I hw hr
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he) trivial

/-- **The hidden shared-loan wrapper keeps the peeled per-root form** (it is the identity on the
    peeled root). -/
theorem Value.AnchStoredP_m155I.shrWrap_m160A {G : Finset Lifetime} {root out m : Value}
    {W : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : root.AnchStoredP_m155I G) (hr : Read root W m)
    (hw : Write root W (.shrLoan vis ℓ α m) out) : out.AnchStoredP_m155I G := by
  unfold Value.AnchStoredP_m155I at h ⊢
  rwa [Value.AnchStep_shrWrap_m155I hr hw]

/-- **A shared borrow written over a node keeps the peeled per-root form.** -/
theorem Value.AnchStoredP_m155I.shrBorrowWrite_m160A {G : Finset Lifetime}
    {root out old : Value} {W : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty}
    (h : root.AnchStoredP_m155I G) (hr : Read root W old)
    (hw : Write root W (.shrBorrow ℓ α₀ τ₀ α τ) out) : out.AnchStoredP_m155I G :=
  h.write_leaf_m158I hw hr
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he) trivial

/-- m155's `anchStep_leaf`: a leaf write, with (C1′) of the written node against every target
    set containing the target's BC view and initial lifetimes. -/
theorem Value.AnchStep_m155I.leaf_m158I {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hv : ∀ e, nt.visibleChildAt e = none)
    (harl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hdir : ∀ G : Finset Lifetime, out.toBC.lifetimes ∪ out.initLfts ⊆ G →
      nt.AnchChildOk_m148I (· ∈ G)) :
    root.AnchStep_m155I out :=
  fun G hG h => h.write_leaf_m158I hw hr hv harl (hdir G hG)

/-- m155's `anchStep_fold`: a write of a folded value over a folded value. -/
theorem Value.AnchStep_m155I.fold_m158I {root out : Value} {Q : PathElems} {T T' : String}
    {n n' : Nat} {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs vs' : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hr : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hw : Write root Q (.adt T' n' false h' τs' vs' ηs' ζ' φ') out) : root.AnchStep_m155I out :=
  Value.AnchStep_m155I.leaf_m158I hr hw
    (fun e => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial)

/-! ### Reading a configuration of the peeled root back (round m160A)

A configuration of the peeled root is a configuration of the root along a path with wrapper
steps inserted: what the call entry needs to read the caller's validity and `hidden_pinned` 2
along the root itself. -/

/-- **Every value reaches, through its wrapper layers, a node that is not a wrapper with the
    same peel**, along a visible path with no `.cycle` step. -/
theorem Value.unwrap_m160A : ∀ x : Value, ∃ Z x₀, Read x Z x₀ ∧ x.VisibleAlong Z ∧
    PathElem.cycle ∉ Z ∧ x₀.peelW_m155I = x.peelW_m155I ∧
    (∀ vis ℓ α w, x₀ ≠ .shrLoan vis ℓ α w) ∧ (∀ s b w τ₀ τ, x₀ ≠ .ifThenElse s b w τ₀ τ)
  | .shrLoan vis ℓ α v => by
      obtain ⟨Z, x₀, hr, hv, hc, hp, h1, h2⟩ := Value.unwrap_m160A v
      refine ⟨.loan :: Z, x₀, Read.cons_iff.mpr ⟨v, rfl, hr⟩,
        Value.visibleAlong_cons.mpr ⟨v, rfl, hv⟩, ?_, by simp [Value.peelW_m155I, hp], h1, h2⟩
      simp [hc]
  | .ifThenElse s b v τ₀ τ => by
      obtain ⟨Z, x₀, hr, hv, hc, hp, h1, h2⟩ := Value.unwrap_m160A v
      refine ⟨.ifThenElse :: Z, x₀, Read.cons_iff.mpr ⟨v, rfl, hr⟩,
        Value.visibleAlong_cons.mpr ⟨v, rfl, hv⟩, ?_, by simp [Value.peelW_m155I, hp], h1, h2⟩
      simp [hc]
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .deadMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan ..
  | .fakeMutLoan .. | .shrBorrow .. | .deadShrBorrow .. | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan .. | .cyclicResLoan .. | .box ..
  | .adt .. | .bot .. | .fnPtr .. | .variants .. =>
      ⟨[], _, .base rfl rfl, Value.visibleAlong_nil _, List.not_mem_nil, rfl,
        (fun _ _ _ _ he => by cases he), fun _ _ _ _ _ he => by cases he⟩

/-- A visible step of the peel of a node that is not a wrapper is the peel of a visible step of
    the node. -/
theorem Value.visibleChildAt_peelW_back_m160A {x c' : Value} {e : PathElem}
    (hsl : ∀ vis ℓ α w, x ≠ .shrLoan vis ℓ α w) (hite : ∀ s b w τ₀ τ, x ≠ .ifThenElse s b w τ₀ τ)
    (h : x.peelW_m155I.visibleChildAt e = some c') :
    ∃ c, x.visibleChildAt e = some c ∧ x.childAt e = some c ∧ c.peelW_m155I = c' := by
  cases x with
  | shrLoan vis ℓ α w => exact absurd rfl (hsl vis ℓ α w)
  | ifThenElse s b w τ₀ τ => exact absurd rfl (hite s b w τ₀ τ)
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I,
            Option.map_eq_some_iff] at h
          obtain ⟨c, hc, rfl⟩ := h
          exact ⟨c, by simp [Value.visibleChildAt, hc], by simp [Value.childAt, hc], rfl⟩
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | adt T n cons αs ts vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I,
                Option.map_eq_some_iff] at h
              obtain ⟨c, hc, rfl⟩ := h
              exact ⟨c, by simp [Value.visibleChildAt, hc], by simp [Value.childAt, hc], rfl⟩
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.peelW_m155I, Value.visibleChildAt] at h
      | false => simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | variants T n ts vs V =>
      cases e with
      | field i =>
          have h' : n < V.length ∧ ∃ c, vs[i]? = some c ∧ c.peelW_m155I = c' := by
            simpa [Value.peelW_m155I, Value.visibleChildAt, Values.peelW_getElem?_m155I] using h
          obtain ⟨hn, c, hc, rfl⟩ := h'
          exact ⟨c, by simp [Value.visibleChildAt, hn, hc], by simp [Value.childAt, hc], rfl⟩
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | mutBorrow ℓ α₀ α p₀ p w =>
      cases e with
      | deref =>
          simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at h
          exact ⟨w, rfl, rfl, h⟩
      | var | field | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | fakeMutLoan γ w =>
      cases e with
      | loan =>
          simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at h
          exact ⟨w, rfl, rfl, h⟩
      | var | field | deref | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | box w =>
      cases e with
      | deref =>
          simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at h
          exact ⟨w, rfl, rfl, h⟩
      | var | field | loan | cycle | bot | ifThenElse =>
          simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | resLoan rsv ℓ α₀ α p w vis β₀ β f ts =>
      cases rsv with
      | true =>
          cases e with
          | loan =>
              simp only [Value.peelW_m155I, Value.visibleChildAt, Option.some.injEq] at h
              exact ⟨w, rfl, rfl, h⟩
          | var | field | deref | cycle | bot | ifThenElse =>
              simp [Value.peelW_m155I, Value.visibleChildAt] at h
      | false => simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.visibleChildAt] at h
      | some w => simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.visibleChildAt] at h
      | some w => simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.peelW_m155I, Value.visibleChildAt] at h
      | some w => simp [Value.peelW_m155I, Value.visibleChildAt] at h
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | cyclicResLoan | fnPtr =>
      simp [Value.peelW_m155I, Value.visibleChildAt] at h

/-- **A visible read of the peeled root is the peel of a visible read of the root**, ending at a
    node that is not a wrapper. -/
theorem Read.peelW_back_vis_m160A : ∀ {Q' : PathElems} {root x' : Value},
    Read root.peelW_m155I Q' x' → root.peelW_m155I.VisibleAlong Q' →
    ∃ Q x, Read root Q x ∧ root.VisibleAlong Q ∧ x.peelW_m155I = x' ∧
      (∀ vis ℓ α w, x ≠ .shrLoan vis ℓ α w) ∧ (∀ s b w τ₀ τ, x ≠ .ifThenElse s b w τ₀ τ)
  | [], root, x', hr, _ => by
      obtain rfl := Read.det hr (.base rfl rfl)
      obtain ⟨Z, x₀, hrz, hvz, -, hp, h1, h2⟩ := Value.unwrap_m160A root
      exact ⟨Z, x₀, hrz, hvz, hp, h1, h2⟩
  | e :: Q', root, x', hr, hv => by
      obtain ⟨Z, x₀, hrz, hvz, -, hp, h1, h2⟩ := Value.unwrap_m160A root
      rw [← hp] at hr hv
      obtain ⟨c', hc', hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hr
      have hdc : d = c' := Option.some.inj (hd.symm.trans (Value.childAt_of_visibleChildAt hc'))
      subst hdc
      obtain ⟨c, hcv0, hch, hcp⟩ := Value.visibleChildAt_peelW_back_m160A h1 h2 hc'
      subst hcp
      obtain ⟨Q, x, hrQ, hvQ, hpx, h1', h2'⟩ := Read.peelW_back_vis_m160A hdx hcv
      exact ⟨Z ++ e :: Q, x, hrz.append (Read.cons_iff.mpr ⟨c, hch, hrQ⟩),
        (Read.visibleAlong_append hrz _).mpr ⟨hvz, Value.visibleAlong_cons.mpr ⟨c, hcv0, hvQ⟩⟩,
        hpx, h1', h2'⟩

/-- A node that is not a wrapper and peels to an activated reserved loan, a fake loan or a
    mutable borrow is that node, with the peel inside. -/
theorem Value.peelW_inv_m160A {x : Value}
    (hsl : ∀ vis ℓ α w, x ≠ .shrLoan vis ℓ α w) (hite : ∀ s b w τ₀ τ, x ≠ .ifThenElse s b w τ₀ τ) :
    (∀ a τ_p₁ τ_c₁ β τ_f c', x.peelW_m155I = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c' →
      ∃ c, x = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c ∧ c.peelW_m155I = c') ∧
    (∀ γ v', x.peelW_m155I = .fakeMutLoan γ v' → ∃ v, x = .fakeMutLoan γ v ∧ v.peelW_m155I = v') ∧
    (∀ ℓ α₀ α τ_p_0 τ_p w', x.peelW_m155I = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' →
      ∃ w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ w.peelW_m155I = w') := by
  cases x with
  | shrLoan vis ℓ α w => exact absurd rfl (hsl vis ℓ α w)
  | ifThenElse s b w τ₀ τ => exact absurd rfl (hite s b w τ₀ τ)
  | activatedResLoan a p c β f w =>
      refine ⟨fun _ _ _ _ _ _ he => ?_, fun _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
      simp only [Value.peelW_m155I, Value.activatedResLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨w, rfl, rfl⟩
  | fakeMutLoan γ w =>
      refine ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ he => ?_,
        fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
      simp only [Value.peelW_m155I, Value.fakeMutLoan.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨w, rfl, rfl⟩
  | mutBorrow ℓ α₀ α p₀ p w =>
      refine ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ he => by simp [Value.peelW_m155I] at he, fun _ _ _ _ _ _ he => ?_⟩
      simp only [Value.peelW_m155I, Value.mutBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨w, rfl, rfl⟩
  | bot ov τ =>
      cases ov with
      | none =>
          exact ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
      | some w =>
          exact ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none =>
          exact ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
      | some w =>
          exact ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          exact ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
      | some w =>
          exact ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ he => by simp [Value.peelW_m155I] at he,
            fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩
  | lit | var | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | cyclicResLoan | box | adt | fnPtr | variants =>
      exact ⟨fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ he => by simp [Value.peelW_m155I] at he,
        fun _ _ _ _ _ _ he => by simp [Value.peelW_m155I] at he⟩

/-- The lifetime (C1′) asks of a node that is not a wrapper is that of its peel. -/
theorem Value.anchChildLft_peelW_m160A {x : Value}
    (hsl : ∀ vis ℓ α w, x ≠ .shrLoan vis ℓ α w) (hite : ∀ s b w τ₀ τ, x ≠ .ifThenElse s b w τ₀ τ) :
    x.peelW_m155I.anchChildLft_m151D = x.anchChildLft_m151D := by
  cases x with
  | shrLoan vis ℓ α w => exact absurd rfl (hsl vis ℓ α w)
  | ifThenElse s b w τ₀ τ => exact absurd rfl (hite s b w τ₀ τ)
  | bot ov τ =>
      cases ov with
      | none => rfl
      | some w => rfl
  | deadMutBorrow α p₀ p c₀ c ov =>
      cases ov with
      | none => rfl
      | some w => rfl
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => rfl
      | some w => rfl
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr | variants => rfl

/-- **A configuration path through wrappers is pinnable** for every set of lifetimes, in a root
    whose constructor applications carry no hidden lifetime (twin of `Value.anchPinnable_m151D`:
    after the anchor's `.loan`, any visible path of its content). -/
theorem Value.anchPinnableP_m160A {H : Lifetime → Prop} {root c : Value} {Q T : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    (hcl : root.UnfoldedClean) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) (hT : c.VisibleAlong T) :
    root.PinnableAlong H (Q ++ .loan :: T) := by
  have hclA := UnfoldedClean.read hcl hrK
  have hclC : c.UnfoldedClean := UnfoldedClean.child hclA (e := .loan) rfl
  have h2 : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f c).PinnableAlong H (.loan :: T) := by
    intro P₁ e P₂ u hP hu
    cases P₁ with
    | nil =>
        rw [Read.det hu (.base rfl rfl)]
        simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    | cons e₁ P₁' =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hu
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        exact hT.pinnableAlong hclC P₁' e P₂ u hP hdu
  exact (hvis.pinnableAlong hcl).append hrK h2

/-- **No cyclic mutable loan is below wrapper layers of the direct child of a visible activated
    reserved loan** at a state with `closed_cycles` (twin of
    `Env.ClosedCycles.not_anchChild_cyclic_m151D`). -/
theorem Env.ClosedCycles.not_anchChild_cyclicP_m160A {Ω : Env} (hcc : Ω.ClosedCycles)
    {i : Nat} {x : String} {root c : Value} {Q Z : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f' : BC.Ty} {τs : List BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) (hZ : PathElem.cycle ∉ Z)
    (hrZ : Read c Z (.cyclicMutLoan vis ℓ Α_c α τ_f' τs)) : False := by
  have hlook : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrL : EnvRead Ω ⟨i, Q ++ PathElem.loan :: Z⟩ (.cyclicMutLoan vis ℓ Α_c α τ_f' τs) :=
    .base hlook (hrK.append (Read.cons_iff.mpr ⟨_, rfl, hrZ⟩))
  obtain ⟨π_b, β', τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := hcc.1 hrL
  obtain ⟨hpos, S, hS⟩ := hpre
  obtain ⟨posb, Pb⟩ := π_b
  simp only at hpos hS
  subst hpos
  have hS' : Pb ++ PathElem.cycle :: S = Q ++ PathElem.loan :: Z := by simpa using hS
  rcases List.append_eq_append_iff.mp hS' with ⟨c', hQ, hc'⟩ | ⟨c', -, hc'⟩
  · cases c' with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hc'
        cases hc'.left
    | cons e c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, -⟩ := hc'
        subst hQ
        cases hb with
        | base hl hrb =>
            obtain rfl : _ = root := Option.some.inj
              ((show Ω.lookup posb = _ from hl).symm.trans
                (show Ω.lookup posb = some root from hlook))
            have hv := Value.visibleAlong_append_read_m151D hvis hrb
            obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
            simp [Value.visibleChildAt] at hd
  · have hm : PathElem.cycle ∈ PathElem.loan :: Z := by
      rw [hc']
      simp
    rcases List.mem_cons.mp hm with he | hm
    · cases he
    · exact hZ hm

end BorrowCheck.LLBCA

end
