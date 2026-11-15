/-
  The unfold stage of BC's Reorg-Subtype-Exists in LLBCα (route R2 of
  `reports/report-reveal.md`, Checkpoints 22, 25): the Adt-Struct unfolds of the spine
  (`SpineUnfolds`, `ExtSubtyping/Factor.lean`) are realized one node at a time by the
  reveal-unfold step of Eval-Match-Adt, at a path of a named binding reached without entering a
  shared loan (`PlainRead`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.RevealPlace
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Factor

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The BC view of a value read along a plain path mentions only lifetimes of the BC view of
    the source. -/
theorem PlainRead.toBC_lifetimes_subset {v w : Value} {P : PathElems} (h : PlainRead v P w) :
    w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  induction h with
  | base _ hv =>
      subst hv
      exact subset_rfl
  | derefBox hv _ _ ih =>
      subst hv
      simpa only [Value.toBC, BC.Value.lifetimes] using ih
  | derefMutBorrow hv _ _ ih =>
      subst hv
      intro z hz
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hz)
  | fakeMutLoan hv _ _ ih =>
      subst hv
      intro z hz
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (ih hz)
  | resLoan hv _ _ ih =>
      subst hv
      intro z hz
      simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (ih hz)))
  | fieldTuple hv hg _ _ ih =>
      subst hv
      intro z hz
      simp only [Value.toBC, BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff,
        Finset.notMem_empty, false_or]
      exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hg), ih hz⟩
  | fieldAdt hv hg _ _ ih =>
      subst hv
      intro z hz
      simp only [Value.toBC, BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff,
        Finset.notMem_empty, false_or]
      exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hg), ih hz⟩

/-- A value read along a plain path of a named binding has a visible BC view: its lifetimes
    are live and not hidden. -/
theorem Env.SimInvariant.plain_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root v : Value} {P : PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hpr : PlainRead root P v) :
    ∀ z ∈ v.toBC.lifetimes, z ∈ Γ.live ∧ z ∉ Γ.hidden := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  intro z hz
  have hz' := hpr.toBC_lifetimes_subset hz
  have hal : root.toBC.AllValidLifetimes Γ.toLftCtx :=
    toBC_allLive ((hwf.bindingsWf _ hmem).weak hwf.declsWf) (hwf.allLive _ hmem) rfl
  refine ⟨BC.Value.AllValidLifetimes.live_of_mem _ hal hz', fun hzH => ?_⟩
  have hdis := hhid.2.2 x root hmem
  exact Lifetimes.not_mem_of_inter_empty hdis hz' hzH

/-- A renaming fixing the lifetimes of the BC view of a well-formed value only moves its layout
    annotations. -/
theorem Value.WellFormed.toBC_layout_substLifetimes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) {σ : Lifetime → Lifetime}
    (hfix : ∀ z ∈ v.toBC.lifetimes, σ z = z) :
    BC.Value.LayoutEquivalent D (v.toBC.substLifetimes σ) v.toBC := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  exact (BC.Value.layoutEquivalent_mapOptLifetimes hD rfl _ hwf.toBC hwf.toBC_closed
    (fun z hz => by simp [hfix z hz])).symm

/-! ### Contexts and environments -/

theorem LftCtx.revealSet_empty {Γ : LftCtx} (hseal : Γ.sealed = false) :
    Γ.revealSet ∅ = Γ := by
  cases Γ
  simp_all [LftCtx.revealSet]

theorem LftCtx.revealSet_revealSet (Γ : LftCtx) (A B : Finset Lifetime) :
    (Γ.revealSet A).revealSet B = Γ.revealSet (A ∪ B) := by
  simp only [LftCtx.revealSet, LftCtx.mk.injEq, and_true, true_and]
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
  tauto

private theorem Env.updateElems_same : ∀ (el : List EnvElem) (i : Nat) (b : Binder) (w : Value),
    (Env.bindings ⟨el⟩)[i]? = some (b, w) → Env.updateElems el i w = el
  | [], _, _, _, h => by simp [Env.bindings] at h
  | .frame :: t, i, b, w, h => by
      simp only [Env.updateElems]
      rw [Env.updateElems_same t i b w (by simpa [Env.bindings] using h)]
  | .binding _ _ :: _, 0, _, _, h => by
      simp only [Env.bindings_cons_binding, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | .binding b₀ w₀ :: t, i + 1, b, w, h => by
      simp only [Env.updateElems]
      rw [Env.updateElems_same t i b w (by simpa using h)]

theorem Env.update_same {Ω : Env} {i : Nat} {b : Binder} {w : Value}
    (h : Ω.bindings[i]? = some (b, w)) : Ω.update i w = Ω := by
  cases Ω with
  | mk el => exact congrArg Env.mk (Env.updateElems_same el i b w h)

theorem Env.update_update (Ω : Env) (i : Nat) (a b : Value) :
    (Ω.update i a).update i b = Ω.update i b :=
  congrArg Env.mk (Env.updateElems_override Ω.elems i a b)

theorem Env.getElem?_bindings_update {Ω : Env} {i : Nat} {b : Binder} {w : Value}
    (h : Ω.bindings[i]? = some (b, w)) (v : Value) :
    (Ω.update i v).bindings[i]? = some (b, v) := by
  rw [Env.bindings_update Ω i v h]
  have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp h).1
  simp [hi]

/-! ### Plain paths -/

theorem PlainRead.append {v w x : Value} {P Q : PathElems} (h₁ : PlainRead v P w)
    (h₂ : PlainRead w Q x) : PlainRead v (P ++ Q) x := by
  induction h₁ with
  | base hP hv =>
      subst hP hv
      exact h₂
  | derefBox hv hP _ ih =>
      subst hP
      exact .derefBox hv rfl (ih h₂)
  | derefMutBorrow hv hP _ ih =>
      subst hP
      exact .derefMutBorrow hv rfl (ih h₂)
  | fakeMutLoan hv hP _ ih =>
      subst hP
      exact .fakeMutLoan hv rfl (ih h₂)
  | resLoan hv hP _ ih =>
      subst hP
      exact .resLoan hv rfl (ih h₂)
  | fieldTuple hv hg hP _ ih =>
      subst hP
      exact .fieldTuple hv hg rfl (ih h₂)
  | fieldAdt hv hg hP _ ih =>
      subst hP
      exact .fieldAdt hv hg rfl (ih h₂)

/-- Writing at a plain path keeps the path plain, now reaching the written value. -/
theorem PlainRead.write {v w a o : Value} {P : PathElems} (hr : PlainRead v P w)
    (hw : Write v P a o) : PlainRead o P a := by
  induction hr generalizing o with
  | base hP hv =>
      subst hP
      cases hw with
      | base _ ho =>
          subst ho
          exact .base rfl rfl
      | _ => simp_all only [reduceCtorEq]
  | derefBox hv hP _ ih =>
      subst hv hP
      cases hw with
      | derefBox hv' hp' ho hw' =>
          injection hv'
          injection hp'
          subst_vars
          exact .derefBox rfl rfl (ih hw')
      | _ => simp_all only [reduceCtorEq]
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      cases hw with
      | derefMutBorrow hv' hp' ho hw' =>
          injection hv'
          injection hp'
          subst_vars
          exact .derefMutBorrow rfl rfl (ih hw')
      | _ => simp_all only [reduceCtorEq]
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      cases hw with
      | fakeMutLoan hv' hp' ho hw' =>
          injection hv'
          injection hp'
          subst_vars
          exact .fakeMutLoan rfl rfl (ih hw')
      | _ => simp_all only [reduceCtorEq]
  | resLoan hv hP _ ih =>
      subst hv hP
      cases hw with
      | resLoan hv' hp' ho hw' =>
          injection hv'
          injection hp'
          subst_vars
          exact .resLoan rfl rfl (ih hw')
      | _ => simp_all only [reduceCtorEq]
  | fieldTuple hv hg hP _ ih =>
      subst hv hP
      cases hw with
      | fieldTuple hv' hg' hp' ho hw' =>
          injection hv'
          injection hp' with he
          injection he
          subst_vars
          obtain rfl := Option.some.inj (hg.symm.trans hg')
          obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hg
          exact .fieldTuple rfl (by simp [hi]) rfl (ih hw')
      | _ => simp_all only [reduceCtorEq]
  | fieldAdt hv hg hP _ ih =>
      subst hv hP
      cases hw with
      | fieldAdt hv' hg' hp' ho hw' =>
          injection hv'
          injection hp' with he
          injection he
          subst_vars
          obtain rfl := Option.some.inj (hg.symm.trans hg')
          obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hg
          exact .fieldAdt rfl (by simp [hi]) rfl (ih hw')
      | _ => simp_all only [reduceCtorEq]

/-- Writing back the value read along a plain path changes nothing. -/
theorem PlainRead.write_self {v w : Value} {P : PathElems} (hr : PlainRead v P w) :
    Write v P w v := by
  induction hr with
  | base hP hv =>
      subst hv
      exact .base hP rfl
  | derefBox hv hP _ ih => exact .derefBox hv hP (by rw [hv]) ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP (by rw [hv]) ih
  | fakeMutLoan hv hP _ ih => exact .fakeMutLoan hv hP (by rw [hv]) ih
  | resLoan hv hP _ ih => exact .resLoan hv hP (by rw [hv]) ih
  | fieldTuple hv hg hP _ ih =>
      refine .fieldTuple hv hg hP ?_ ih
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
      rw [hv, ← he, List.set_getElem_self]
  | fieldAdt hv hg hP _ ih =>
      refine .fieldAdt hv hg hP ?_ ih
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
      rw [hv, ← he, List.set_getElem_self]

/-- A write below a plain path is a write at the path of the parent, updated by the write of
    its child. -/
theorem PlainRead.write_parent {root v x root' v' : Value} {P Q : PathElems}
    (hr : PlainRead root P v) (hw : Write root (P ++ Q) x root') (hc : Write v Q x v') :
    Write root P v' root' := by
  obtain ⟨v₁, v₁', h₁, h₂, h₃⟩ := hw.split
  obtain rfl := Read.det hr.toWriteRead.toRead h₁
  obtain rfl := Write.det hc h₂
  exact h₃

/-- Two successive writes at the same plain path are the second write. -/
theorem PlainRead.overwrite {v w a b o₁ o₂ : Value} {P : PathElems} (hr : PlainRead v P w)
    (h₁ : Write v P a o₁) (h₂ : Write o₁ P b o₂) : Write v P b o₂ := by
  induction hr generalizing o₁ o₂ with
  | base hP hv =>
      subst hP
      cases h₁ with
      | base _ ho₁ =>
          cases h₂ with
          | base _ ho₂ => exact .base rfl ho₂
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq]
  | derefBox hv hP _ ih =>
      subst hv hP
      cases h₁ with
      | derefBox hv₁ hp₁ ho₁ hw₁ =>
          injection hv₁
          injection hp₁
          subst_vars
          cases h₂ with
          | derefBox hv₂ hp₂ ho₂ hw₂ =>
              injection hv₂
              injection hp₂
              subst_vars
              exact .derefBox rfl rfl rfl (ih hw₁ hw₂)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq]
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      cases h₁ with
      | derefMutBorrow hv₁ hp₁ ho₁ hw₁ =>
          injection hv₁
          injection hp₁
          subst_vars
          cases h₂ with
          | derefMutBorrow hv₂ hp₂ ho₂ hw₂ =>
              injection hv₂
              injection hp₂
              subst_vars
              exact .derefMutBorrow rfl rfl rfl (ih hw₁ hw₂)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq]
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      cases h₁ with
      | fakeMutLoan hv₁ hp₁ ho₁ hw₁ =>
          injection hv₁
          injection hp₁
          subst_vars
          cases h₂ with
          | fakeMutLoan hv₂ hp₂ ho₂ hw₂ =>
              injection hv₂
              injection hp₂
              subst_vars
              exact .fakeMutLoan rfl rfl rfl (ih hw₁ hw₂)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq]
  | resLoan hv hP _ ih =>
      subst hv hP
      cases h₁ with
      | resLoan hv₁ hp₁ ho₁ hw₁ =>
          injection hv₁
          injection hp₁
          subst_vars
          cases h₂ with
          | resLoan hv₂ hp₂ ho₂ hw₂ =>
              injection hv₂
              injection hp₂
              subst_vars
              exact .resLoan rfl rfl rfl (ih hw₁ hw₂)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq]
  | fieldTuple hv hg hP _ ih =>
      subst hv hP
      cases h₁ with
      | fieldTuple hv₁ hg₁ hp₁ ho₁ hw₁ =>
          injection hv₁
          injection hp₁ with he₁
          injection he₁
          subst_vars
          obtain rfl := Option.some.inj (hg.symm.trans hg₁)
          obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hg
          cases h₂ with
          | fieldTuple hv₂ hg₂ hp₂ ho₂ hw₂ =>
              injection hv₂
              injection hp₂ with he₂
              injection he₂
              subst_vars
              simp only [List.getElem?_set_self hi, Option.some.injEq] at hg₂
              subst hg₂
              rw [List.set_set]
              exact .fieldTuple rfl hg rfl rfl (ih hw₁ hw₂)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq]
  | fieldAdt hv hg hP _ ih =>
      subst hv hP
      cases h₁ with
      | fieldAdt hv₁ hg₁ hp₁ ho₁ hw₁ =>
          injection hv₁
          injection hp₁ with he₁
          injection he₁
          subst_vars
          obtain rfl := Option.some.inj (hg.symm.trans hg₁)
          obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hg
          cases h₂ with
          | fieldAdt hv₂ hg₂ hp₂ ho₂ hw₂ =>
              injection hv₂
              injection hp₂ with he₂
              injection he₂
              subst_vars
              simp only [List.getElem?_set_self hi, Option.some.injEq] at hg₂
              subst hg₂
              rw [List.set_set]
              exact .fieldAdt rfl hg rfl rfl (ih hw₁ hw₂)
          | _ => simp_all only [reduceCtorEq]
      | _ => simp_all only [reduceCtorEq]

/-! ### The unfold stage -/

/-- The unfold stage of BC's spine (`SpineUnfolds`) read on an LLBCα value `v` whose BC view
    is the source: `u` is `toBC(v)` with Adt-Struct unfolds at binders `γ⃗` of the pool `R`,
    where every unfold node is a folded value met along a plain path (boxes, mutable borrows,
    the current of a reserved loan, tuples, unfolded ADTs; `PlainRead`) and the fields of an
    unfolded node are not unfolded further. Proof-only. -/
inductive PlainUnfolds (D : BC.DeclCtx) : Finset Lifetime → Value → BC.Value → Prop where
  | refl : ∀ {R : Finset Lifetime} {v : Value} {u : BC.Value},
      u = v.toBC →
      PlainUnfolds D R v u
  | box : ∀ {R : Finset Lifetime} {v w : Value} {u b : BC.Value},
      v = .box w →
      u = .box b →
      PlainUnfolds D R w b →
      PlainUnfolds D R v u
  | mutBorrow : ∀ {R : Finset Lifetime} {v w : Value} {u b : BC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow α τ_p b →
      PlainUnfolds D R w b →
      PlainUnfolds D R v u
  | resLoan : ∀ {R : Finset Lifetime} {v w : Value} {u b : BC.Value} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime} {vis : Bool} {τ_p τ_f : BC.Value}
      {τs : List BC.Value},
      v = .resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs →
      u = .resLoan α τ_p b β (latestFuture τ_f τs) →
      PlainUnfolds D R w b →
      PlainUnfolds D R v u
  | tuple : ∀ {R : Finset Lifetime} {v : Value} {u : BC.Value} {ws : List Value}
      {bs : List BC.Value} {Rs : List (Finset Lifetime)},
      v = .tuple ws →
      u = .tuple bs →
      (hlen : ws.length = bs.length) →
      PoolSplit R Rs →
      (hlenR : Rs.length = ws.length) →
      (∀ k (hk : k < ws.length), PlainUnfolds D (Rs[k]'(by omega)) ws[k] (bs[k]'(by omega))) →
      PlainUnfolds D R v u
  | cons : ∀ {R : Finset Lifetime} {v : Value} {u : BC.Value} {T : String} {n : Nat}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {ws : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {bs : List BC.Value}
      {Rs : List (Finset Lifetime)},
      v = .adt T n true αs? τs ws ηs τ_h_0? →
      u = .cons T n τs bs →
      (hlen : ws.length = bs.length) →
      PoolSplit R Rs →
      (hlenR : Rs.length = ws.length) →
      (∀ k (hk : k < ws.length), PlainUnfolds D (Rs[k]'(by omega)) ws[k] (bs[k]'(by omega))) →
      PlainUnfolds D R v u
  /-- An Adt-Struct unfold at the binders `γ⃗` of the pool, of a folded value whose hidden
      list is `η⃗`. -/
  | adtStruct : ∀ {R : Finset Lifetime} {v : Value} {u : BC.Value} {T : String}
      {T_d : BC.TypeDecl} {αs : List (Option Lifetime)} {τs : List BC.Value}
      {ws : List Value} {ηs γs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T 0 false (some αs) τs ws ηs τ_h_0? →
      u = .cons T 0 τs (T_d.fieldTypes 0 αs τs (γs.map some)) →
      D.HasTypeDecl T T_d →
      γs.length = ηs.length →
      γs.toFinset ⊆ R →
      γs.Nodup →
      PlainUnfolds D R v u

/-- Every opaque payload of `Ω'` is frozen in any context in which every opaque payload of `Ω`
    is (the frozen `.var` payloads of the framing). Proof-only. -/
def Env.VarsFrozenKept (Ω Ω' : Env) : Prop :=
  ∀ Γ₀ : LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀) →
    ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀

theorem Env.VarsFrozenKept.refl (Ω : Env) : Env.VarsFrozenKept Ω Ω := fun _ h => h

theorem Env.VarsFrozenKept.trans {Ω Ω' Ω'' : Env} (h : Env.VarsFrozenKept Ω Ω')
    (h' : Env.VarsFrozenKept Ω' Ω'') : Env.VarsFrozenKept Ω Ω'' :=
  fun Γ₀ hv => h' Γ₀ (h Γ₀ hv)

theorem Env.VarsFrozenKept.of_envSubtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Ω Ω' : Env} (hs : EnvSubtype D Δ Ξ Ω Ω') : Env.VarsFrozenKept Ω Ω' :=
  fun _ hv => Call.envSubtype_preserves_var_frozen hs hv

/-- The result of the unfold stage at the value `v` read at the plain path `P` of the named
    binding at position `i`: LLBCα reveals the lists `S` (by Reorg-Subtype-Exists steps) and
    writes `v'` at `P`, whose BC view is `u` with its binders renamed by `σ` onto `S`, up to the
    layout annotations. Proof-only. -/
def UnfoldOut (D : BC.DeclCtx) (Δ : TyVarCtx) (i : Nat) (R : Finset Lifetime) (Γ : LftCtx)
    (Ω : Env) (root : Value) (P : PathElems) (v : Value) (u : BC.Value) : Prop :=
  ∃ (S : Finset Lifetime) (root' v' : Value) (σ : Equiv.Perm Lifetime),
    Reorg D Δ Γ Ω (Γ.revealSet S) (Ω.update i root') ∧
    Env.SimInvariant D Δ (Γ.revealSet S) [] (Ω.update i root') ∧
    Write root P v' root' ∧
    BC.Value.LayoutEquivalent D (u.substLifetimes σ) v'.toBC ∧
    v'.toBC.lifetimes ⊆ v.toBC.lifetimes ∪ S ∧
    S ⊆ Γ.hidden ∧
    (∀ z, z ∉ R → z ∉ S → σ z = z) ∧
    (∀ z ∈ S, σ.symm z ∈ R) ∧
    Env.VarsFrozenKept Ω (Ω.update i root')

/-- The hypotheses of the unfold stage at `v`. Proof-only. -/
def UnfoldIn (D : BC.DeclCtx) (Δ : TyVarCtx) (i : Nat) (x : String) (R : Finset Lifetime)
    (Γ : LftCtx) (Ω : Env) (root : Value) (P : PathElems) (v : Value) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω ∧ Γ.sealed = false ∧
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    PlainRead root P v ∧ ∀ γ ∈ R, γ ∉ Γ.live

/-- Two permutations moving disjoint sets of lifetimes commute. -/
theorem perm_comm_of_supp {σ τ : Equiv.Perm Lifetime} {A B : Lifetime → Prop}
    (hσ : ∀ z, ¬ A z → σ z = z) (hτ : ∀ z, ¬ B z → τ z = z) (hAB : ∀ z, A z → ¬ B z) :
    ∀ z, τ (σ z) = σ (τ z) := by
  have hmapσ : ∀ z, A z → A (σ z) := by
    intro z hz
    by_contra hn
    have h₁ := hσ _ hn
    have h₂ : σ z = z := σ.injective h₁
    rw [h₂] at hn
    exact hn hz
  have hmapτ : ∀ z, B z → B (τ z) := by
    intro z hz
    by_contra hn
    have h₁ := hτ _ hn
    have h₂ : τ z = z := τ.injective h₁
    rw [h₂] at hn
    exact hn hz
  intro z
  by_cases hA : A z
  · rw [hτ _ (hAB _ (hmapσ z hA)), hτ z (hAB z hA)]
  · rw [hσ z hA]
    by_cases hB : B z
    · rw [hσ _ (fun h => hAB _ h (hmapτ z hB))]
    · rw [hτ z hB, hσ z hA]

namespace Call

/-- `unfold_cons_layout` at any existential lifetimes. -/
theorem unfold_cons_layout_at
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts us : List BC.Value} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hwt : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ)
    (hwu : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) us).WellFormedL D Δ)
    (hlen : ts.length = us.length)
    (hr : ∀ i (hi : i < ts.length), BC.Value.LayoutEquivalent D ts[i] us[i]) :
    BC.Value.LayoutEquivalent D (.cons T n ts (T_d.fieldTypes n αs ts γs))
      (.cons T n us (T_d.fieldTypes n αs us γs)) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Value.WellFormedV.adt_iff.mp hwt
  have hU := hd.unique hu
  subst U_d
  have hargs' := (BC.Value.WellFormedL.adt_iff.mp hwu).2
  refine .cons rfl rfl hlen ?_ ?_ ?_
  · intro i hi
    exact ((hr i hi).symm.compatV hD (hargs' _ (List.getElem_mem (by omega)))
      (hargs _ (List.getElem_mem hi))).symm
  · simp only [BC.TypeDecl.fieldTypes, List.length_map]
  · intro k hk
    exact BC.TypeDecl.fieldTypes_layout_args hD hd hτ hlen hargs hargs' hr k hk


theorem bcEnv_layout_substLifetimes_both {D : BC.DeclCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.LayoutEquivalent D Ω Ω') (σ : Lifetime → Lifetime) :
    BC.Env.LayoutEquivalent D (Ω.substLifetimes σ) (Ω'.substLifetimes σ) := by
  unfold BC.Env.LayoutEquivalent BC.Env.substLifetimes at *
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | @cons p q ps qs hp _ ih =>
      obtain ⟨x, τ⟩ := p
      obtain ⟨y, υ⟩ := q
      exact .cons ⟨hp.1, hp.2.substLifetimes σ⟩ ih

theorem bcEnv_substLifetimes_perm_symm (σ : Equiv.Perm Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes σ.symm).substLifetimes σ = Ω := by
  obtain ⟨bs⟩ := Ω
  simp only [BC.Env.substLifetimes, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro ⟨x, τ⟩ _
  have h : (σ : Lifetime → Lifetime) ∘ σ.symm = id := funext σ.apply_symm_apply
  simp only [Function.comp_apply, BC.Value.substLifetimes_comp, h, BC.Value.substLifetimes_id,
    id_eq]

end Call

section UnfoldCases

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {i : Nat} {x : String} {R : Finset Lifetime}
  {Γ : LftCtx} {Ω : Env} {root : Value} {P : PathElems} {v : Value}

theorem UnfoldIn.wellFormed (h : UnfoldIn D Δ i x R Γ Ω root P v) :
    v.WellFormed D Δ Γ ∅ := by
  obtain ⟨hinv, -, hget, -, hpr, -⟩ := h
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  exact (hwf.bindingsWf _ (List.mem_of_getElem? hget)).mutRead hpr.toMutRead

/-- A renaming of the binders onto revealed lifetimes fixes the visible BC view. -/
theorem UnfoldIn.fix (h : UnfoldIn D Δ i x R Γ Ω root P v) {σ : Lifetime → Lifetime}
    {S : Finset Lifetime} (hS : S ⊆ Γ.hidden) (hsupp : ∀ z, z ∉ R → z ∉ S → σ z = z) :
    ∀ z ∈ v.toBC.lifetimes, σ z = z := by
  obtain ⟨hinv, -, hget, -, hpr, hR⟩ := h
  intro z hz
  obtain ⟨hzl, hzh⟩ := hinv.plain_visible hget hpr z hz
  exact hsupp z (fun hzR => hR z hzR hzl) (fun hzS => hzh (hS hzS))

theorem UnfoldIn.child (h : UnfoldIn D Δ i x R Γ Ω root P v) {Q : PathElems} {w : Value}
    (hc : PlainRead v Q w) {R' : Finset Lifetime} (hR : R' ⊆ R) :
    UnfoldIn D Δ i x R' Γ Ω root (P ++ Q) w := by
  obtain ⟨hinv, hseal, hget, hlt, hpr, hfresh⟩ := h
  exact ⟨hinv, hseal, hget, hlt, hpr.append hc, fun γ hγ => hfresh γ (hR hγ)⟩

theorem unfoldOut_refl (h : UnfoldIn D Δ i x R Γ Ω root P v) :
    UnfoldOut D Δ i R Γ Ω root P v v.toBC := by
  obtain ⟨hinv, hseal, hget, -, hpr, -⟩ := h
  have hΓ : Γ.revealSet ∅ = Γ := LftCtx.revealSet_empty hseal
  have hΩ : Ω.update i root = Ω := Env.update_same hget
  refine ⟨∅, root, v, Equiv.refl _, ?_, ?_, hpr.write_self, ?_, ?_, Finset.empty_subset _,
    fun _ _ _ => rfl, fun z hz => absurd hz (Finset.notMem_empty z), ?_⟩
  · rw [hΓ, hΩ]
    exact .refl
  · rw [hΓ, hΩ]
    exact hinv
  · rw [Equiv.coe_refl, BC.Value.substLifetimes_id]
    exact .refl rfl
  · exact Finset.subset_union_left
  · rw [hΩ]
    exact .refl Ω

/-- A congruence along one plain child: the result at the child is written back into the
    parent. -/
theorem unfoldOut_child (hD : D.WellFormed) (h : UnfoldIn D Δ i x R Γ Ω root P v)
    {e : PathElem} {w : Value} {mk : Value → Value}
    (hmk : ∀ w', Write v [e] w' (mk w')) {b u : BC.Value}
    (hout : UnfoldOut D Δ i R Γ Ω root (P ++ [e]) w b)
    (hrel : ∀ (σ : Equiv.Perm Lifetime) (w' : Value),
      BC.Value.LayoutEquivalent D (v.toBC.substLifetimes σ) v.toBC →
      BC.Value.LayoutEquivalent D (b.substLifetimes σ) w'.toBC →
      BC.Value.LayoutEquivalent D (u.substLifetimes σ) (mk w').toBC)
    (hlft : ∀ (w' : Value) (S : Finset Lifetime), w'.toBC.lifetimes ⊆ w.toBC.lifetimes ∪ S →
      (mk w').toBC.lifetimes ⊆ v.toBC.lifetimes ∪ S) :
    UnfoldOut D Δ i R Γ Ω root P v u := by
  obtain ⟨S, root', w', σ, hr, hi, hw, hle, hl, hS, hsupp, hsymm, hvk⟩ := hout
  have hfix := h.fix hS hsupp
  exact ⟨S, root', mk w', σ, hr, hi, h.2.2.2.2.1.write_parent hw (hmk w'),
    hrel σ w' (h.wellFormed.toBC_layout_substLifetimes hD hfix) hle, hlft w' S hl, hS, hsupp,
    hsymm, hvk⟩

/-- **The fields of a tuple or of an unfolded ADT**, unfolded one after the other: after
    the first `m` fields, each of them is written with its own result, the revealed lists
    accumulate and the renamings, which move disjoint lifetimes, compose. -/
theorem unfoldOut_fields (hD : D.WellFormed) {mk : List Value → Value} {ws : List Value}
    {bs : List BC.Value} {Rs : List (Finset Lifetime)}
    (hread : ∀ (ws' : List Value) k (hk : k < ws'.length), PlainRead (mk ws') [.field k] ws'[k])
    (hwrite : ∀ (ws' : List Value) k (w : Value), k < ws'.length →
      Write (mk ws') [.field k] w (mk (ws'.set k w)))
    (hlen : ws.length = bs.length) (hP : PoolSplit R Rs) (hlenR : Rs.length = ws.length)
    (ih : ∀ k (hk : k < ws.length) {Γ' : LftCtx} {Ω' : Env} {root' : Value} {P' : PathElems},
      UnfoldIn D Δ i x (Rs[k]'(by omega)) Γ' Ω' root' P' ws[k] →
      UnfoldOut D Δ i (Rs[k]'(by omega)) Γ' Ω' root' P' ws[k] (bs[k]'(by omega)))
    (hin : UnfoldIn D Δ i x R Γ Ω root P (mk ws)) :
    ∀ m (hm : m ≤ ws.length), ∃ (S : Finset Lifetime) (root' : Value) (ws' : List Value)
      (σ : Equiv.Perm Lifetime),
      Reorg D Δ Γ Ω (Γ.revealSet S) (Ω.update i root') ∧
      Env.SimInvariant D Δ (Γ.revealSet S) [] (Ω.update i root') ∧
      Write root P (mk ws') root' ∧
      ∃ hlen' : ws'.length = ws.length,
      (∀ k (hk : k < m),
        BC.Value.LayoutEquivalent D ((bs[k]'(by omega)).substLifetimes σ)
          (ws'[k]'(by omega)).toBC ∧
        (ws'[k]'(by omega)).toBC.lifetimes ⊆ (ws[k]'(by omega)).toBC.lifetimes ∪ S) ∧
      (∀ k, m ≤ k → ∀ (hk' : k < ws.length), ws'[k]'(by omega) = ws[k]) ∧
      S ⊆ Γ.hidden ∧
      (∀ z, (∀ k (hk : k < m), z ∉ Rs[k]'(by omega)) → z ∉ S → σ z = z) ∧
      (∀ z ∈ S, ∃ k, ∃ hk : k < m, σ.symm z ∈ Rs[k]'(by omega)) ∧
      Env.VarsFrozenKept Ω (Ω.update i root') := by
  obtain ⟨hinv, hseal, hget, hlt, hpr, hfresh⟩ := hin
  have hRs : ∀ k (hk : k < Rs.length), Rs[k] ⊆ R := hP.1
  have hRd : ∀ k j (hk : k < Rs.length) (hj : j < Rs.length), k ≠ j → Disjoint Rs[k] Rs[j] :=
    hP.2
  have hHL : Γ.hidden ⊆ Γ.live := hinv.hiddenCtxWf.1
  intro m
  induction m with
  | zero =>
      intro _
      have hΓ : Γ.revealSet ∅ = Γ := LftCtx.revealSet_empty hseal
      have hΩ : Ω.update i root = Ω := Env.update_same hget
      refine ⟨∅, root, ws, Equiv.refl _, ?_, ?_, hpr.write_self, rfl,
        fun k hk => absurd hk (Nat.not_lt_zero k), fun k _ _ => rfl, Finset.empty_subset _,
        fun _ _ _ => rfl, fun z hz => absurd hz (Finset.notMem_empty z), ?_⟩
      · rw [hΓ, hΩ]
        exact .refl
      · rw [hΓ, hΩ]
        exact hinv
      · rw [hΩ]
        exact .refl Ω
  | succ m ihm =>
      intro hm
      obtain ⟨S, root₁, ws₁, σ₁, hr₁, hi₁, hw₁, hlen₁, hdone, hrest, hS, hsupp₁, hsymm₁, hvk₁⟩ :=
        ihm (by omega)
      have hm₁ : m < ws₁.length := by omega
      have hwm : ws₁[m] = ws[m] := hrest m le_rfl (by omega)
      have hpr₁ : PlainRead root₁ P (mk ws₁) := hpr.write hw₁
      have hget₁ : (Ω.update i root₁).bindings[i]? = some (.named x, root₁) :=
        Env.getElem?_bindings_update hget root₁
      have hlt₁ : i < (Ω.update i root₁).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hlt
      have hin_m : UnfoldIn D Δ i x (Rs[m]'(by omega)) (Γ.revealSet S) (Ω.update i root₁)
          root₁ (P ++ [.field m]) ws[m] := by
        refine ⟨hi₁, rfl, hget₁, hlt₁, ?_, fun γ hγ hγl => hfresh γ (hRs m _ hγ) hγl⟩
        rw [← hwm]
        exact hpr₁.append (hread ws₁ m hm₁)
      obtain ⟨S', root₂, w', σ', hr₂, hi₂, hw₂, hle₂, hl₂, hS', hsupp', hsymm', hvk₂⟩ :=
        ih m (by omega) hin_m
      rw [LftCtx.revealSet_revealSet, Env.update_update] at hr₂ hi₂
      rw [Env.update_update] at hvk₂
      have hS'h : S' ⊆ Γ.hidden := fun z hz => (Finset.mem_sdiff.mp (hS' hz)).1
      have hS'S : ∀ z ∈ S', z ∉ S := fun z hz => (Finset.mem_sdiff.mp (hS' hz)).2
      -- the supports of `σ₁` and `σ'` are disjoint
      have hA : ∀ z, ¬ ((∃ k, ∃ hk : k < m, z ∈ Rs[k]'(by omega)) ∨ z ∈ S) → σ₁ z = z := by
        intro z hz
        simp only [not_or, not_exists] at hz
        exact hsupp₁ z (fun k hk => hz.1 k hk) hz.2
      have hB : ∀ z, ¬ (z ∈ Rs[m]'(by omega) ∨ z ∈ S') → σ' z = z := by
        intro z hz
        simp only [not_or] at hz
        exact hsupp' z hz.1 hz.2
      have hAB : ∀ z, ((∃ k, ∃ hk : k < m, z ∈ Rs[k]'(by omega)) ∨ z ∈ S) →
          ¬ (z ∈ Rs[m]'(by omega) ∨ z ∈ S') := by
        intro z hz hz'
        rcases hz with ⟨k, hk, hzk⟩ | hzS
        · rcases hz' with hzm | hzS'
          · exact Finset.disjoint_left.mp (hRd k m (by omega) (by omega) (by omega)) hzk hzm
          · exact hfresh z (hRs k (by omega) hzk) (hHL (hS'h hzS'))
        · rcases hz' with hzm | hzS'
          · exact hfresh z (hRs m (by omega) hzm) (hHL (hS hzS))
          · exact hS'S z hzS' hzS
      have hcomm := perm_comm_of_supp hA hB hAB
      have hcomp : ((σ₁.trans σ') : Lifetime → Lifetime) = σ₁ ∘ σ' := by
        funext z
        simp only [Equiv.coe_trans, Function.comp_apply]
        exact hcomm z
      -- the written parent
      have hwp : Write root₁ P (mk (ws₁.set m w')) root₂ :=
        hpr₁.write_parent hw₂ (hwrite ws₁ m w' hm₁)
      have hpr₂ : PlainRead root₂ P (mk (ws₁.set m w')) := hpr₁.write hwp
      have hget₂ : (Ω.update i root₂).bindings[i]? = some (.named x, root₂) :=
        Env.getElem?_bindings_update hget root₂
      have hlt₂ : i < (Ω.update i root₂).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hlt
      refine ⟨S ∪ S', root₂, ws₁.set m w', σ₁.trans σ', hr₁.trans hr₂, hi₂,
        hpr.overwrite hw₁ hwp, by rw [List.length_set]; exact hlen₁, ?_, ?_, ?_, ?_, ?_,
        hvk₁.trans hvk₂⟩
      · intro k hk
        by_cases hkm : k < m
        · have hne : m ≠ k := by omega
          have hgk : (ws₁.set m w')[k]'(by rw [List.length_set]; omega) = ws₁[k]'(by omega) :=
            List.getElem_set_ne hne _
          rw [hgk]
          obtain ⟨hlek, hlk⟩ := hdone k hkm
          -- `σ'` fixes the visible view of the earlier field
          have hin_k : UnfoldIn D Δ i x (Rs[m]'(by omega)) (Γ.revealSet S) (Ω.update i root₁)
              root₁ (P ++ [.field k]) (ws₁[k]'(by omega)) :=
            ⟨hi₁, rfl, hget₁, hlt₁, hpr₁.append (hread ws₁ k (by omega)),
              fun γ hγ hγl => hfresh γ (hRs m _ hγ) hγl⟩
          have hfix := hin_k.wellFormed.toBC_layout_substLifetimes hD (hin_k.fix hS' hsupp')
          refine ⟨?_, hlk.trans (Finset.union_subset_union subset_rfl
            Finset.subset_union_left)⟩
          rw [Equiv.coe_trans, ← BC.Value.substLifetimes_comp]
          exact (hlek.substLifetimes σ').trans hfix
        · have hkm' : k = m := by omega
          subst hkm'
          have hgk : (ws₁.set k w')[k]'(by rw [List.length_set]; omega) = w' :=
            List.getElem_set_self _
          rw [hgk]
          -- `σ₁` fixes the visible view of the new field
          have hin₂ : UnfoldIn D Δ i x (Rs[k]'(by omega)) (Γ.revealSet (S ∪ S'))
              (Ω.update i root₂) root₂ (P ++ [.field k]) w' := by
            refine ⟨hi₂, rfl, hget₂, hlt₂, ?_, fun γ hγ hγl => hfresh γ (hRs k _ hγ) hγl⟩
            have h := hpr₂.append (hread (ws₁.set k w') k (by rw [List.length_set]; omega))
            rwa [hgk] at h
          have hin₀ : UnfoldIn D Δ i x R Γ Ω root (P ++ [.field k]) ws[k] := by
            refine ⟨hinv, hseal, hget, hlt, ?_, hfresh⟩
            have h := hpr.append (hread ws k (by omega))
            exact h
          have hfix₁ : ∀ z ∈ w'.toBC.lifetimes, σ₁ z = z := by
            intro z hz
            rcases Finset.mem_union.mp (hl₂ hz) with hz₀ | hzS'
            · refine hin₀.fix hS (fun y hyR hyS => hsupp₁ y (fun j hj hyj => hyR ?_) hyS) z hz₀
              exact hRs j (by omega) hyj
            · refine hA z ?_
              intro hz'
              exact hAB z hz' (Or.inr hzS')
          have hfix := hin₂.wellFormed.toBC_layout_substLifetimes hD hfix₁
          refine ⟨?_, hl₂.trans (Finset.union_subset_union subset_rfl
            Finset.subset_union_right)⟩
          rw [hcomp, ← BC.Value.substLifetimes_comp]
          exact (hle₂.substLifetimes σ₁).trans hfix
      · intro k hk hk'
        have hne : m ≠ k := by omega
        rw [List.getElem_set_ne hne]
        exact hrest k (by omega) hk'
      · exact Finset.union_subset hS hS'h
      · intro z hzR hzS
        simp only [Finset.mem_union, not_or] at hzS
        simp only [Equiv.coe_trans, Function.comp_apply]
        rw [hsupp₁ z (fun k hk => hzR k (by omega)) hzS.1]
        exact hsupp' z (hzR m (by omega)) hzS.2
      · intro z hz
        rw [Equiv.symm_trans_apply]
        rcases Finset.mem_union.mp hz with hzS | hzS'
        · have hσ'z : σ'.symm z = z := by
            rw [Equiv.symm_apply_eq]
            refine (hB z ?_).symm
            exact hAB z (Or.inr hzS)
          rw [hσ'z]
          obtain ⟨k, hk, hmem⟩ := hsymm₁ z hzS
          exact ⟨k, by omega, hmem⟩
        · have hy := hsymm' z hzS'
          have hσ₁y : σ₁.symm (σ'.symm z) = σ'.symm z := by
            rw [Equiv.symm_apply_eq]
            refine (hA _ ?_).symm
            intro hy'
            exact hAB _ hy' (Or.inl hy)
          rw [hσ₁y]
          exact ⟨m, by omega, hy⟩

/-- A family of results at the fields of a parent, assembled into the parent. -/
private theorem unfoldOut_of_fields (hD : D.WellFormed) {mk : List Value → Value}
    {ws : List Value} {bs : List BC.Value} {Rs : List (Finset Lifetime)} {u : BC.Value}
    (hread : ∀ (ws' : List Value) k (hk : k < ws'.length), PlainRead (mk ws') [.field k] ws'[k])
    (hwrite : ∀ (ws' : List Value) k (w : Value), k < ws'.length →
      Write (mk ws') [.field k] w (mk (ws'.set k w)))
    (hlen : ws.length = bs.length) (hP : PoolSplit R Rs) (hlenR : Rs.length = ws.length)
    (ih : ∀ k (hk : k < ws.length) {Γ' : LftCtx} {Ω' : Env} {root' : Value} {P' : PathElems},
      UnfoldIn D Δ i x (Rs[k]'(by omega)) Γ' Ω' root' P' ws[k] →
      UnfoldOut D Δ i (Rs[k]'(by omega)) Γ' Ω' root' P' ws[k] (bs[k]'(by omega)))
    (hin : UnfoldIn D Δ i x R Γ Ω root P (mk ws))
    (hrel : ∀ (σ : Equiv.Perm Lifetime) (ws' : List Value) (hlen' : ws'.length = ws.length),
      BC.Value.LayoutEquivalent D ((mk ws).toBC.substLifetimes σ) (mk ws).toBC →
      (∀ k (hk : k < ws.length), BC.Value.LayoutEquivalent D
        ((bs[k]'(by omega)).substLifetimes σ) (ws'[k]'(by omega)).toBC) →
      BC.Value.LayoutEquivalent D (u.substLifetimes σ) (mk ws').toBC)
    (hlft : ∀ (ws' : List Value) (hlen' : ws'.length = ws.length) (S : Finset Lifetime),
      (∀ k (hk : k < ws.length), (ws'[k]'(by omega)).toBC.lifetimes ⊆
        (ws[k]'(by omega)).toBC.lifetimes ∪ S) →
      (mk ws').toBC.lifetimes ⊆ (mk ws).toBC.lifetimes ∪ S) :
    UnfoldOut D Δ i R Γ Ω root P (mk ws) u := by
  obtain ⟨S, root', ws', σ, hr, hi, hw, hlen', hdone, -, hS, hsupp, hsymm, hvk⟩ :=
    unfoldOut_fields hD hread hwrite hlen hP hlenR ih hin ws.length le_rfl
  have hRs : ∀ k (hk : k < Rs.length), Rs[k] ⊆ R := hP.1
  have hsupp' : ∀ z, z ∉ R → z ∉ S → σ z = z :=
    fun z hzR hzS => hsupp z (fun k hk hzk => hzR (hRs k (by omega) hzk)) hzS
  refine ⟨S, root', mk ws', σ, hr, hi, hw, ?_, ?_, hS, hsupp', ?_, hvk⟩
  · exact hrel σ ws' hlen' (hin.wellFormed.toBC_layout_substLifetimes hD (hin.fix hS hsupp'))
      (fun k hk => (hdone k hk).1)
  · exact hlft ws' hlen' S (fun k hk => (hdone k hk).2)
  · intro z hz
    obtain ⟨k, hk, hmem⟩ := hsymm z hz
    exact hRs k (by omega) hmem

/-- **The unfold stage at a value**, realized by reveal-unfold steps at its unfold nodes. -/
theorem PlainUnfolds.sim (hD : D.WellFormed) {R : Finset Lifetime} {v : Value} {u : BC.Value}
    (h : PlainUnfolds D R v u) :
    ∀ {Γ : LftCtx} {Ω : Env} {root : Value} {P : PathElems},
      UnfoldIn D Δ i x R Γ Ω root P v → UnfoldOut D Δ i R Γ Ω root P v u := by
  induction h with
  | refl hu =>
      intro Γ Ω root P hin
      subst hu
      exact unfoldOut_refl hin
  | @box R v w u b hv hu _ ih =>
      intro Γ Ω root P hin
      subst hv hu
      have hc : PlainRead (.box w) [.deref] w := .derefBox rfl rfl (.base rfl rfl)
      refine unfoldOut_child hD hin (mk := Value.box)
        (fun w' => .derefBox rfl rfl rfl (.base rfl rfl)) (ih (hin.child hc subset_rfl))
        ?_ ?_
      · intro σ w' _ hle
        simp only [Value.toBC, BC.Value.substLifetimes]
        exact .box rfl rfl hle
      · intro w' S hl
        simpa only [Value.toBC, BC.Value.lifetimes] using hl
  | @mutBorrow R v w u b ℓ α₀ α τ_p_0 τ_p hv hu _ ih =>
      intro Γ Ω root P hin
      subst hv hu
      have hc : PlainRead (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w :=
        .derefMutBorrow rfl rfl (.base rfl rfl)
      refine unfoldOut_child hD hin (mk := Value.mutBorrow ℓ α₀ α τ_p_0 τ_p)
        (fun w' => .derefMutBorrow rfl rfl rfl (.base rfl rfl)) (ih (hin.child hc subset_rfl))
        ?_ ?_
      · intro σ w' hfix hle
        simp only [Value.toBC, BC.Value.substLifetimes] at hfix ⊢
        obtain ⟨p', c', he, hp, -⟩ := hfix.mutBorrow_inv
        injection he with hα hp' hc'
        rw [← hα]
        subst hp'
        exact .mutBorrow rfl rfl hp hle
      · intro w' S hl z hz
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz ⊢
        rcases hz with hz | hz
        · tauto
        · have h' := Finset.mem_union.mp (hl hz)
          tauto
  | @resLoan R v w u b ℓ α₀ β₀ α β vis τ_p τ_f τs hv hu _ ih =>
      intro Γ Ω root P hin
      subst hv hu
      have hc : PlainRead (.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs) [.loan] w :=
        .resLoan rfl rfl (.base rfl rfl)
      refine unfoldOut_child hD hin (mk := fun w' => .resLoan true ℓ α₀ α τ_p w' vis β₀ β τ_f τs)
        (fun w' => .resLoan rfl rfl rfl (.base rfl rfl)) (ih (hin.child hc subset_rfl))
        ?_ ?_
      · intro σ w' hfix hle
        simp only [Value.toBC, BC.Value.substLifetimes] at hfix ⊢
        obtain ⟨p', c', f', he, hp, -, hf⟩ := hfix.resLoan_inv
        injection he with hα hp' hc' hβ hf'
        rw [← hα, ← hβ]
        subst hp' hf'
        exact .resLoan rfl rfl hp hle hf
      · intro w' S hl z hz
        simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz ⊢
        rcases hz with (((hz | hz) | hz) | hz) | hz
        · tauto
        · tauto
        · have h' := Finset.mem_union.mp (hl hz)
          tauto
        · tauto
        · tauto
  | @tuple R v u ws bs Rs hv hu hlen hP hlenR _ ih =>
      intro Γ Ω root P hin
      subst hv hu
      refine unfoldOut_of_fields hD (mk := Value.tuple)
        (fun ws' k hk => .fieldTuple rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
        (fun ws' k w hk => .fieldTuple rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl))
        hlen hP hlenR ih hin ?_ ?_
      · intro σ ws' hlen' _ hall
        simp only [Value.toBC, BC.Value.substLifetimes]
        refine .tuple rfl rfl (by simp only [List.length_map]; omega) fun k hk => ?_
        simp only [List.getElem_map]
        exact hall k (by simp only [List.length_map] at hk; omega)
      · intro ws' hlen' S hall z hz
        simp only [Value.toBC, BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff,
          Finset.notMem_empty, false_or, Finset.mem_union, List.mem_map] at hz ⊢
        obtain ⟨τ, ⟨w, hw, rfl⟩, hzτ⟩ := hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        rcases Finset.mem_union.mp (hall k (by omega) hzτ) with h | h
        · exact Or.inl ⟨_, ⟨_, List.getElem_mem (by omega), rfl⟩, h⟩
        · exact Or.inr h
  | @cons R v u T n αs? τs ws ηs τ_h_0? bs Rs hv hu hlen hP hlenR _ ih =>
      intro Γ Ω root P hin
      subst hv hu
      refine unfoldOut_of_fields hD (mk := fun ws => .adt T n true αs? τs ws ηs τ_h_0?)
        (fun ws' k hk => .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
        (fun ws' k w hk => .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl))
        hlen hP hlenR ih hin ?_ ?_
      · intro σ ws' hlen' hfix hall
        simp only [Value.toBC, BC.Value.substLifetimes] at hfix ⊢
        obtain ⟨us, ws₂, he, ⟨hlenτ, hcomp⟩, -⟩ := hfix.cons_inv
        injection he with hT hn hus hws
        subst hus
        refine .cons rfl rfl hlenτ hcomp (by simp only [List.length_map]; omega) fun k hk => ?_
        simp only [List.getElem_map]
        exact hall k (by simp only [List.length_map] at hk; omega)
      · intro ws' hlen' S hall z hz
        simp only [Value.toBC, BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff,
          Finset.notMem_empty, false_or, Finset.mem_union, List.mem_map] at hz ⊢
        obtain ⟨τ, ⟨w, hw, rfl⟩, hzτ⟩ := hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
        rcases Finset.mem_union.mp (hall k (by omega) hzτ) with h | h
        · exact Or.inl ⟨_, ⟨_, List.getElem_mem (by omega), rfl⟩, h⟩
        · exact Or.inr h
  | @adtStruct R v u T T_d αs τs ws ηs γs τ_h_0? hv hu hT hlenγ hγR hγnd =>
      intro Γ Ω root P hin
      subst hv hu
      have hin' := hin
      obtain ⟨hinv, -, hget, hlt, hpr, hfresh⟩ := hin
      obtain ⟨outs, out, hr, hi, hw, htoT, -, hηnd, hηH, -, hsubΩ⟩ :=
        revealPath_sim hD hinv hget hlt hpr hT
      have hHL : Γ.hidden ⊆ Γ.live := hinv.hiddenCtxWf.1
      have hdisj : ∀ γ ∈ γs, γ ∉ ηs := fun γ hγ hγη =>
        hfresh γ (hγR (List.mem_toFinset.mpr hγ)) (hHL (hηH (List.mem_toFinset.mpr hγη)))
      set σ := BC.Lifetime.swapList γs ηs with hσ
      have hmap : γs.map σ = ηs := BC.Lifetime.swapList_map hγnd hηnd hdisj hlenγ
      have hsupp : ∀ z, z ∉ R → z ∉ ηs.toFinset → σ z = z := fun z hzR hzη =>
        BC.Lifetime.swapList_fix (fun hzγ => hzR (hγR (List.mem_toFinset.mpr hzγ)))
          (fun hz => hzη (List.mem_toFinset.mpr hz))
      have hsymm : ∀ z ∈ ηs.toFinset, σ.symm z ∈ R := by
        intro z hz
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz)
        have hk' : k < γs.length := by omega
        have he : σ γs[k] = ηs[k] := by
          have h := congrArg (fun l : List Lifetime => l[k]?) hmap
          simpa [List.getElem?_map, List.getElem?_eq_getElem hk',
            List.getElem?_eq_getElem hk] using h
        rw [← he, Equiv.symm_apply_apply]
        exact hγR (List.mem_toFinset.mpr (List.getElem_mem hk'))
      have hwf := hin'.wellFormed
      have hfixv := hin'.fix hηH hsupp
      have hto : (Value.adt T 0 false (some αs) τs ws ηs τ_h_0?).toBC =
          .adt T (αs.map BC.LftVar.ofOpt) τs := by
        simp only [Value.toBC, coeLft_eq_map]
      have hwfL : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
        hto ▸ hwf.toBC
      have hcl : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed := hto ▸ hwf.toBC_closed
      have hlay := hwf.toBC_layout_substLifetimes hD hfixv
      rw [hto] at hlay hfixv
      simp only [BC.Value.substLifetimes] at hlay
      obtain ⟨ws₂, he, hlenτ, hτ⟩ := hlay.adt_inv
      injection he with hT' hα hws
      subst hws
      have hαfix : αs.map (Option.map σ) = αs := by
        conv_rhs => rw [← List.map_id αs]
        refine List.map_congr_left fun a ha => ?_
        cases a with
        | none => rfl
        | some z =>
            have hz : z ∈ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes := by
              simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset,
                List.mem_flatMap, List.mem_map]
              exact Or.inl ⟨_, ⟨some z, ha, rfl⟩, by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩
            simp only [Option.map_some, id_eq, hfixv z hz]
      have hγ : (γs.map some).map (Option.map σ) = ηs.map some := by
        rw [List.map_map, ← hmap, List.map_map]
        rfl
      have hft := BC.TypeDecl.fieldTypes_substLifetimes (σ := σ)
        (rfl : T_d.fieldTypes 0 αs τs (γs.map some) = _)
      rw [hαfix, hγ] at hft
      obtain ⟨⟨U_d, hu, hα', hτ'⟩, hargs, -⟩ := BC.Value.WellFormedV.adt_iff.mp ⟨hcl, hwfL⟩
      obtain rfl := hT.unique hu
      have hwfL' : (BC.Value.adt T (αs.map BC.LftVar.ofOpt)
          (τs.map (BC.Value.substLifetimes σ))).WellFormedL D Δ.toBC := by
        have h := BC.Value.WellFormedL.substLifetimes σ hwfL
        simp only [BC.Value.substLifetimes] at h
        rwa [← hα] at h
      have hrτ : ∀ k (hk : k < τs.length), BC.Value.LayoutEquivalent D τs[k]
          ((τs.map (BC.Value.substLifetimes σ))[k]'(by simpa using hk)) :=
        fun k hk => (hτ k (by simpa using hk)).symm
      refine ⟨ηs.toFinset, out, .adt T 0 true none τs outs [] none, σ, hr, hi, hw, ?_, ?_, hηH,
        hsupp, hsymm, .of_envSubtype hsubΩ⟩
      · rw [htoT]
        simp only [BC.Value.substLifetimes]
        rw [← hft]
        exact (Call.unfold_cons_layout_at hD hT ⟨hcl, hwfL⟩ hwfL' (by simp) hrτ).symm
      · rw [htoT, hto]
        have hcl' : (BC.Value.adt T (do let a ← αs; pure (BC.LftVar.ofOpt a)) τs).Closed := by
          rw [coeLft_eq_map]
          exact hcl
        have h := BC.Value.cons_fieldTypes_exists_lifetimes_subset (c := 0) (ηs := ηs) hD hT hcl'
        rwa [coeLft_eq_map] at h

/-! ### The unfold stage on the current frame -/

/-- `PlainUnfolds` binding by binding over the bindings of the current frame: the BC
    environment `Ωu` lists the named bindings, each unfolded at its own part of the pool `R`.
    Proof-only. -/
def BindingsPlainUnfolds (D : BC.DeclCtx) :
    Finset Lifetime → List (Binder × Value) → List (String × BC.Value) → Prop
  | _, [], [] => True
  | R, (.anon, _) :: bs, us => BindingsPlainUnfolds D R bs us
  | R, (.named x, v) :: bs, (y, u) :: us =>
      x = y ∧ ∃ R₁ R₂, R₁ ⊆ R ∧ R₂ ⊆ R ∧ Disjoint R₁ R₂ ∧
        PlainUnfolds D R₁ v u ∧ BindingsPlainUnfolds D R₂ bs us
  | _, _, _ => False

/-- The result of the unfold stage on bindings: the named bindings are written with values
    whose BC views are those of `Ωu` renamed by `σ`, up to layout, mentioning only lifetimes of
    the original values and of the revealed `S`. Proof-only. -/
def BindingsUnfoldOut (D : BC.DeclCtx) (σ : Lifetime → Lifetime) (S : Finset Lifetime) :
    List (String × BC.Value) → List (Binder × Value) → List (Binder × Value) → Prop
  | [], [], [] => True
  | us, (.anon, v) :: olds, (b, w) :: news =>
      b = .anon ∧ w = v ∧ BindingsUnfoldOut D σ S us olds news
  | (y, u) :: us, (.named x, v) :: olds, (b, w) :: news =>
      x = y ∧ b = .named x ∧ BC.Value.LayoutEquivalent D (u.substLifetimes σ) w.toBC ∧
        w.toBC.lifetimes ⊆ v.toBC.lifetimes ∪ S ∧ BindingsUnfoldOut D σ S us olds news
  | _, _, _ => False

/-- Composing the renaming with one that fixes the views of the written bindings. -/
theorem BindingsUnfoldOut.trans_fix (hD : D.WellFormed) {Γ : LftCtx} {σ τ : Lifetime → Lifetime}
    {S S' : Finset Lifetime} :
    ∀ {us : List (String × BC.Value)} {olds news : List (Binder × Value)},
      BindingsUnfoldOut D σ S us olds news →
      (∀ p ∈ news, p.2.WellFormed D Δ Γ ∅) →
      (∀ p ∈ olds, ∀ z ∈ p.2.toBC.lifetimes, (p.1 ≠ .anon) → τ z = z) →
      (∀ z ∈ S, τ z = z) → S ⊆ S' →
      BindingsUnfoldOut D (τ ∘ σ) S' us olds news
  | [], [], [], _, _, _, _, _ => trivial
  | us, (.anon, v) :: olds, (b, w) :: news, h, hwf, hfix, hS, hSS' => by
      simp only [BindingsUnfoldOut] at h
      obtain ⟨rfl, rfl, h⟩ := h
      simp only [BindingsUnfoldOut]
      exact ⟨trivial, trivial, BindingsUnfoldOut.trans_fix hD h
        (fun p hp => hwf p (List.mem_cons_of_mem _ hp))
        (fun p hp => hfix p (List.mem_cons_of_mem _ hp)) hS hSS'⟩
  | (y, u) :: us, (.named x, v) :: olds, (b, w) :: news, h, hwf, hfix, hS, hSS' => by
      simp only [BindingsUnfoldOut] at h
      obtain ⟨rfl, rfl, hle, hl, h⟩ := h
      simp only [BindingsUnfoldOut]
      refine ⟨trivial, trivial, ?_, hl.trans (Finset.union_subset_union subset_rfl hSS'),
        BindingsUnfoldOut.trans_fix hD h (fun p hp => hwf p (List.mem_cons_of_mem _ hp))
          (fun p hp => hfix p (List.mem_cons_of_mem _ hp)) hS hSS'⟩
      have hfw : ∀ z ∈ w.toBC.lifetimes, τ z = z := by
        intro z hz
        rcases Finset.mem_union.mp (hl hz) with h | h
        · exact hfix _ List.mem_cons_self z h (by simp)
        · exact hS z h
      rw [← BC.Value.substLifetimes_comp]
      exact (hle.substLifetimes τ).trans
        ((hwf _ List.mem_cons_self).toBC_layout_substLifetimes hD hfw)
  | [], (.named _, _) :: _, _ :: _, h, _, _, _, _ => by simp [BindingsUnfoldOut] at h
  | _ :: _, [], [], h, _, _, _, _ => by simp [BindingsUnfoldOut] at h
  | [], [], _ :: _, h, _, _, _, _ => by simp [BindingsUnfoldOut] at h
  | _ :: _, [], _ :: _, h, _, _, _, _ => by simp [BindingsUnfoldOut] at h
  | _, _ :: _, [], h, _, _, _, _ => by simp only [BindingsUnfoldOut] at h

/-- A named binding of an environment satisfying the simulation invariant has a visible BC
    view. -/
theorem Env.SimInvariant.named_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {y : String} {w : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hmem : (BC.Binder.named y, w) ∈ Ω.bindings) :
    ∀ z ∈ w.toBC.lifetimes, z ∈ Γ.live ∧ z ∉ Γ.hidden := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhid : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.hiddenWf
  intro z hz
  have hal : w.toBC.AllValidLifetimes Γ.toLftCtx :=
    toBC_allLive ((hwf.bindingsWf _ hmem).weak hwf.declsWf) (hwf.allLive _ hmem) rfl
  exact ⟨BC.Value.AllValidLifetimes.live_of_mem _ hal hz,
    fun hzH => Lifetimes.not_mem_of_inter_empty (hhid.2.2 y w hmem) hz hzH⟩

/-- **The unfold stage on the bindings of the current frame**, from position `j` on. -/
theorem BindingsPlainUnfolds.sim (hD : D.WellFormed) :
    ∀ (bs : List (Binder × Value)) (us : List (String × BC.Value)) {R : Finset Lifetime}
      {j : Nat} {Γ : LftCtx} {Ω : Env},
      BindingsPlainUnfolds D R bs us →
      Ω.curFrame.bindings.drop j = bs →
      Env.SimInvariant D Δ Γ [] Ω → Γ.sealed = false → (∀ γ ∈ R, γ ∉ Γ.live) →
      ∃ (S : Finset Lifetime) (Ω' : Env) (σ : Equiv.Perm Lifetime),
        Reorg D Δ Γ Ω (Γ.revealSet S) Ω' ∧ Env.SimInvariant D Δ (Γ.revealSet S) [] Ω' ∧
        Ω'.curFrame.bindings.take j = Ω.curFrame.bindings.take j ∧
        Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length ∧
        BindingsUnfoldOut D σ S us bs (Ω'.curFrame.bindings.drop j) ∧
        S ⊆ Γ.hidden ∧ (∀ z, z ∉ R → z ∉ S → σ z = z) ∧ (∀ z ∈ S, σ.symm z ∈ R) ∧
        Env.VarsFrozenKept Ω Ω' ∧ Ω'.outFrames = Ω.outFrames
  | [], us, R, j, Γ, Ω, h, hdrop, hinv, hseal, _ => by
      cases us with
      | cons => simp [BindingsPlainUnfolds] at h
      | nil =>
          refine ⟨∅, Ω, Equiv.refl _, ?_, ?_, rfl, rfl, ?_, Finset.empty_subset _,
            fun _ _ _ => rfl, fun z hz => absurd hz (Finset.notMem_empty z), .refl Ω, rfl⟩
          · rw [LftCtx.revealSet_empty hseal]
            exact .refl
          · rw [LftCtx.revealSet_empty hseal]
            exact hinv
          · rw [hdrop]
            trivial
  | (.anon, v) :: bs, us, R, j, Γ, Ω, h, hdrop, hinv, hseal, hfresh => by
      simp only [BindingsPlainUnfolds] at h
      have hdrop' : Ω.curFrame.bindings.drop (j + 1) = bs := by
        rw [List.drop_add_one_eq_tail_drop, hdrop]
        rfl
      obtain ⟨S, Ω', σ, hr, hi, htake, hlen, hout, hS, hsupp, hsymm, hvk, hof⟩ :=
        BindingsPlainUnfolds.sim hD bs us h hdrop' hinv hseal hfresh
      have hj : j < Ω.curFrame.bindings.length := by
        by_contra hj
        rw [List.drop_eq_nil_of_le (by omega)] at hdrop
        exact List.cons_ne_nil _ _ hdrop.symm
      have hget : Ω.curFrame.bindings[j] = (.anon, v) := by
        have h := congrArg List.head? hdrop
        simpa [List.head?_drop, List.getElem?_eq_getElem hj] using h
      have hget' : Ω'.curFrame.bindings[j]'(by omega) = (.anon, v) := by
        have h := congrArg (fun l : List (Binder × Value) => l[j]?) htake
        simp only [List.getElem?_take, Nat.lt_add_one, if_true,
          List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show j < Ω'.curFrame.bindings.length by omega)] at h
        rw [Option.some.inj h, hget]
      refine ⟨S, Ω', σ, hr, hi, ?_, hlen, ?_, hS, hsupp, hsymm, hvk, hof⟩
      · have h := congrArg (List.take j) htake
        simpa [List.take_take] using h
      · rw [List.drop_eq_getElem_cons (show j < Ω'.curFrame.bindings.length by omega), hget']
        simp only [BindingsUnfoldOut]
        exact ⟨trivial, trivial, hout⟩
  | (.named x, v) :: bs, us, R, j, Γ, Ω, h, hdrop, hinv, hseal, hfresh => by
      cases us with
      | nil => simp [BindingsPlainUnfolds] at h
      | cons yu us =>
          obtain ⟨y, u⟩ := yu
          simp only [BindingsPlainUnfolds] at h
          obtain ⟨rfl, R₁, R₂, hR₁, hR₂, hR₁₂, hpu, h⟩ := h
          have hj : j < Ω.curFrame.bindings.length := by
            by_contra hj
            rw [List.drop_eq_nil_of_le (by omega)] at hdrop
            exact List.cons_ne_nil _ _ hdrop.symm
          have hgetc : Ω.curFrame.bindings[j]? = some (.named x, v) := by
            have h := congrArg List.head? hdrop
            simpa [List.head?_drop] using h
          have hget : Ω.bindings[j]? = some (.named x, v) := by
            rw [← Env.curFrame_bindings_getElem? hj]
            exact hgetc
          have hHL : Γ.hidden ⊆ Γ.live := hinv.hiddenCtxWf.1
          have hin : UnfoldIn D Δ j x R₁ Γ Ω v [] v :=
            ⟨hinv, hseal, hget, hj, .base rfl rfl, fun γ hγ => hfresh γ (hR₁ hγ)⟩
          obtain ⟨S₁, root', v', σ₁, hr₁, hi₁, hw₁, hle₁, hl₁, hS₁, hsupp₁, hsymm₁, hvk₁⟩ :=
            hpu.sim hD hin
          have hroot : root' = v' := by
            cases hw₁ with
            | base _ ho => exact ho
            | _ => simp_all only [reduceCtorEq]
          subst hroot
          set Ω₁ := Ω.update j root' with hΩ₁
          have hcur₁ : Ω₁.curFrame.bindings = Ω.curFrame.bindings.set j (.named x, root') :=
            Env.curFrame_bindings_update Ω j root' hgetc
          have hdrop₁ : Ω₁.curFrame.bindings.drop (j + 1) = bs := by
            rw [hcur₁, List.drop_set_of_lt (by omega), List.drop_add_one_eq_tail_drop, hdrop]
            rfl
          obtain ⟨S₂, Ω₂, σ₂, hr₂, hi₂, htake₂, hlen₂, hout₂, hS₂, hsupp₂, hsymm₂, hvk₂, hof₂⟩ :=
            BindingsPlainUnfolds.sim hD bs us h hdrop₁ hi₁ rfl
              (fun γ hγ => hfresh γ (hR₂ hγ))
          have hof₁ : Ω₁.outFrames = Ω.outFrames :=
            congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_update_of_lt Ω j root' hj)
          rw [LftCtx.revealSet_revealSet] at hr₂ hi₂
          have hS₂' : S₂ ⊆ Γ.hidden := fun z hz => (Finset.mem_sdiff.mp (hS₂ hz)).1
          have hS₁₂ : ∀ z ∈ S₂, z ∉ S₁ := fun z hz => (Finset.mem_sdiff.mp (hS₂ hz)).2
          -- the two renamings commute
          have hA : ∀ z, ¬ (z ∈ R₁ ∨ z ∈ S₁) → σ₁ z = z := fun z hz => by
            simp only [not_or] at hz
            exact hsupp₁ z hz.1 hz.2
          have hB : ∀ z, ¬ (z ∈ R₂ ∨ z ∈ S₂) → σ₂ z = z := fun z hz => by
            simp only [not_or] at hz
            exact hsupp₂ z hz.1 hz.2
          have hAB : ∀ z, (z ∈ R₁ ∨ z ∈ S₁) → ¬ (z ∈ R₂ ∨ z ∈ S₂) := by
            intro z hz hz'
            rcases hz with hz | hz
            · rcases hz' with hz' | hz'
              · exact Finset.disjoint_left.mp hR₁₂ hz hz'
              · exact hfresh z (hR₁ hz) (hHL (hS₂' hz'))
            · rcases hz' with hz' | hz'
              · exact hfresh z (hR₂ hz') (hHL (hS₁ hz))
              · exact hS₁₂ z hz' hz
          have hcomm := perm_comm_of_supp hA hB hAB
          have hj₂ : j < Ω₂.curFrame.bindings.length := by
            rw [hlen₂, Env.curFrame_bindings_length_update]
            exact hj
          have hget₂ : Ω₂.curFrame.bindings[j] = (.named x, root') := by
            have h := congrArg (fun l : List (Binder × Value) => l[j]?) htake₂
            simp only [List.getElem?_take, Nat.lt_add_one, if_true,
              List.getElem?_eq_getElem hj₂, hcur₁, List.getElem?_set_self hj] at h
            exact Option.some.inj h
          have hmem₂ : ∀ p ∈ Ω₂.curFrame.bindings.drop (j + 1),
              p.2.WellFormed D Δ (Γ.revealSet (S₁ ∪ S₂)) ∅ := by
            intro p hp
            have hwf₂ : Env.WellFormedAndLive D Δ (Γ.revealSet (S₁ ∪ S₂)) Ω₂ := by
              simpa only [Env.consAnonList_nil] using hi₂.core.wellFormedAndLive
            exact hwf₂.bindingsWf p (Env.mem_bindings_of_mem_curFrame (List.mem_of_mem_drop hp))
          refine ⟨S₁ ∪ S₂, Ω₂, σ₁.trans σ₂, hr₁.trans hr₂, hi₂, ?_, ?_, ?_,
            Finset.union_subset hS₁ hS₂', ?_, ?_, hvk₁.trans hvk₂, hof₂.trans hof₁⟩
          · have h := congrArg (List.take j) htake₂
            simp only [List.take_take, Nat.min_def, Nat.le_add_right, if_true] at h
            rw [h, hcur₁, List.take_set_of_le (le_refl j)]
          · rw [hlen₂, Env.curFrame_bindings_length_update]
          · rw [List.drop_eq_getElem_cons hj₂, hget₂]
            simp only [BindingsUnfoldOut]
            have hin₁ : UnfoldIn D Δ j x R₁ (Γ.revealSet S₁) Ω₁ root' [] root' :=
              ⟨hi₁, rfl, Env.getElem?_bindings_update hget root',
                by rw [Env.curFrame_bindings_length_update]; exact hj, .base rfl rfl,
                fun γ hγ => hfresh γ (hR₁ hγ)⟩
            have hfix₂ : ∀ z ∈ root'.toBC.lifetimes, σ₂ z = z := by
              intro z hz
              refine hB z ?_
              intro hz'
              rcases Finset.mem_union.mp (hl₁ hz) with h₀ | h₀
              · obtain ⟨hzl, hzh⟩ := hinv.named_visible (List.mem_of_getElem? hget) z h₀
                rcases hz' with hz' | hz'
                · exact hfresh z (hR₂ hz') hzl
                · exact hzh (hS₂' hz')
              · exact hAB z (Or.inr h₀) hz'
            refine ⟨trivial, trivial, ?_, hl₁.trans (Finset.union_subset_union subset_rfl
              Finset.subset_union_left), ?_⟩
            · rw [Equiv.coe_trans, ← BC.Value.substLifetimes_comp]
              exact (hle₁.substLifetimes σ₂).trans
                (hin₁.wellFormed.toBC_layout_substLifetimes hD hfix₂)
            · have hfn : ((σ₁.trans σ₂) : Lifetime → Lifetime) = σ₁ ∘ σ₂ := by
                funext z
                simp only [Equiv.coe_trans, Function.comp_apply]
                exact hcomm z
              rw [hfn]
              refine hout₂.trans_fix hD (Γ := Γ.revealSet (S₁ ∪ S₂)) hmem₂ ?_ ?_
                Finset.subset_union_right
              · intro p hp z hz hpn
                obtain ⟨b, w⟩ := p
                cases b with
                | anon => exact absurd rfl hpn
                | named y =>
                    have hpΩ : (BC.Binder.named y, w) ∈ Ω.bindings := by
                      have hp' : (BC.Binder.named y, w) ∈ Ω.curFrame.bindings.drop j := by
                        rw [hdrop]
                        exact List.mem_cons_of_mem _ hp
                      exact Env.mem_bindings_of_mem_curFrame (List.mem_of_mem_drop hp')
                    obtain ⟨hzl, hzh⟩ := hinv.named_visible hpΩ z hz
                    refine hA z ?_
                    intro hz'
                    rcases hz' with hz' | hz'
                    · exact hfresh z (hR₁ hz') hzl
                    · exact hzh (hS₁ hz')
              · intro z hz
                exact hA z (fun hz' => hAB z hz' (Or.inr hz))
          · intro z hzR hzS
            simp only [Finset.mem_union, not_or] at hzS
            simp only [Equiv.coe_trans, Function.comp_apply]
            rw [hsupp₁ z (fun h => hzR (hR₁ h)) hzS.1]
            exact hsupp₂ z (fun h => hzR (hR₂ h)) hzS.2
          · intro z hz
            rw [Equiv.symm_trans_apply]
            rcases Finset.mem_union.mp hz with hz₁ | hz₂
            · have h₂ : σ₂.symm z = z := by
                rw [Equiv.symm_apply_eq]
                exact (hB z (hAB z (Or.inr hz₁))).symm
              rw [h₂]
              exact hR₁ (hsymm₁ z hz₁)
            · have hy := hsymm₂ z hz₂
              have h₁ : σ₁.symm (σ₂.symm z) = σ₂.symm z := by
                rw [Equiv.symm_apply_eq]
                exact (hA _ (fun h => hAB _ h (Or.inl hy))).symm
              rw [h₁]
              exact hR₂ hy

/-- The BC view of the written bindings is `Ωu` renamed by `σ`, up to layout. -/
theorem BindingsUnfoldOut.layout {σ : Lifetime → Lifetime} {S : Finset Lifetime} :
    ∀ {us : List (String × BC.Value)} {olds news : List (Binder × Value)},
      BindingsUnfoldOut D σ S us olds news →
      BC.Env.LayoutEquivalent D (BC.Env.substLifetimes σ ⟨us⟩) ⟨bindingsToBC news⟩
  | [], [], [], _ => List.Forall₂.nil
  | us, (.anon, v) :: olds, (b, w) :: news, h => by
      simp only [BindingsUnfoldOut] at h
      obtain ⟨rfl, rfl, h⟩ := h
      simpa [bindingsToBC] using BindingsUnfoldOut.layout h
  | (y, u) :: us, (.named x, v) :: olds, (b, w) :: news, h => by
      simp only [BindingsUnfoldOut] at h
      obtain ⟨rfl, rfl, hle, -, h⟩ := h
      have ih := BindingsUnfoldOut.layout h
      simp only [BC.Env.substLifetimes, BC.Env.LayoutEquivalent] at ih ⊢
      simp only [bindingsToBC, List.filterMap_cons, List.map_cons] at ih ⊢
      exact List.Forall₂.cons ⟨rfl, hle⟩ ih
  | [], (.named _, _) :: _, _ :: _, h => by simp [BindingsUnfoldOut] at h
  | _ :: _, [], [], h => by simp [BindingsUnfoldOut] at h
  | [], [], _ :: _, h => by simp [BindingsUnfoldOut] at h
  | _ :: _, [], _ :: _, h => by simp [BindingsUnfoldOut] at h
  | _, _ :: _, [], h => by simp only [BindingsUnfoldOut] at h

/-- **The unfold stage on an environment**: every named binding of the current frame is
    unfolded (`PlainUnfolds`) at its own part of the pool `R`. -/
theorem EnvPlainUnfolds.sim (hD : D.WellFormed) {R : Finset Lifetime} {Γ : LftCtx} {Ω : Env}
    {Ωu : BC.Env} (h : BindingsPlainUnfolds D R Ω.curFrame.bindings Ωu.bindings)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hfresh : ∀ γ ∈ R, γ ∉ Γ.live) :
    ∃ (S : Finset Lifetime) (Ω' : Env) (σ : Equiv.Perm Lifetime),
      Reorg D Δ Γ Ω (Γ.revealSet S) Ω' ∧ Env.SimInvariant D Δ (Γ.revealSet S) [] Ω' ∧
      BC.Env.LayoutEquivalent D (Ωu.substLifetimes σ) Ω'.toBC ∧
      S ⊆ Γ.hidden ∧ (∀ z, z ∉ R → z ∉ S → σ z = z) ∧ (∀ z ∈ S, σ.symm z ∈ R) ∧
      Env.VarsFrozenKept Ω Ω' ∧ Ω'.outFrames = Ω.outFrames := by
  obtain ⟨S, Ω', σ, hr, hi, -, -, hout, hS, hsupp, hsymm, hvk, hof⟩ :=
    BindingsPlainUnfolds.sim (Δ := Δ) hD _ _ (j := 0) h (List.drop_zero) hinv hseal hfresh
  rw [List.drop_zero] at hout
  exact ⟨S, Ω', σ, hr, hi, hout.layout, hS, hsupp, hsymm, hvk, hof⟩

/-- **Closing the unfold stage**: Reorg-SubstLifetimes `σ⁻¹` renames the revealed lists `S`
    onto BC's binders, so that the BC view becomes BC's unfolded environment `Ωu` up to layout,
    and the BC view of the context gains exactly the binders `σ⁻¹(S)`. -/
theorem unfoldStage_rename {Γ : LftCtx} {Ω : Env} {S R : Finset Lifetime}
    {σ : Equiv.Perm Lifetime} {Ωu : BC.Env}
    (hinv : Env.SimInvariant D Δ (Γ.revealSet S) [] Ω) (hctx : Γ.HiddenCtxWf)
    (hS : S ⊆ Γ.hidden) (hfresh : ∀ γ ∈ R, γ ∉ Γ.live)
    (hsupp : ∀ z, z ∉ R → z ∉ S → σ z = z)
    (hlay : BC.Env.LayoutEquivalent D (Ωu.substLifetimes σ) Ω.toBC) :
    ∃ Ω', Ω' = Ω.substLifetimes σ.symm ∧
      Reorg D Δ (Γ.revealSet S) Ω (LftCtx.substLifetimes σ.symm (Γ.revealSet S)) Ω' ∧
      Env.SimInvariant D Δ (LftCtx.substLifetimes σ.symm (Γ.revealSet S)) [] Ω' ∧
      BC.Env.LayoutEquivalent D Ωu Ω'.toBC ∧
      (LftCtx.substLifetimes σ.symm (Γ.revealSet S)).toBC.live =
        Γ.toBC.live ∪ S.image σ.symm ∧
      (LftCtx.substLifetimes σ.symm (Γ.revealSet S)).toBC.frozen = Γ.toBC.frozen ∧
      (LftCtx.substLifetimes σ.symm (Γ.revealSet S)).toBC.constraints = Γ.toBC.constraints := by
  have hctx₁ := hinv.hiddenCtxWf
  have hfixσ : ∀ z ∈ Γ.live, z ∉ Γ.hidden → σ z = z := fun z hzl hzh =>
    hsupp z (fun hzR => hfresh z hzR hzl) (fun hzS => hzh (hS hzS))
  have hfixs : ∀ z ∈ Γ.live, z ∉ Γ.hidden → σ.symm z = z := fun z hzl hzh =>
    (Equiv.symm_apply_eq σ).mpr (hfixσ z hzl hzh).symm
  have hfixF : ∀ z ∈ (Γ.revealSet S).frozen, σ.symm z = z := by
    intro z hz
    refine hfixs z (Γ.frozenLive hz) (fun hzh => ?_)
    have hm : z ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hzh, hz⟩
    rw [hctx.2.1] at hm
    exact Finset.notMem_empty z hm
  refine ⟨Ω.substLifetimes σ.symm, rfl,
    Reorg.single (DirectReorg.substLifetimes σ.symm.injective hfixF rfl rfl),
    hinv.substLifetimes σ.symm (LftSubstCompat.of_injective σ.symm.injective) hfixF
      (fun _ _ h _ => σ.symm.injective h), ?_, ?_, ?_, ?_⟩
  · rw [Env.toBC_substLifetimes]
    have h := Call.bcEnv_layout_substLifetimes_both hlay σ.symm
    have hc := Call.bcEnv_substLifetimes_perm_symm σ.symm Ωu
    rw [Equiv.symm_symm] at hc
    rwa [hc] at h
  · rw [hctx₁.toBC_substLifetimes σ.symm.injective]
    change (Γ.revealSet S).toBC.live.image σ.symm = _
    rw [hctx₁.toBC_live, hctx.toBC_live]
    ext y
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff, LftCtx.revealSet]
    constructor
    · rintro ⟨z, ⟨hzl, hzh⟩, rfl⟩
      by_cases hzS : z ∈ S
      · exact Or.inr ⟨z, hzS, rfl⟩
      · have hzH : z ∉ Γ.hidden := fun h => hzh ⟨h, hzS⟩
        rw [hfixs z hzl hzH]
        exact Or.inl ⟨hzl, hzH⟩
    · rintro (⟨hyl, hyh⟩ | ⟨z, hzS, rfl⟩)
      · exact ⟨y, ⟨hyl, fun h => hyh h.1⟩, hfixs y hyl hyh⟩
      · exact ⟨z, ⟨hctx.1 (hS hzS), fun h => h.2 hzS⟩, rfl⟩
  · rw [hctx₁.toBC_substLifetimes σ.symm.injective]
    change (Γ.revealSet S).toBC.frozen.image σ.symm = _
    rw [hctx₁.toBC_frozen, hctx.toBC_frozen]
    change Γ.frozen.image σ.symm = Γ.frozen
    conv_rhs => rw [← Finset.image_id (s := Γ.frozen)]
    exact Finset.image_congr (fun z hz => hfixF z hz)
  · rw [hctx₁.toBC_substLifetimes σ.symm.injective]
    change (Γ.revealSet S).toBC.constraints.image _ = _
    rw [hctx₁.toBC_constraints, hctx.toBC_constraints]
    change Γ.constraints.image (BC.LftConstraint.substLifetimes σ.symm) = Γ.constraints
    conv_rhs => rw [← Finset.image_id (s := Γ.constraints)]
    refine Finset.image_congr (fun c hc => ?_)
    have hv := Γ.liveValid c hc
    have hnh := hctx.2.2 c.shorter c.longer hc
    simp only [BC.LftConstraint.substLifetimes, hfixs c.shorter hv.1 hnh.1,
      hfixs c.longer hv.2 hnh.2, id_eq]

end UnfoldCases

end BorrowCheck.LLBCA

end
