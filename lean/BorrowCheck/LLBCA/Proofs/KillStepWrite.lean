module

public import BorrowCheck.LLBCA.Proofs.KillStepMove
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

/-!
# The kill-step along a write

A write `source[P := new]` of a value `new` in place of the value `old` read at `P` transports
the ingredients of the kill-step of Forgettable-MutableBorrow / -ReservedLoan (`KillStep`) from
`old ↦ new` to `source ↦ target`: the lifetimes, the ghost views, the visible lifetimes and the
reads of ADT values together with the erasure of their place (`local_vis`).
-/

namespace BorrowCheck.LLBCA

/-! ### Folds over lists of values -/

/-- A pointwise bound on the members of two lists of the same length bounds their unions. -/
theorem foldl_union_subset_of_getElem {f : Value → Finset Lifetime} {ws vs : List Value}
    {S : Finset Lifetime} (hlen : ws.length = vs.length)
    (h : ∀ k (hk : k < ws.length), f ws[k] ⊆ f (vs[k]'(hlen ▸ hk)) ∪ S) :
    ws.foldl (fun acc w => acc ∪ f w) ∅ ⊆ vs.foldl (fun acc v => acc ∪ f v) ∅ ∪ S := by
  intro x hx
  rw [mem_foldl_union] at hx
  rcases hx with hx | ⟨w, hw, hxw⟩
  · exact absurd hx (Finset.notMem_empty x)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rcases Finset.mem_union.mp (h k hk hxw) with hx' | hx'
    · exact Finset.mem_union_left _
        ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_, List.getElem_mem _, hx'⟩))
    · exact Finset.mem_union_right _ hx'

/-- Replacing one member of a list by a value bounded by it bounds the union. -/
theorem foldl_union_set_subset {f : Value → Finset Lifetime} {vs : List Value} {i : Nat}
    {old new : Value} {S : Finset Lifetime} (hget : vs[i]? = some old)
    (h : f new ⊆ f old ∪ S) :
    (vs.set i new).foldl (fun acc w => acc ∪ f w) ∅ ⊆
      vs.foldl (fun acc v => acc ∪ f v) ∅ ∪ S := by
  refine foldl_union_subset_of_getElem (by simp) fun k hk => ?_
  rw [List.getElem_set]
  split
  · rename_i hik
    subst hik
    rw [(List.getElem?_eq_some_iff.mp hget).2]
    exact h
  · exact Finset.subset_union_left

/-! ### Lifetimes -/

/-- A write adds to the lifetimes only those that the written value adds to the old one. -/
theorem Write.allLifetimes_subset {source target old new : Value} {P : PathElems}
    {S : Finset Lifetime} (hwrite : Write source P new target) (hread : Read source P old)
    (hnew : new.allLifetimes ⊆ old.allLifetimes ∪ S) :
    target.allLifetimes ⊆ source.allLifetimes ∪ S := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact hnew
  | var hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | resLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hnew
      intro x hx
      simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢
      grind
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      simp only [Value.allLifetimes]
      exact foldl_union_set_subset hget hb
  | fieldAdt hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      have hf := foldl_union_set_subset (f := Value.allLifetimes) hget hb
      intro x hx
      simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢
      grind

/-! ### Visible lifetimes -/

/-- A write of a value with fewer visible lifetimes than the old one does not add visible
    lifetimes. -/
theorem Write.visLifetimes_subset {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hnew : new.visLifetimes ⊆ old.visLifetimes) :
    target.visLifetimes ⊆ source.visLifetimes := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact hnew
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.visLifetimes, subset_refl]
  | derefBox hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih =>
      subst_vars
      simp only [Value.visLifetimes]
      exact ih (hread.after_child rfl) hnew
  | derefMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih =>
      subst_vars
      simp only [Value.visLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) (ih (hread.after_child rfl) hnew)
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hnew
      cases vis with
      | false =>
          simp only [Value.visLifetimes]
          exact hb
      | true =>
          simp only [Value.visLifetimes]
          exact Finset.union_subset_union (Finset.Subset.refl _) hb
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) hnew
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.visLifetimes, subset_refl]
          | true => simp only [Value.visLifetimes, subset_refl]
      | true =>
          simp only [Value.visLifetimes]
          gcongr
  | @cyclicResLoan source new target inner inner' vis ℓ Α_c β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.visLifetimes, subset_refl]
      | true => simp only [Value.visLifetimes, subset_refl]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      simp only [Value.visLifetimes]
      have hf := foldl_union_set_subset (f := Value.visLifetimes) (S := ∅) hget
        (hb.trans Finset.subset_union_left)
      rwa [Finset.union_empty] at hf
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs τ_h_0? i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.visLifetimes, subset_refl]
          | some αs => simp only [Value.visLifetimes, subset_refl]
      | true =>
          simp only [Value.visLifetimes]
          have hf := foldl_union_set_subset (f := Value.visLifetimes) (S := ∅) hget
            (hb.trans Finset.subset_union_left)
          rwa [Finset.union_empty] at hf

/-! ### Ghost views -/

/-- A write of a value with the same BC image as the old one, and with every ghost view of
    the old one, keeps every ghost view. -/
theorem Write.ghostView {D : BC.DeclCtx} {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (ht : new.toBC = old.toBC) (hg : ∀ κ, GhostView D old κ → GhostView D new κ) :
    ∀ κ, GhostView D source κ → GhostView D target κ := by
  have htarget := Write.toBC_congr hwrite hread ht
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact hg
  | var hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) ht hg
        (Write.toBC_congr hinner (hread.after_child rfl) ht)
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | box hs hκ hgv' =>
          cases hs
          exact .box rfl hκ (hih _ hgv')
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) ht hg
        (Write.toBC_congr hinner (hread.after_child rfl) ht)
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | mutBorrow hs hκ hgv' =>
          cases hs
          exact .mutBorrow rfl hκ (hih _ hgv')
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst_vars
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | cyclicMutBorrow hs hκ hc =>
          cases hs
          exact .cyclicMutBorrow rfl hκ hc
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) ht hg
        (Write.toBC_congr hinner (hread.after_child rfl) ht)
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | fakeMutLoan hs hκ hgv' =>
          cases hs
          exact .fakeMutLoan rfl hκ (hih _ hgv')
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) ht hg
        (Write.toBC_congr hinner (hread.after_child rfl) ht)
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | shrLoan hs hκ hgv' =>
          cases hs
          exact .shrLoan rfl hκ (hih _ hgv')
      | shrLoanHidden hs hκ hgv' =>
          cases hs
          exact .shrLoanHidden rfl hκ (hih _ hgv')
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) ht hg
        (Write.toBC_congr hinner (hread.after_child rfl) ht)
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | resLoan hs hκ hgv' =>
          cases hs
          exact .resLoan rfl hκ (hih _ hgv')
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout hinner ih =>
      subst_vars
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | activatedResLoan hs hκ hc =>
          cases hs
          exact .activatedResLoan rfl hκ hc
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) ht hg
        (Write.toBC_congr hinner (hread.after_child rfl) ht)
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | ifThenElseTrue hs hκ hgv' hc =>
          cases hs
          exact .ifThenElseTrue rfl hκ (hih _ hgv') hc
      | ifThenElseFalse hs hκ hgv' hc =>
          cases hs
          exact .ifThenElseFalse rfl hκ (hih _ hgv') hc
      | _ => simp only [reduceCtorEq] at *
  | @fieldTuple source new target inner inner' vs i P Q hv hget hP hout hinner ih =>
      subst_vars
      have hrc := hread.after_child (by simpa [Value.childAt] using hget)
      have hih := ih hrc ht hg (Write.toBC_congr hinner hrc ht)
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hc : vs[i] = inner := (List.getElem?_eq_some_iff.mp hget).2
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | tuple hs hκ hlen hall =>
          cases hs
          refine .tuple rfl hκ (by simpa using hlen) fun k hk => ?_
          have hk' : k < vs.length := by simpa using hk
          rw [List.getElem_set]
          split
          · rename_i hik
            subst hik
            refine hih _ ?_
            rw [← hc]
            exact hall i hk'
          · exact hall k hk'
      | _ => simp only [reduceCtorEq] at *
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs τ_h_0? i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hrc := hread.after_child (by simpa [Value.childAt] using hget)
      have hih := ih hrc ht hg (Write.toBC_congr hinner hrc ht)
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hc : vs[i] = inner := (List.getElem?_eq_some_iff.mp hget).2
      intro κ hgv
      cases hgv with
      | refl hκ => exact .refl (hκ.trans htarget.symm)
      | adt hs hκ hlen hall =>
          cases hs
          refine .adt rfl hκ (by simpa using hlen) fun k hk => ?_
          have hk' : k < vs.length := by simpa using hk
          rw [List.getElem_set]
          split
          · rename_i hik
            subst hik
            refine hih _ ?_
            rw [← hc]
            exact hall i hk'
          · exact hall k hk'
      | _ => simp only [reduceCtorEq] at *

/-! ### Reads of ADT values and the erasure of their place -/

/-- `v` has, at `Q`, an ADT value with the hidden list `ηs`. Proof-only. -/
def ListedAt (v : Value) (Q : PathElems) (ηs : List Lifetime) : Prop :=
  ∃ (T : String) (n : Nat) (cons : Bool) (αs? : Option (List (Option Lifetime)))
    (τs : List BC.Value) (υs : List Value) (τ_h_0? : Option BC.Value),
    Read v Q (.adt T n cons αs? τs υs ηs τ_h_0?)

/-- Every ADT value of `w`, with the erasure of its place, comes from an ADT value of `v` with
    the same hidden list, with the erasure of its place, the former erasure having fewer visible
    lifetimes. Proof-only. -/
def ListedWriteRefl (w v : Value) : Prop :=
  ∀ (Q : PathElems) (ηs : List Lifetime) (w' : Value),
    ListedAt w Q ηs → Write w Q (.tuple []) w' →
    ∃ (Q' : PathElems) (v' : Value),
      ListedAt v Q' ηs ∧ Write v Q' (.tuple []) v' ∧ w'.visLifetimes ⊆ v'.visLifetimes

/-- `local_vis` along a `ListedWriteRefl`. -/
theorem Value.LocalVis.of_listedWriteRefl {H : Finset Lifetime} {v w : Value}
    (hr : ListedWriteRefl w v) (h : Value.LocalVis H v) : Value.LocalVis H w := by
  intro η hη Pi w' T n cons αs? τs υs ηs τ_h_0? hrd hm hw
  obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw', hsub⟩ :=
    hr Pi ηs w' ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hrd⟩ hw
  exact fun hv => h η hη Q' v' T' n' cons' αs'? τs' υs' ηs τ'_h_0? hr' hm hw' (hsub hv)

/-- A write of a value related to the old one by `ListedWriteRefl`, with fewer visible
    lifetimes, relates the results by `ListedWriteRefl`. -/
theorem Write.listedWriteRefl {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hvis : new.visLifetimes ⊆ old.visLifetimes) (hl : ListedWriteRefl new old) :
    ListedWriteRefl target source := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact hl
  | var hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | var hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | var hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .var rfl rfl hr'⟩,
                .var rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.var rfl rfl rfl (.base rfl rfl)) (.var rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | derefBox hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | derefBox hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .derefBox rfl rfl hr'⟩,
                .derefBox rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.derefBox rfl rfl rfl (.base rfl rfl)) (.derefBox rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | derefMutBorrow hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | derefMutBorrow hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .derefMutBorrow rfl rfl hr'⟩,
                .derefMutBorrow rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.derefMutBorrow rfl rfl rfl (.base rfl rfl)) (.derefMutBorrow rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | cyclicMutBorrow hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | cyclicMutBorrow hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .cyclicMutBorrow rfl rfl hr'⟩,
                .cyclicMutBorrow rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.cyclicMutBorrow rfl rfl rfl (.base rfl rfl)) (.cyclicMutBorrow rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | virtualMutLoan hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | virtualMutLoan hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .virtualMutLoan rfl rfl hr'⟩,
                .virtualMutLoan rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.virtualMutLoan rfl rfl rfl (.base rfl rfl)) (.virtualMutLoan rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | fakeMutLoan hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | fakeMutLoan hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .fakeMutLoan rfl rfl hr'⟩,
                .fakeMutLoan rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.fakeMutLoan rfl rfl rfl (.base rfl rfl)) (.fakeMutLoan rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | bot hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | bot hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .bot rfl rfl hr'⟩,
                .bot rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.bot rfl rfl rfl (.base rfl rfl)) (.bot rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | shrLoan hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | shrLoan hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .shrLoan rfl rfl hr'⟩,
                .shrLoan rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.shrLoan rfl rfl rfl (.base rfl rfl)) (.shrLoan rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | activatedResBorrow hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | activatedResBorrow hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .activatedResBorrow rfl rfl hr'⟩,
                .activatedResBorrow rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.activatedResBorrow rfl rfl rfl (.base rfl rfl)) (.activatedResBorrow rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | resLoan hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | resLoan hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .resLoan rfl rfl hr'⟩,
                .resLoan rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.resLoan rfl rfl rfl (.base rfl rfl)) (.resLoan rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | activatedResLoan hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | activatedResLoan hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .activatedResLoan rfl rfl hr'⟩,
                .activatedResLoan rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.activatedResLoan rfl rfl rfl (.base rfl rfl)) (.activatedResLoan rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | cyclicResLoan hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | cyclicResLoan hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .cyclicResLoan rfl rfl hr'⟩,
                .cyclicResLoan rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.cyclicResLoan rfl rfl rfl (.base rfl rfl)) (.cyclicResLoan rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout hinner ih =>
      subst_vars
      have hih := ih (hread.after_child rfl) hvis hl
      intro Q₀ ηs w' hlt hw
      obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hlt
      cases hr with
      | base _ hu => cases hu
      | ifThenElse hv' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | ifThenElse hv'' hq' hout' hw' =>
              cases hv''
              cases hq'
              subst hout'
              obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
              exact ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .ifThenElse rfl rfl hr'⟩,
                .ifThenElse rfl rfl rfl hw'', Write.visLifetimes_subset
                  (.ifThenElse rfl rfl rfl (.base rfl rfl)) (.ifThenElse rfl rfl (.base rfl rfl)) hsub⟩
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | @fieldTuple source new target inner inner' vs i P Q hv hget hP hout hinner ih =>
      subst_vars
      have hrc := hread.after_child (by simpa [Value.childAt] using hget)
      have hih := ih hrc hvis hl
      have hvi := Write.visLifetimes_subset hinner hrc hvis
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
      intro Q₀ ηs w' hlt hw
      obtain ⟨T₁, n₁, cons₁, αs₁, τs₁, υs₁, τ₁, hr⟩ := hlt
      cases hr with
      | base hq hu => cases hu
      | @fieldTuple _ _ x vs₁ j _ R hv' hget' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | @fieldTuple _ _ _ x₂ y vs₂ j₂ _ R₂ hv'' hget'' hq' hout' hw' =>
              cases hv''
              cases hq'
              rw [hget'] at hget''
              cases hget''
              subst hout'
              by_cases hji : j = i
              · subst hji
                rw [List.getElem?_set_self hi] at hget'
                cases hget'
                obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                  hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
                refine ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .fieldTuple rfl hget rfl hr'⟩,
                  .fieldTuple rfl hget rfl rfl hw'', ?_⟩
                have hg2 : (vs.set j v')[j]? = some v' := List.getElem?_set_self hi
                have h := Write.visLifetimes_subset (source := .tuple (vs.set j v'))
                  (.fieldTuple rfl hg2 rfl rfl (.base rfl rfl)) (.fieldTuple rfl hg2 rfl (.base rfl rfl)) hsub
                rw [List.set_set] at h ⊢
                exact h
              · rw [List.getElem?_set_ne (Ne.symm hji)] at hget'
                refine ⟨_, _, ⟨_, _, _, _, _, _, _, .fieldTuple rfl hget' rfl hinner'⟩,
                  .fieldTuple rfl hget' rfl rfl hw', ?_⟩
                have hg3 : (vs.set j y)[i]? = some inner := by
                  rw [List.getElem?_set_ne hji]
                  exact hget
                have h := Write.visLifetimes_subset (source := .tuple (vs.set j y))
                  (.fieldTuple rfl hg3 rfl rfl (.base rfl rfl)) (.fieldTuple rfl hg3 rfl (.base rfl rfl)) hvi
                rw [List.set_comm _ _ (Ne.symm hji)]
                exact h
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs₀ τ_h_0? i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hrc := hread.after_child (by simpa [Value.childAt] using hget)
      have hih := ih hrc hvis hl
      have hvi := Write.visLifetimes_subset hinner hrc hvis
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
      intro Q₀ ηs w' hlt hw
      obtain ⟨T₁, n₁, cons₁, αs₁, τs₁, υs₁, τ₁, hr⟩ := hlt
      cases hr with
      | base hq hu =>
          subst hq
          cases hu
          cases hw with
          | base _ hout' =>
              subst hout'
              exact ⟨[], .tuple [], ⟨_, _, _, _, _, _, _, .base rfl rfl⟩, .base rfl rfl,
                Finset.Subset.refl _⟩
          | fieldAdt _ _ hq' => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | @fieldAdt _ _ x _ _ _ _ _ vs₁ _ _ j _ R hv' hget' hq hinner' =>
          cases hv'
          subst hq
          cases hw with
          | @fieldAdt _ _ _ x₂ y _ _ _ _ _ vs₂ _ _ j₂ _ R₂ hv'' hget'' hq' hout' hw' =>
              cases hv''
              cases hq'
              rw [hget'] at hget''
              cases hget''
              subst hout'
              by_cases hji : j = i
              · subst hji
                rw [List.getElem?_set_self hi] at hget'
                cases hget'
                obtain ⟨Q', v', ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, hr'⟩, hw'', hsub⟩ :=
                  hih _ _ _ ⟨_, _, _, _, _, _, _, hinner'⟩ hw'
                refine ⟨_, _, ⟨T', n', cons', αs'?, τs', υs', τ'_h_0?, .fieldAdt rfl hget rfl hr'⟩,
                  .fieldAdt rfl hget rfl rfl hw'', ?_⟩
                have hg2 : (vs.set j v')[j]? = some v' := List.getElem?_set_self hi
                have h := Write.visLifetimes_subset (source := .adt T n cons αs τs (vs.set j v') ηs₀ τ_h_0?)
                  (.fieldAdt rfl hg2 rfl rfl (.base rfl rfl)) (.fieldAdt rfl hg2 rfl (.base rfl rfl)) hsub
                rw [List.set_set] at h ⊢
                exact h
              · rw [List.getElem?_set_ne (Ne.symm hji)] at hget'
                refine ⟨_, _, ⟨_, _, _, _, _, _, _, .fieldAdt rfl hget' rfl hinner'⟩,
                  .fieldAdt rfl hget' rfl rfl hw', ?_⟩
                have hg3 : (vs.set j y)[i]? = some inner := by
                  rw [List.getElem?_set_ne hji]
                  exact hget
                have h := Write.visLifetimes_subset (source := .adt T n cons αs τs (vs.set j y) ηs₀ τ_h_0?)
                  (.fieldAdt rfl hg3 rfl rfl (.base rfl rfl)) (.fieldAdt rfl hg3 rfl (.base rfl rfl)) hvi
                rw [List.set_comm _ _ (Ne.symm hji)]
                exact h
          | base hq' _ => cases hq'
          | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *

/-- The content of a hidden shared loan and the loan relate by `ListedWriteRefl`. -/
theorem ListedWriteRefl.shrLoan_hidden {ℓ : LoanId} {γ : Option Lifetime} {u : Value} :
    ListedWriteRefl (.shrLoan false ℓ γ u) u := by
  intro Q ηs w' hl hw
  obtain ⟨T, n, cons, αs?, τs, υs, τ_h_0?, hr⟩ := hl
  cases hr with
  | base _ hu => cases hu
  | shrLoan hv hq hinner =>
      cases hv
      subst hq
      cases hw with
      | shrLoan hv' hq' hout hw' =>
          cases hv'
          cases hq'
          subst hout
          exact ⟨_, _, ⟨_, _, _, _, _, _, _, hinner⟩, hw', by
            simp only [Value.visLifetimes, subset_refl]⟩
      | base hq' _ => cases hq'
      | _ => simp only [reduceCtorEq] at *
  | _ => simp only [reduceCtorEq] at *

/-! ### The kill-step -/

/-- **The kill-step along a write**, with the same hide set and fresh set, when the written
    value adds no lifetime of the fresh set, has the BC image and the ghost views of the old
    value, no more visible lifetimes, and relates to it by `ListedWriteRefl`, and the write
    keeps the hidden lists. -/
theorem KillStep.of_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {β : Option Lifetime}
    {source target old new : Value} {P : PathElems} {τ_p : BC.Value} {H V S : Finset Lifetime}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hl : target.hiddenLists = source.hiddenLists)
    (ha : new.allLifetimes ⊆ old.allLifetimes ∪ S) (hS : ∀ x ∈ S, x ∉ V)
    (ht : new.toBC = old.toBC) (hg : ∀ κ, GhostView D old κ → GhostView D new κ)
    (hvis : new.visLifetimes ⊆ old.visLifetimes) (hlw : ListedWriteRefl new old)
    (hk : KillStep D Δ Γ β source τ_p H V) : KillStep D Δ Γ β target τ_p H V :=
  KillStep.of_sameLists hl (Write.allLifetimes_subset hwrite hread ha) hS
    (Write.ghostView hwrite hread ht hg)
    (Value.LocalVis.of_listedWriteRefl (Write.listedWriteRefl hwrite hread hvis hlw)) hk

end BorrowCheck.LLBCA

end
