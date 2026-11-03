/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.EntryFacts — the entry facts of the framing rule

  At a call entry the callee runs in `freeze(Γ)`, whose frozen lifetimes are the lifetimes
  visible in `Γ`. The framing rule (`Env.OuterFramesViewFrozen`) asks, for every named binding
  of the caller, `inits_frozen(freeze(Γ), X, v)`: the initial lifetime of every loan and
  borrow of `v` that BC sees is frozen, up to the borrows that BC sees as dead, whose initial
  lifetime may be in `X`. This file derives it from the local well-formedness and the validity
  of `v` when BC sees no hidden lifetime in `v` (the entry facts of
  `reports/selfref-frozen-avoidance.md`, §4.3): a hidden lifetime is unconstrained, so a
  local-WF order `α₀ ≤ α` (or `α ≤ α₀`) between an initial lifetime and a visible one forces
  the initial lifetime to be visible too.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FramingRule
public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCContext

@[expose] public section

namespace BorrowCheck.LLBCA

/-- An order `Γ ⊢ a ≤ some z` with `z` the longer end of no constraint is reflexive or starts
    at a dead lifetime. -/
theorem LftCtx.le_eq_or_dead_of_unconstrained {Γ : BC.LftCtx} {z : Lifetime}
    (hfree : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → β ≠ z)
    {a : Option Lifetime} (h : BC.LftLe Γ a (some z)) : a = some z ∨ BC.LftDead Γ a := by
  suffices key : ∀ a b, BC.LftLe Γ a b → b = some z → a = some z ∨ BC.LftDead Γ a from
    key _ _ h rfl
  intro a b hab
  induction hab with
  | refl he =>
      intro hb
      exact Or.inl (he.trans hb)
  | assum hc =>
      intro hb
      cases hb
      exact absurd rfl (hfree _ _ hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hmid | hdead
      · exact ih₁ hmid
      · exact Or.inr (hdead.leDead h₁)
  | deadLe hd =>
      intro _
      exact Or.inr hd

namespace EntryFacts

variable {Γ : LftCtx}

/-- A live lifetime below a lifetime which is not hidden, or dead, is not hidden. -/
theorem not_hidden_of_le (hw : Γ.HiddenCtxWf) {x y : Lifetime} (hx : x ∈ Γ.live)
    (hle : BC.LftLe Γ.toLftCtx (some x) (some y))
    (hy : y ∉ Γ.hidden ∨ BC.LftDead Γ.toLftCtx (some y)) : x ∉ Γ.hidden := by
  intro hxh
  rcases hy with hy | hy
  · have he := LftCtx.le_eq_of_unconstrained hx
      (fun α β hc he => (hw.2.2 α β hc).1 (he ▸ hxh)) hle
    cases he
    exact hy hxh
  · cases hy.leDead hle with
    | mem hn => exact hn hx

/-- A live lifetime above a live lifetime which is not hidden is not hidden. -/
theorem not_hidden_of_ge (hw : Γ.HiddenCtxWf) {x y : Lifetime} (hy : y ∈ Γ.live)
    (hyh : y ∉ Γ.hidden) (hle : BC.LftLe Γ.toLftCtx (some y) (some x)) : x ∉ Γ.hidden := by
  intro hxh
  rcases LftCtx.le_eq_or_dead_of_unconstrained
      (fun α β hc he => (hw.2.2 α β hc).2 (he ▸ hxh)) hle with he | hd
  · cases he
    exact hyh hxh
  · cases hd with
    | mem hn => exact hn hy

theorem mem_of_inter_empty {S H : Finset Lifetime} (h : S ∩ H = ∅) {x : Lifetime} (hx : x ∈ S) :
    x ∉ H := fun hxH => by
  have hm : x ∈ S ∩ H := Finset.mem_inter.mpr ⟨hx, hxH⟩
  rw [h] at hm
  exact Finset.notMem_empty x hm

theorem inter_empty_of_subset {S S' H : Finset Lifetime} (h : S ∩ H = ∅) (hs : S' ⊆ S) :
    S' ∩ H = ∅ :=
  Finset.subset_empty.mp (h ▸ Finset.inter_subset_inter hs (Finset.Subset.refl H))

theorem live_of_latestFuture {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.AllValidLifetimes Γ) (hs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) {z : Lifetime}
    (hz : z ∈ (latestFuture τ_f τs).lifetimes) : z ∈ Γ.live := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he] at hz
    exact BC.Value.AllValidLifetimes.live_of_mem _ hf hz
  · exact BC.Value.AllValidLifetimes.live_of_mem _ (hs _ hm) hz

theorem toFree_bind (α : Option Lifetime) :
    BC.LftVar.toFree? (do let a ← α; pure (BC.LftVar.free a)) = α := by
  cases α with
  | none => rfl
  | some a => rfl

theorem live_of_opt {Γ : BC.LftCtx} {α : Option Lifetime} (hα : BC.LftLiveOpt Γ α)
    {x : Option BC.LftVar} {z : Lifetime} (hz : z ∈ BC.LftVar.freeLifetimes x)
    (hx : BC.LftVar.toFree? x = α) : z ∈ Γ.live := by
  simp only [BC.LftVar.freeLifetimes, hx] at hz
  cases α with
  | none => simp at hz
  | some a =>
      simp only [Option.toList_some, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at hz
      subst hz
      exact hα

end EntryFacts

open EntryFacts in
/-- Every lifetime of the BC view of a locally well-formed value with valid lifetimes is
    live. -/
theorem Value.toBC_lifetimes_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (n : Nat) (v : Value) {Α : BC.LftSet} {allowDead : Bool}, sizeOf v < n →
      v.WellFormed D Δ Γ Α allowDead → v.AllValidLifetimes Γ.toLftCtx →
      ∀ z ∈ v.toBC.lifetimes, z ∈ Γ.live := by
  intro n
  induction n with
  | zero =>
      intro v Α allowDead hsize
      omega
  | succ n ih =>
      intro v Α allowDead hsize hwf hlive z hz
      cases v with
      | lit q lv =>
          rcases q with _ | ⟨s, b⟩
          · simp [Value.toBC, BC.Value.lifetimes] at hz
          · cases b with
            | false => simp [Value.toBC, BC.Value.lifetimes] at hz
            | true => simp [Value.toBC, BC.Value.lifetimes] at hz
      | var a v₀ => simp [Value.toBC, BC.Value.lifetimes] at hz
      | bot v? τ => simp [Value.toBC, BC.Value.lifetimes] at hz
      | fnPtr f τs τ_fn τ_fn_0 =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC] at hz
          exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.1 hz
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with (hz | hz) | hz
          · exact live_of_opt hlive.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.1 hz
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2 hz
      | deadShrBorrow α τ₀ τ =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with hz | hz
          · exact live_of_opt hlive.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2 hz
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          simp only [Value.AllValidLifetimes] at hlive
          cases vis with
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with hz | hz
              · exact live_of_opt hlive.1 hz (toFree_bind _)
              · exact live_of_latestFuture hlive.2.2.1 hlive.2.2.2 hz
          | false =>
              simp only [Value.toBC] at hz
              exact live_of_latestFuture hlive.2.2.1 hlive.2.2.2 hz
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with (hz | hz) | hz
          · exact live_of_opt hlive.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.1 hz
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2.2.1 hz
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with (hz | hz) | hz
          · exact live_of_opt hlive.2.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2.1 hz
          · exact live_of_latestFuture hlive.2.2.2.2.2.1 hlive.2.2.2.2.2.2 hz
      | activatedResBorrow α τ_p β τ_f v_b =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with ((hz | hz) | hz) | hz
          · exact live_of_opt hlive.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.1 hz
          · exact live_of_opt hlive.2.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2 hz
      | tuple vs =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes] at hz
          rcases (mem_foldl_union _ _ ∅ z).mp hz with hz | ⟨τ, hτ, hzτ⟩
          · exact absurd hz (Finset.notMem_empty z)
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Value.tuple.sizeOf_spec] at hsize
            exact ih vs[i] (by omega) (hwf.get i hi) (hlive.get i hi) z hzτ
      | adt T k cons αs? τs υs ηs τ_h_0? =>
          simp only [Value.WellFormed] at hwf
          obtain ⟨hwfs, -, T_d, -, hcons, -⟩ := hwf
          cases cons with
          | true =>
              have hlives : Values.AllValidLifetimes Γ.toLftCtx υs := by
                cases αs? with
                | none =>
                    simp only [Value.AllValidLifetimes] at hlive
                    exact hlive.1
                | some αs =>
                    simp only [Value.AllValidLifetimes] at hlive
                    exact hlive.2.2.1
              simp only [Value.toBC, BC.Value.lifetimes] at hz
              rcases (mem_foldl_union _ _ ∅ z).mp hz with hz | ⟨τ, hτ, hzτ⟩
              · exact absurd hz (Finset.notMem_empty z)
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
                simp only [Value.adt.sizeOf_spec] at hsize
                exact ih υs[i] (by omega) (hwfs.get i hi) (hlives.get i hi) z hzτ
          | false =>
              cases αs? with
              | none => exact absurd (hcons.mpr rfl) Bool.false_ne_true
              | some αs =>
                  simp only [Value.AllValidLifetimes] at hlive
                  simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
                  rcases hz with hz | hz
                  · simp only [List.mem_toFinset, List.mem_flatMap, Option.mem_toList] at hz
                    obtain ⟨α, hα, hz⟩ := hz
                    simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
                      List.mem_singleton] at hα
                    obtain ⟨a, ha, rfl⟩ := hα
                    have hal := hlive.1 a ha
                    have hx : BC.LftVar.toFree? (BC.LftVar.ofOpt a) = a := by
                      cases a with
                      | none => rfl
                      | some b => rfl
                    rw [hx] at hz
                    subst hz
                    exact hal
                  · rcases (mem_foldl_union _ _ ∅ z).mp hz with hz | ⟨τ, hτ, hzτ⟩
                    · exact absurd hz (Finset.notMem_empty z)
                    · exact BC.Value.AllValidLifetimes.live_of_mem _ (hlive.2.1 τ hτ) hzτ
      | box v₀ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes] at hz
          exact ih v₀ (by simp only [Value.box.sizeOf_spec] at hsize; omega) hwf hlive z hz
      | fakeMutLoan α v₀ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with hz | hz
          · exact live_of_opt hlive.1 hz (toFree_bind _)
          · exact ih v₀ (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega) hwf
              hlive.2 z hz
      | shrLoan vis ℓ α v₀ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          have hs : sizeOf v₀ < n := by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega
          cases vis with
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with hz | hz
              · exact live_of_opt hlive.1 hz (toFree_bind _)
              · exact ih v₀ hs hwf.2 hlive.2 z hz
          | false =>
              simp only [Value.toBC] at hz
              exact ih v₀ hs hwf.2 hlive.2 z hz
      | ifThenElse s b v₀ τ_i_0 τ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          have hs : sizeOf v₀ < n := by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega
          cases b with
          | true =>
              simp only [Value.toBC, if_true, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with hz | hz
              · exact ih v₀ hs hwf.1 hlive.1 z hz
              · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2 hz
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.lifetimes,
                Finset.mem_union] at hz
              rcases hz with hz | hz
              · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2 hz
              · exact ih v₀ hs hwf.1 hlive.1 z hz
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with (hz | hz) | hz
          · exact live_of_opt hlive.2.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.1 hz
          · exact ih v_c (by simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega) hwf.2.2.2.1
              hlive.2.2.2.2 z hz
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with hz | hz
          · exact live_of_opt hlive.2.2.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2 hz
      | mutLoan vis ℓ α₀ α τ_f τs =>
          simp only [Value.AllValidLifetimes] at hlive
          cases vis with
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with hz | hz
              · exact live_of_opt (α := some α) hlive.2.1 hz rfl
              · exact live_of_latestFuture hlive.2.2.1 hlive.2.2.2 hz
          | false =>
              simp only [Value.toBC] at hz
              exact live_of_latestFuture hlive.2.2.1 hlive.2.2.2 hz
      | virtualMutLoan α₀ α v₀ τ_f τs =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with hz | hz
          · exact live_of_opt (α := some α) hlive.2.1 hz rfl
          · exact live_of_latestFuture hlive.2.2.2.1 hlive.2.2.2.2 hz
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          simp only [Value.AllValidLifetimes] at hlive
          cases res with
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with ((hz | hz) | hz) | hz
              · exact live_of_opt (α := some α) hlive.2.1 hz rfl
              · exact live_of_latestFuture hlive.2.2.2.2.1 hlive.2.2.2.2.2.2.2 hz
              · exact live_of_opt hlive.2.2.2.1 hz (toFree_bind _)
              · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2.2.2.1 hz
          | false =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with (hz | hz) | hz
              · exact live_of_opt hlive.2.2.2.1 hz (toFree_bind _)
              · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2.2.2.1 hz
              · exact live_of_latestFuture hlive.2.2.2.2.1 hlive.2.2.2.2.2.2.2 hz
      | activatedResLoan α τ_p τ_c β τ_f v_l =>
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
          rcases hz with (((hz | hz) | hz) | hz) | hz
          · exact live_of_opt hlive.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.1 hz
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2.1 hz
          · exact live_of_opt hlive.2.1 hz (toFree_bind _)
          · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2.2 hz
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          cases res with
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with (((hz | hz) | hz) | hz) | hz
              · exact live_of_opt hlive.2.1 hz (toFree_bind _)
              · exact BC.Value.AllValidLifetimes.live_of_mem _ hlive.2.2.2.2.2.1 hz
              · exact ih v_c (by simp only [Value.resLoan.sizeOf_spec] at hsize; omega)
                  hwf.2.2.2.1 hlive.2.2.2.2.1 z hz
              · exact live_of_opt hlive.2.2.2.1 hz (toFree_bind _)
              · exact live_of_latestFuture hlive.2.2.2.2.2.2.1 hlive.2.2.2.2.2.2.2 hz
          | false =>
              cases vis with
              | true =>
                  simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
                  rcases hz with hz | hz
                  · exact live_of_opt hlive.2.2.2.1 hz (toFree_bind _)
                  · exact live_of_latestFuture hlive.2.2.2.2.2.2.1 hlive.2.2.2.2.2.2.2 hz
              | false =>
                  simp only [Value.toBC] at hz
                  exact live_of_latestFuture hlive.2.2.2.2.2.2.1 hlive.2.2.2.2.2.2.2 hz
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          simp only [Value.AllValidLifetimes] at hlive
          cases vis with
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union] at hz
              rcases hz with hz | hz
              · exact live_of_opt (α := some β) hlive.2.1 hz rfl
              · exact live_of_latestFuture hlive.2.2.2.2.1 hlive.2.2.2.2.2 hz
          | false =>
              simp only [Value.toBC] at hz
              exact live_of_latestFuture hlive.2.2.2.2.1 hlive.2.2.2.2.2 hz

open EntryFacts in
/-- **Entry facts** (`reports/selfref-frozen-avoidance.md`, §4.3). A value which is locally
    well formed and valid in `Γ`, whose BC view mentions no hidden lifetime, has
    `inits_frozen(F, X, v)` as soon as `F` freezes every live lifetime which is not hidden
    (e.g. `F = freeze(Γ)`), and every borrow of its `inits_frozen` spine which BC sees as dead
    (current lifetime `∅`) and has a hidden initial lifetime has it in `X` (`hdet`: the
    borrows detached by Reorg-DetachDeadBorrow, whose initial lifetime is an orphan). -/
theorem Value.initsFrozen_of_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {F : BC.LftCtx}
    {X : Finset Lifetime} (hw : Γ.HiddenCtxWf)
    (hF : ∀ x ∈ Γ.live, x ∉ Γ.hidden → x ∈ F.frozen) :
    ∀ (n : Nat) (v : Value) {Α : BC.LftSet} {allowDead : Bool}, sizeOf v < n →
      v.WellFormed D Δ Γ Α allowDead → v.AllValidLifetimes Γ.toLftCtx →
      v.toBC.lifetimes ∩ Γ.hidden = ∅ →
      (∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (v_c : Value),
        Value.InitsPath v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → α₀ ∈ Γ.hidden → α₀ ∈ X) →
      v.InitsFrozen F X := by
  intro n
  induction n with
  | zero =>
      intro v Α allowDead hsize
      omega
  | succ n ih =>
      intro v Α allowDead hsize hwf hlive hvis hdet
      cases v with
      | lit q lv => exact .lit rfl
      | var a v₀ => exact .var rfl
      | bot v? τ => exact .bot rfl
      | fnPtr f τs τ_fn τ_fn_0 => exact .fnPtr rfl
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => exact .deadMutBorrow rfl
      | deadShrBorrow α τ₀ τ => exact .deadShrBorrow rfl
      | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact .cyclicMutLoan rfl
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c => exact .cyclicMutBorrow rfl
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => exact .cyclicResBorrow rfl
      | activatedResBorrow α τ_p β τ_f v_b => exact .activatedResBorrow rfl
      | tuple vs =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          refine .tuple rfl fun i hi => ih vs[i] ?_ (hwf.get i hi) (hlive.get i hi) ?_ ?_
          · have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Value.tuple.sizeOf_spec] at hsize
            omega
          · refine inter_empty_of_subset hvis fun x hx => ?_
            simp only [Value.toBC, BC.Value.lifetimes]
            rw [mem_foldl_union]
            exact Or.inr ⟨_, List.mem_map.mpr ⟨vs[i], List.getElem_mem hi, rfl⟩, hx⟩
          · intro P ℓ α₀ τ_p_0 τ_p v_c hp hα
            exact hdet (.field i :: P) ℓ α₀ τ_p_0 τ_p v_c
              (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hp) hα
      | adt T k cons αs? τs υs ηs τ_h_0? =>
          cases cons with
          | false => exact .adtFolded rfl
          | true =>
              simp only [Value.WellFormed] at hwf
              have hlives : Values.AllValidLifetimes Γ.toLftCtx υs := by
                cases αs? with
                | none =>
                    simp only [Value.AllValidLifetimes] at hlive
                    exact hlive.1
                | some αs =>
                    simp only [Value.AllValidLifetimes] at hlive
                    exact hlive.2.2.1
              refine .adt rfl fun i hi => ih υs[i] ?_ (hwf.1.get i hi) (hlives.get i hi) ?_ ?_
              · have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              · refine inter_empty_of_subset hvis fun x hx => ?_
                simp only [Value.toBC, BC.Value.lifetimes]
                rw [mem_foldl_union]
                exact Or.inr ⟨_, List.mem_map.mpr ⟨υs[i], List.getElem_mem hi, rfl⟩, hx⟩
              · intro P ℓ α₀ τ_p_0 τ_p v_c hp hα
                exact hdet (.field i :: P) ℓ α₀ τ_p_0 τ_p v_c
                  (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hp) hα
      | box v₀ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes] at hvis
          refine .box rfl (ih v₀ (by simp only [Value.box.sizeOf_spec] at hsize; omega) hwf hlive
            hvis ?_)
          intro P ℓ α₀ τ_p_0 τ_p v_c hp hα
          exact hdet (.deref :: P) ℓ α₀ τ_p_0 τ_p v_c (.derefBox rfl rfl hp) hα
      | fakeMutLoan α v₀ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          simp only [Value.toBC, BC.Value.lifetimes] at hvis
          refine .fakeMutLoan rfl (ih v₀
            (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega) hwf hlive.2
            (inter_empty_of_subset hvis Finset.subset_union_right) ?_)
          intro P ℓ α₀ τ_p_0 τ_p v_c hp hα
          exact hdet (.loan :: P) ℓ α₀ τ_p_0 τ_p v_c (.fakeMutLoan rfl rfl hp) hα
      | shrLoan vis ℓ α v₀ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          have hvis₀ : v₀.toBC.lifetimes ∩ Γ.hidden = ∅ := by
            cases vis with
            | true =>
                simp only [Value.toBC, BC.Value.lifetimes] at hvis
                exact inter_empty_of_subset hvis Finset.subset_union_right
            | false =>
                simp only [Value.toBC] at hvis
                exact hvis
          refine .shrLoan rfl (ih v₀ (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
            hwf.2 hlive.2 hvis₀ ?_)
          intro P ℓ' α₀ τ_p_0 τ_p v_c hp hα
          exact hdet (.loan :: P) ℓ' α₀ τ_p_0 τ_p v_c (.shrLoan rfl rfl hp) hα
      | ifThenElse s b v₀ τ_i_0 τ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          have hvis₀ : v₀.toBC.lifetimes ∩ Γ.hidden = ∅ := by
            cases b with
            | true =>
                simp only [Value.toBC, if_true, BC.Value.lifetimes] at hvis
                exact inter_empty_of_subset hvis Finset.subset_union_left
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.lifetimes] at hvis
                exact inter_empty_of_subset hvis Finset.subset_union_right
          refine .ifThenElse rfl (ih v₀
            (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega) hwf.1 hlive.1 hvis₀ ?_)
          intro P ℓ α₀ τ_p_0 τ_p v_c hp hα
          exact hdet (.ifThenElse :: P) ℓ α₀ τ_p_0 τ_p v_c (.ifThenElse rfl rfl hp) hα
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          obtain ⟨hle, -, -, hwfc, -⟩ := hwf
          obtain ⟨hα₀, hα, -, -, hlivec⟩ := hlive
          have hvisc : v_c.toBC.lifetimes ∩ Γ.hidden = ∅ := by
            simp only [Value.toBC, BC.Value.lifetimes] at hvis
            exact inter_empty_of_subset hvis Finset.subset_union_right
          refine .mutBorrow rfl ?_ (ih v_c
            (by simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega) hwfc hlivec hvisc ?_)
          · cases α with
            | none =>
                by_cases hh : α₀ ∈ Γ.hidden
                · exact Or.inr ⟨rfl, hdet [] ℓ α₀ τ_p_0 τ_p v_c (.base rfl rfl) hh⟩
                · exact Or.inl (hF α₀ hα₀ hh)
            | some a =>
                have ha : a ∉ Γ.hidden := mem_of_inter_empty hvis (by
                  simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
                exact Or.inl (hF α₀ hα₀ (not_hidden_of_ge hw hα ha hle))
          · intro P ℓ' α₀' τ_p_0' τ_p' v_c' hp hα'
            exact hdet (.deref :: P) ℓ' α₀' τ_p_0' τ_p' v_c' (.derefMutBorrow rfl rfl hp) hα'
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          cases α with
          | none => exact .shrBorrow rfl (Or.inl rfl)
          | some a =>
              have ha : a ∉ Γ.hidden := mem_of_inter_empty hvis (by
                simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
              exact .shrBorrow rfl
                (Or.inr (hF α₀ hlive.1 (not_hidden_of_ge hw hlive.2.2.1 ha hwf.1)))
      | mutLoan vis ℓ α₀ α τ_f τs =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          have hy : α ∉ Γ.hidden ∨ BC.LftDead Γ.toLftCtx (some α) := by
            cases vis with
            | true =>
                exact Or.inl (mem_of_inter_empty hvis (by
                  simp [Value.toBC, BC.Value.lifetimes,
                    BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]))
            | false => exact Or.inr (hwf.2.1 rfl)
          exact .mutLoan rfl (hF α₀ hlive.1 (not_hidden_of_le hw hlive.1 hwf.1 hy))
      | virtualMutLoan α₀ α v₀ τ_f τs =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          have hy : α ∉ Γ.hidden := mem_of_inter_empty hvis (by
            simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
          exact .virtualMutLoan rfl
            (hF α₀ hlive.1 (not_hidden_of_le hw hlive.1 hwf.2.1 (Or.inl hy)))
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          obtain ⟨hle, -, hleβ, hres, -⟩ := hwf
          obtain ⟨hα₀, -, hβ₀, -⟩ := hlive
          have hy : α ∉ Γ.hidden ∨ BC.LftDead Γ.toLftCtx (some α) := by
            cases res with
            | true =>
                exact Or.inl (mem_of_inter_empty hvis (by
                  simp [Value.toBC, BC.Value.lifetimes,
                    BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]))
            | false => exact Or.inr (hres rfl)
          have hα₀h := not_hidden_of_le hw hα₀ hle hy
          exact .resBorrow rfl (hF α₀ hα₀ hα₀h) (hF β₀ hβ₀ (not_hidden_of_ge hw hα₀ hα₀h hleβ))
      | activatedResLoan α τ_p τ_c β τ_f v_l => exact .activatedResLoan rfl
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          obtain ⟨-, hβ₀β, hα₀β₀, hwfc, -, -, -, -, hvisd, -⟩ := hwf
          obtain ⟨hα₀, -, hβ₀, -, hlivec, -⟩ := hlive
          have hβ₀h : β₀ ∉ Γ.hidden := by
            cases β with
            | none =>
                cases (BC.LftDead.empty).leDead hβ₀β with
                | mem hn => exact absurd hβ₀ hn
            | some b =>
                have hy : b ∉ Γ.hidden ∨ BC.LftDead Γ.toLftCtx (some b) := by
                  cases res with
                  | true =>
                      exact Or.inl (mem_of_inter_empty hvis (by
                        simp [Value.toBC, BC.Value.lifetimes,
                          BC.LftVar.freeLifetimes, BC.LftVar.toFree?,
                          BC.LftVar.ofOpt]))
                  | false =>
                      cases vis with
                      | true =>
                          exact Or.inl (mem_of_inter_empty hvis (by
                            simp [Value.toBC, BC.Value.lifetimes,
                              BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
                      | false => exact Or.inr (hvisd rfl)
                exact not_hidden_of_le hw hβ₀ hβ₀β hy
          have hα₀h := not_hidden_of_le hw hα₀ hα₀β₀ (Or.inl hβ₀h)
          refine .resLoan rfl (hF α₀ hα₀ hα₀h) (hF β₀ hβ₀ hβ₀h) fun hr => ?_
          subst hr
          have hvisc : v_c.toBC.lifetimes ∩ Γ.hidden = ∅ := by
            simp only [Value.toBC, BC.Value.lifetimes] at hvis
            exact inter_empty_of_subset hvis
              (Finset.subset_union_right.trans (Finset.subset_union_left.trans
                Finset.subset_union_left))
          refine ih v_c (by simp only [Value.resLoan.sizeOf_spec] at hsize; omega) hwfc hlivec
            hvisc ?_
          intro P ℓ' α₀' τ_p_0' τ_p' v_c' hp hα'
          exact hdet (.loan :: P) ℓ' α₀' τ_p_0' τ_p' v_c' (.resLoan rfl rfl hp) hα'
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          simp only [Value.WellFormed] at hwf
          simp only [Value.AllValidLifetimes] at hlive
          have hy : β ∉ Γ.hidden ∨ BC.LftDead Γ.toLftCtx (some β) := by
            cases vis with
            | true =>
                exact Or.inl (mem_of_inter_empty hvis (by
                  simp [Value.toBC, BC.Value.lifetimes,
                    BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))
            | false => exact Or.inr (hwf.2.1 rfl)
          exact .cyclicResLoan rfl (hF β₀ hlive.1 (not_hidden_of_le hw hlive.1 hwf.1 hy))

/-- **The framing rule at a call entry.** In a context `Ξ` (e.g. `freeze(Γ)`) which freezes
    every live lifetime that is not hidden, the framing rule holds for an environment whose
    outer named bindings are locally well formed and valid, whose BC views mention no hidden
    lifetime (point 3 of `hidden_wf`), and whose borrows seen as dead by BC on an
    `inits_frozen` spine have, if hidden, an initial lifetime listed by no value of `Ω`
    (`hdet`, established by Reorg-DetachDeadBorrow before the call). Replaces the outer-frame
    steps of `callee_entry` and `Env.SimInvariant.of_metadataEnding`. -/
theorem Env.OuterFramesViewFrozen.of_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : LftCtx}
    {Ω : Env} {Α : BC.LftSet} (hw : Ξ.HiddenCtxWf)
    (hF : ∀ x ∈ Ξ.live, x ∉ Ξ.hidden → x ∈ Ξ.frozen)
    (hwf : ∀ p ∈ Ω.outFrames.bindings, p.2.WellFormed D Δ Ξ Α)
    (hlive : ∀ p ∈ Ω.outFrames.bindings, p.2.AllValidLifetimes Ξ.toLftCtx)
    (hvis : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
      v.toBC.lifetimes ∩ Ξ.hidden = ∅)
    (hdet : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (v_c : Value),
        Value.InitsPath v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → α₀ ∈ Ξ.hidden →
          α₀ ∉ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Ξ Ω := by
  intro x v hm
  have hwfv := hwf _ hm
  have hlivev := hlive _ hm
  refine ⟨fun z hz => ?_, ?_⟩
  · have hzl := Value.toBC_lifetimes_live (sizeOf v + 1) v (Nat.lt_succ_self _) hwfv hlivev z hz
    exact hF z hzl (EntryFacts.mem_of_inter_empty (hvis x v hm) hz)
  · refine Value.initsFrozen_of_entry hw hF (sizeOf v + 1) v (Nat.lt_succ_self _) hwfv hlivev
      (hvis x v hm) ?_
    intro P ℓ α₀ τ_p_0 τ_p v_c hp hα
    exact Finset.mem_sdiff.mpr ⟨hα, hdet x v hm P ℓ α₀ τ_p_0 τ_p v_c hp hα⟩

end BorrowCheck.LLBCA

end
