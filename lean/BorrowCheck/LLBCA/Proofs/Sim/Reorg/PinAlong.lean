module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceConditionalConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

/-!
# Paths at which a dead mutable borrow can be pinned in place

Reorg-PinDeadMutableBorrow reads its borrow at any path. The pin keeps the children of the
node, its BC view and its shared core, so it keeps `sim_inv` whenever every ancestor of the
pinned node only looks at its child through its BC view, its well-formedness, or its shared
view. `Value.PinAlong` is the class of such paths: the visible paths (tuples, ADT fields,
boxes, mutable borrows, fake mutable loans, shared loans, reserved loans of reserved borrows,
conditionals) extended with the fields of folded ADT values and of sets of variants.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The children a pinned node may be reached through. -/
def Value.pinChildAt : Value → PathElem → Option Value
  | .tuple vs, .field i => vs[i]?
  | .mutBorrow _ _ _ _ _ v, .deref => some v
  | .fakeMutLoan _ v, .loan => some v
  | .shrLoan _ _ _ v, .loan => some v
  | .resLoan true _ _ _ _ v _ _ _ _ _, .loan => some v
  | .box v, .deref => some v
  | .adt _ _ _ _ _ vs _ _ _, .field i => vs[i]?
  | .variants _ _ _ vs _, .field i => vs[i]?
  | .ifThenElse _ _ v _ _, .ifThenElse => some v
  | .activatedResBorrow _ _ _ _ v, .loan => some v
  | .activatedResLoan _ _ _ _ _ v, .loan => some v
  | _, _ => none

/-- `P` goes from `v` through `pinChildAt` children only. -/
def Value.PinAlong : Value → PathElems → Prop
  | _, [] => True
  | v, e :: P => ∃ c, v.pinChildAt e = some c ∧ c.PinAlong P

/-- The heads of the nodes `pinChildAt` goes through. -/
def Value.pinSpineHead : Value → Bool
  | .tuple .. | .mutBorrow .. | .fakeMutLoan .. | .shrLoan .. | .box .. | .adt .. | .variants ..
  | .ifThenElse .. | .activatedResBorrow .. | .activatedResLoan .. => true
  | .resLoan res .. => res
  | _ => false

theorem Value.pinChildAt_childAt {v c : Value} {e : PathElem} (h : v.pinChildAt e = some c) :
    v.childAt e = some c := by
  unfold Value.pinChildAt at h
  split at h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => exact h
  next => cases h

theorem Value.pinSpineHead_of_pinChildAt {v c : Value} {e : PathElem}
    (h : v.pinChildAt e = some c) : v.pinSpineHead = true := by
  unfold Value.pinChildAt at h
  split at h
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => rfl
  next => cases h

theorem Value.pinAlong_cons {v : Value} {e : PathElem} {P : PathElems} :
    v.PinAlong (e :: P) ↔ ∃ c, v.pinChildAt e = some c ∧ c.PinAlong P := by
  simp only [Value.PinAlong]

/-- One step of a read along a pin path. -/
theorem Value.PinAlong.step {v c old : Value} {e : PathElem} {P : PathElems}
    (hpa : v.PinAlong (e :: P)) (hr : Read v (e :: P) old) (hc : v.childAt e = some c) :
    c.PinAlong P ∧ Read c P old := by
  obtain ⟨c₁, hc₁, hp⟩ := Value.pinAlong_cons.mp hpa
  obtain ⟨c₂, hc₂, hr'⟩ := Read.cons_iff.mp hr
  have h₁ := Value.pinChildAt_childAt hc₁
  rw [hc] at h₁ hc₂
  cases h₁
  cases hc₂
  exact ⟨hp, hr'⟩

theorem Value.PinAlong.not_none {v : Value} {e : PathElem} {P : PathElems}
    (hpa : v.PinAlong (e :: P)) (h : v.pinChildAt e = none) : False := by
  obtain ⟨c, hc, -⟩ := Value.pinAlong_cons.mp hpa
  rw [h] at hc
  cases hc

theorem Value.PinAlong.append_left {v : Value} {Q S : PathElems} {w : Value}
    (hpa : v.PinAlong (Q ++ S)) (hr : Read v Q w) : w.PinAlong S := by
  induction Q generalizing v with
  | nil =>
      have h := hr.det (.base rfl rfl)
      subst h
      exact hpa
  | cons q Q ih =>
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hc] at hc'
      cases hc'
      exact ih hp hr'

/-- Every strict ancestor on a pin path is a node `pinChildAt` goes through. -/
theorem Value.PinAlong.head_of_read {root w : Value} {Q S : PathElems} {e : PathElem}
    (hpa : root.PinAlong (Q ++ e :: S)) (hr : Read root Q w) : w.pinSpineHead = true := by
  obtain ⟨c, hc, -⟩ := Value.pinAlong_cons.mp (hpa.append_left hr)
  exact Value.pinSpineHead_of_pinChildAt hc

theorem Value.PinAlong.bot_not_mem {v : Value} {P : PathElems} (hpa : v.PinAlong P) :
    PathElem.bot ∉ P := by
  induction P generalizing v with
  | nil => simp
  | cons e P ih =>
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp hpa
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, ih hp⟩
      subst he
      cases v with
      | _ => simp [Value.pinChildAt] at hc

theorem Value.PinAlong.var_not_mem {v : Value} {P : PathElems} (hpa : v.PinAlong P) :
    PathElem.var ∉ P := by
  induction P generalizing v with
  | nil => simp
  | cons e P ih =>
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp hpa
      simp only [List.mem_cons, not_or]
      refine ⟨fun he => ?_, ih hp⟩
      subst he
      cases v with
      | _ => simp [Value.pinChildAt] at hc

theorem Value.PinAlong.cycleFreePath {v : Value} {P : PathElems} (hpa : v.PinAlong P) :
    v.CycleFreePath P := by
  induction P generalizing v with
  | nil => trivial
  | cons e P ih =>
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp hpa
      refine ⟨?_, fun c' hc' => ?_⟩
      · unfold Value.pinChildAt at hc
        split at hc
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => trivial
        next => cases hc
      · rw [Value.pinChildAt_childAt hc] at hc'
        cases hc'
        exact ih hp

theorem Value.visibleChildAt_pinChildAt {v c : Value} {e : PathElem}
    (hc : v.visibleChildAt e = some c) : v.pinChildAt e = some c := by
  unfold Value.visibleChildAt at hc
  split at hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next => exact hc
  next =>
      split at hc
      next => exact hc
      next => cases hc
  next => exact hc
  next => cases hc

theorem Value.visibleChildAt_childAt {v c : Value} {e : PathElem}
    (hc : v.visibleChildAt e = some c) : v.childAt e = some c :=
  Value.pinChildAt_childAt (Value.visibleChildAt_pinChildAt hc)

theorem Value.PinAlong.of_visibleAlong {v : Value} {P : PathElems} (h : v.VisibleAlong P) :
    v.PinAlong P := by
  induction P generalizing v with
  | nil => trivial
  | cons e P ih =>
      obtain ⟨c, hc, hp⟩ := Value.visibleAlong_cons.mp h
      exact Value.pinAlong_cons.mpr ⟨c, Value.visibleChildAt_pinChildAt hc, ih hp⟩

/-- **A pinnable path is a pin path** (`reports/bc3-hcs-design-v17.md` §3.1, R3.6), outside
    variable payloads: every node a pinnable path goes through is not a pinning blocker, and the
    non-blockers with children are exactly the nodes `pinChildAt` goes through. -/
theorem Value.PinnableAlong.pinAlong {H : Lifetime → Prop} :
    ∀ {P : PathElems} {v r : Value}, Read v P r → v.PinnableAlong H P → PathElem.var ∉ P →
      v.PinAlong P := by
  intro P
  induction P with
  | nil => intro _ _ _ _ _; trivial
  | cons e P ih =>
      intro v r hr hpa hvar
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      have hnb : ¬ v.PinBlocks H := hpa [] e P v (by simp) (.base rfl rfl)
      have hpa' : c.PinnableAlong H P := fun P₁ e₁ P₂ u hP hu =>
        hpa (e :: P₁) e₁ P₂ u (by simp [hP]) (Read.cons_iff.mpr ⟨c, hc, hu⟩)
      have hvar' : PathElem.var ∉ P := fun h => hvar (List.mem_cons_of_mem _ h)
      refine Value.pinAlong_cons.mpr ⟨c, ?_, ih hcr hpa' hvar'⟩
      have hev : e ≠ .var := fun h => hvar (h ▸ List.mem_cons_self ..)
      cases v with
      | bot | deadMutBorrow | deadShrBorrow | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan
      | virtualMutLoan =>
          exact (hnb (by simp [Value.PinBlocks])).elim
      | resLoan res =>
          cases res with
          | false => exact (hnb (by simp [Value.PinBlocks])).elim
          | true =>
              cases e with
              | deref | loan | bot | var | cycle | field | ifThenElse =>
                simp_all [Value.childAt, Value.pinChildAt]
      | var =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.childAt]
      | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | fakeMutLoan
        | shrLoan | shrBorrow | resBorrow | activatedResBorrow
        | cyclicResBorrow | activatedResLoan | box | adt | fnPtr | ifThenElse | variants =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.childAt, Value.pinChildAt]

theorem Write.pinSpineHead_eq {v w new : Value} {P : PathElems}
    (h : Write v P new w) (hne : P ≠ []) :
    v.pinSpineHead = w.pinSpineHead := by
  cases h with
  | base hp hw => exact (hne hp).elim
  | var hv hp hw hi | derefBox hv hp hw hi | derefMutBorrow hv hp hw hi
  | pinnedMutBorrow hv hp hw hi
  | cyclicMutBorrow hv hp hw hi | virtualMutLoan hv hp hw hi
  | fakeMutLoan hv hp hw hi | shrLoan hv hp hw hi | bot hv hp hw hi
  | deadMutBorrow hv hp hw hi | deadShrBorrow hv hp hw hi
  | resLoan hv hp hw hi | cyclicResLoan hv hp hw hi
  | activatedResLoan hv hp hw hi | activatedResBorrow hv hp hw hi =>
      subst hv; subst hw
      rfl
  | fieldTuple hv hg hp hw hi | fieldAdt hv hg hp hw hi | fieldVariants hv hg hp hw hi =>
      subst hv; subst hw
      rfl
  | ifThenElse hv hp hw hi =>
      subst hv; subst hw
      rfl

/-- A write through a shared loan keeps the loan. -/
theorem Write.shrLoan_target_inv {nv out : Value} {e : PathElem} {S : PathElems}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (h : Write (.shrLoan vis ℓ α w) (e :: S) nv out) :
    ∃ w', out = .shrLoan vis ℓ α w' := by
  cases h with
  | shrLoan hv hP hout hinner =>
      injection hv with h1 h2 h3 h4
      subst h1 h2 h3 h4
      exact ⟨_, hout⟩
  | _ => simp_all

/-- A write producing a shared loan writes through a shared loan. -/
theorem Write.shrLoan_source_inv {old nv : Value} {e : PathElem} {S : PathElems}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {w' : Value}
    (h : Write old (e :: S) nv (.shrLoan vis ℓ α w')) :
    ∃ w, old = .shrLoan vis ℓ α w := by
  cases h with
  | shrLoan hv hP hout hinner =>
      subst hv
      injection hout with h1 h2 h3 h4
      subst h1 h2 h3
      exact ⟨_, rfl⟩
  | _ => simp_all

/-- A write through a conditional keeps its guard and selected branch. -/
theorem Write.ifThenElse_target_inv {nv out : Value} {e : PathElem} {S : PathElems}
    {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty} {w : Value}
    (h : Write (.ifThenElse s b w τ_i_0 τ) (e :: S) nv out) :
    ∃ w', out = .ifThenElse s b w' τ_i_0 τ := by
  cases h with
  | ifThenElse hv hP hout hinner =>
      injection hv with h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      exact ⟨_, hout⟩
  | _ => simp_all

/-- A write producing a conditional writes through a conditional with the same guard. -/
theorem Write.ifThenElse_source_inv {old nv : Value} {e : PathElem} {S : PathElems}
    {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty} {w' : Value}
    (h : Write old (e :: S) nv (.ifThenElse s b w' τ_i_0 τ)) :
    ∃ w, old = .ifThenElse s b w τ_i_0 τ := by
  cases h with
  | ifThenElse hv hP hout hinner =>
      subst hv
      injection hout with h1 h2 h3 h4 h5
      subst h1 h2 h4 h5
      exact ⟨_, rfl⟩
  | _ => simp_all

/-! ### Shared views survive the pin -/

section SharedSubtype

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
  {v_c : Value}

/-- The shared views of a dead mutable borrow are shared views of its pin. -/
private theorem SharedSubtypeVT.pin_root_aux {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    v = .mutBorrow ℓ α₀ none τ_p_0 τ_p v_c →
      SharedSubtypeVT D Δ Γ (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) τ := by
  induction h with
  | mutBorrow hv hτ hge hcompat hin =>
      intro he
      rw [he] at hv
      injection hv with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact .pinnedMutBorrow rfl hτ hge hcompat hin
  | resBorrowRight hτ _ ih => exact fun he => .resBorrowRight hτ (ih he)
  | resLoanDeadRight hτ hdead hc₁ hc₂ _ ih =>
      exact fun he => .resLoanDeadRight hτ hdead hc₁ hc₂ (ih he)
  | bot hτ hc =>
      intro he
      subst he
      refine .bot hτ ?_
      unfold CompatType at hc ⊢
      rw [show (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).toBC =
        (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC by simp [Value.toBC]]
      exact hc
  | mutBorrowDeadRight hτ hdR hc =>
      intro he
      subst he
      refine .mutBorrowDeadRight hτ hdR ?_
      unfold CompatType at hc ⊢
      rw [show (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).toBC =
        (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC by simp [Value.toBC]]
      exact hc
  | shrBorrowDeadRight hτ hdR hc =>
      intro he
      subst he
      refine .shrBorrowDeadRight hτ hdR ?_
      unfold CompatType at hc ⊢
      rw [show (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).toBC =
        (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC by simp [Value.toBC]]
      exact hc
  | mutLoanRight hτ _ ih => exact fun he => .mutLoanRight hτ (ih he)
  | shrLoanRight hτ _ ih => exact fun he => .shrLoanRight hτ (ih he)
  | lit hv | var hv | cyclicMutBorrow hv | pinnedMutBorrow hv | deadMutBorrow hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | cyclicResBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | cyclicResLoan hv
  | activatedResLoan hv | activatedResLoanSkip hv | box hv | tuple hv | fnPtr hv | botBot hv
  | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv | shrLoanLeft hv | adt hv
  | folded hv | cons hv | variants hv | consVariants hv | variantsAdt hv | variantsCons hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro he
      rw [he] at hv
      cases hv

private theorem pin_toBC {v v' : Value} {S : PathElems}
    (hr : Read v S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : Write v S (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) v') :
    v'.toBC = v.toBC :=
  hw.toBC_congr hr (by simp [Value.toBC])

private theorem SharedSubtypeVT.pin_combine {Γ : BC.LftCtx} {c : Value} {τ : BC.Ty}
    (hc : SharedSubtypeVT D Δ Γ c τ)
    (ih : ∀ {S : PathElems} {c' : Value}, S ≠ [] → Read c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
      Write c S (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) c' → SharedSubtypeVT D Δ Γ c' τ)
    {S : PathElems} {c' : Value} (hr : Read c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : Write c S (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) c') : SharedSubtypeVT D Δ Γ c' τ := by
  by_cases hS : S = []
  · subst hS
    cases hw with
    | base _ hout =>
        subst hout
        have he := hr.det (.base rfl rfl)
        subst he
        exact (SharedSubtypeVT.pin_root_aux hc rfl)
    | _ => simp_all
  · exact ih hS hr hw

private theorem SharedSubtypeVT.pin_aux {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {S : PathElems} {v' : Value}, S ≠ [] → Read v S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
      Write v S (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) v' → SharedSubtypeVT D Δ Γ v' τ := by
  induction h with
  | lit hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | fnPtr hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | var hv hτ hc =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | var hv' hp hout hi =>
          cases hv'
          exact .var hout hτ hc
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hge hcompat hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | derefMutBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .mutBorrow hout hτ hge hcompat
            (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hτ hge hcompat hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | cyclicMutBorrow hv' hp hout hi =>
          cases hv'
          exact .cyclicMutBorrow hout hτ hge hcompat hsub
      | _ => simp only [reduceCtorEq] at *
  | pinnedMutBorrow hv hτ hge hcompat hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | pinnedMutBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .pinnedMutBorrow hout hτ hge hcompat
            (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hτ hge hcompat hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadMutBorrow hv' hp hout hi =>
          cases hv'
          exact .deadMutBorrow hout hτ hge hcompat hsub
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hτ hge hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadShrBorrow hv' hp hout hi =>
          cases hv'
          exact .deadShrBorrow hout hτ hge hsub
      | _ => simp only [reduceCtorEq] at *
  | mutLoan hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hle hmem hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | virtualMutLoan hv' hp hout hi =>
          cases hv'
          exact .virtualMutLoan hout hle hmem hsub
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hτ hle hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fakeMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .fakeMutLoan hout hτ hle (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | virtualMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .virtualMutLoanSkip hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fakeMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .fakeMutLoanSkip hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | shrLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .shrLoan hout hτ (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | resBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResBorrow hout hτ (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrowSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResBorrowSkip hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | resBorrowRight hτ _ ih =>
      intro S v' hS hr hw
      exact .resBorrowRight hτ (ih hS hr hw)
  | resLoan hv hge hle hcompat hin hmem hsub ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | resLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .resLoan hout hge hle hcompat (pin_combine hin ih (hr.after_child rfl) hi)
            hmem hsub
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hle hmem hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | cyclicResLoan hv' hp hout hi =>
          cases hv'
          exact .cyclicResLoan hout hle hmem hsub
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hτ hdead hcompat hsub hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResLoan hout hτ hdead hcompat hsub
            (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResLoanSkip hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | resLoanDeadRight hτ hdead hc₁ hc₂ _ ih =>
      intro S v' hS hr hw
      exact .resLoanDeadRight hτ hdead hc₁ hc₂ (ih hS hr hw)
  | box hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | derefBox hv' hp hout hi =>
          cases hv'
          subst hp
          exact .box hout hτ (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | @tuple Γ v τ vs τs hv hτ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldTuple _ _ _ v_i v_i' vs₀ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .tuple rfl hτ (by simpa using hlen) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact pin_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | botBot hv hτ hc =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | bot hv' hp hout hi =>
          cases hv'
          exact .botBot hout hτ hc
      | _ => simp only [reduceCtorEq] at *
  | botEnter hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | bot hv' hp hout hi =>
          cases hv'
          subst hp
          exact .botEnter hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | bot hτ hc =>
      intro S v' hS hr hw
      refine .bot hτ ?_
      simpa only [CompatType, pin_toBC hr hw] using hc
  | deadMutBorrowEnter hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadMutBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .deadMutBorrowEnter hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | deadShrBorrowEnter hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadShrBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .deadShrBorrowEnter hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDeadRight hτ hd hc =>
      intro S v' hS hr hw
      refine .mutBorrowDeadRight hτ hd ?_
      simpa only [CompatType, pin_toBC hr hw] using hc
  | shrBorrowDeadRight hτ hd hc =>
      intro S v' hS hr hw
      refine .shrBorrowDeadRight hτ hd ?_
      simpa only [CompatType, pin_toBC hr hw] using hc
  | shrLoanLeft hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | shrLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .shrLoanLeft hout (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | mutLoanRight hτ _ ih =>
      intro S v' hS hr hw
      exact .mutLoanRight hτ (ih hS hr hw)
  | shrLoanRight hτ _ ih =>
      intro S v' hS hr hw
      exact .shrLoanRight hτ (ih hS hr hw)
  | adt hv hτ hD hlenα hlenτ hcompτ hn hη hf hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs _ _ _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .adt rfl hτ hD hlenα hlenτ hcompτ hn hη hf (by simpa using hlen)
            (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact pin_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | folded hv hne hs =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fieldAdt hv' hget hp hout hi =>
          cases hv'
          subst hout
          exact .folded rfl hne hs
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hlenτ hcompτ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs _ _ _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .cons rfl hτ hlenτ hcompτ (by simpa using hlen) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact pin_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | variants hv hτ hD hlenτ hcompτ hVlen hlk hlen hall hσ hlenO hcompO ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldVariants _ _ _ υ_f υ' _ _ _ υs _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .variants rfl hτ hD hlenτ hcompτ hVlen hlk (by simpa using hlen)
            (fun j hj => ?_) hσ hlenO hcompO
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact pin_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | consVariants hv hτ hD hlenτ hcompτ hVlen hlk hlen hall hσ hlenO hcompO ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs _ _ _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .consVariants rfl hτ hD hlenτ hcompτ hVlen hlk (by simpa using hlen)
            (fun j hj => ?_) hσ hlenO hcompO
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact pin_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | variantsAdt hv hτ hD hlenα hlenτ hcompτ hn hη hf hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldVariants _ _ _ υ_f υ' _ _ _ υs _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .variantsAdt rfl hτ hD hlenα hlenτ hcompτ hn hη hf (by simpa using hlen)
            (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact pin_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | variantsCons hv hτ hlenτ hcompτ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldVariants _ _ _ υ_f υ' _ _ _ υs _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .variantsCons rfl hτ hlenτ hcompτ (by simpa using hlen) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact pin_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | symbolicElim hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | symbolicSubtype hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | ifThenElseTrue hv hτ hin hpin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | ifThenElse hv' hp hout hi =>
          cases hv'
          subst hp
          exact .ifThenElseTrue hout hτ (pin_combine hin ih (hr.after_child rfl) hi) hpin
      | _ => simp only [reduceCtorEq] at *
  | ifThenElseFalse hv hτ hpin hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | ifThenElse hv' hp hout hi =>
          cases hv'
          subst hp
          exact .ifThenElseFalse hout hτ hpin (pin_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *

/-- Shared views survive the pin of a dead mutable borrow anywhere inside the value. -/
theorem SharedSubtypeVT.pin {Γ : BC.LftCtx} {v v' : Value} {τ : BC.Ty}
    {S : PathElems} (h : SharedSubtypeVT D Δ Γ v τ) (hr : Read v S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : Write v S (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) v') : SharedSubtypeVT D Δ Γ v' τ :=
  pin_combine h (fun hS hr hw => h.pin_aux hS hr hw) hr hw

end SharedSubtype

/-! ### Well-formedness survives the pin -/

/-- The well-formedness of the pinned borrow, from the dead borrow's, at any set `Α`. -/
theorem Value.WellFormed.pin_node {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).WellFormed D Δ Γ Α ad) (hD : D.WellFormed) :
    (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).WellFormed D Δ Γ Α ad := by
  obtain ⟨_, hcompat, hle, hcw, hτ⟩ := h
  have hcw' : v_c.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) true := by
    cases ad with
    | false => exact hcw.mono_allowDead hD
    | true => exact hcw
  exact ⟨hle, BC.Compat.symm hcompat, .reflOld rfl, hcw', hτ, (hcw.weak hD).toBCWF, .emptyDead rfl⟩

/-- **A write along a pin path keeps well-formedness** when the written node keeps the BC view
    and the well-formedness of the node it replaces. -/
theorem Value.WellFormed.write_pinAlong {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {w w' nt old : Value} {P : PathElems}
    (hwrite : Write w P nt w') (hto : nt.toBC = old.toBC)
    (hnode : ∀ Α ad, old.WellFormed D Δ Γ Α ad → nt.WellFormed D Δ Γ Α ad) :
    ∀ {Α : BC.LftSet} {ad : Bool}, w.WellFormed D Δ Γ Α ad → Read w P old → w.PinAlong P →
      w'.WellFormed D Δ Γ Α ad := by
  induction hwrite with
  | base hP hout =>
      intro Α ad hwf hread _
      subst hP hout
      have h := hread.det (.base rfl rfl)
      subst h
      exact hnode Α ad hwf
  | var hv hP _ _ _ | cyclicMutBorrow hv hP _ _ _ | pinnedMutBorrow hv hP _ _ _
  | virtualMutLoan hv hP _ _ _ | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _
  | deadShrBorrow hv hP _ _ _ | cyclicResLoan hv hP _ _ _ =>
      intro Α ad _ _ hpa
      subst hv hP
      exact (hpa.not_none rfl).elim
  | activatedResBorrow hv hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨h1, hcw, hty⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨h1, ih hto hnode hcw hr' hp', ?_⟩
      unfold HasType at hty ⊢
      rw [hc]
      exact hty
  | activatedResLoan hv hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨h0, h1, hcw, hty⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨h0, h1, ih hto hnode hcw hr' hp', ?_⟩
      unfold HasType at hty ⊢
      rw [hc]
      exact hty
  | derefBox hv hP hout hinner ih | fakeMutLoan hv hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      exact ih hto hnode hwf hr' hp'
  | derefMutBorrow hv hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨hle, hcompat, hsub, hcw, hτ⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨hle, ?_, hsub, ih hto hnode hcw hr' hp', hτ⟩
      unfold CompatType at hcompat ⊢
      rw [hc]
      exact hcompat
  | shrLoan hv hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨hvis, hcw⟩ := hwf
      exact ⟨hvis, ih hto hnode hcw hr' hp'⟩
  | @resLoan v v_n out v_c v'_c res vis ℓ α₀ α τ_p β₀ β τ_f τs projs Pi hv hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      cases res with
      | false => exact (hpa.not_none rfl).elim
      | true =>
          obtain ⟨hp', hr'⟩ := hpa.step hread rfl
          obtain ⟨h1, h2, h3, hcw, hcompat, h6, h7, -, h9, h10, h11, h12⟩ := hwf
          have hc := hinner.toBC_congr hr' hto
          refine ⟨h1, h2, h3, ih hto hnode hcw hr' hp', ?_, h6, h7, fun h => absurd h (by simp),
            h9, h10, h11, h12⟩
          unfold CompatType at hcompat ⊢
          rw [hc]
          exact hcompat
  | fieldTuple hv hlookup hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread hlookup
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwf_i := Values.WellFormed.get hwf _ hi
      rw [hget] at hwf_i
      exact Values.WellFormed.set hwf hi (ih hto hnode hwf_i hr' hp')
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout hinner
      ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread hlookup
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨T_d, hd, h1, h2, h3, h4, h5, h6, hlenυ, hcompat, hhas, hwfυs, hwfa⟩ := hwf
      have hwf_f := Values.WellFormed.get hwfυs f hf
      rw [hget] at hwf_f
      have hc := hinner.toBC_congr hr' hto
      refine ⟨T_d, hd, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_,
        Values.WellFormed.set hwfυs hf (ih hto hnode hwf_f hr' hp'), hwfa⟩
      · simpa using hlenυ
      · intro k hk hk'
        by_cases hkf : k = f
        · subst hkf
          have h := hcompat k (by simpa using hk) hk'
          rw [hget] at h
          rw [List.getElem_set_self]
          unfold CompatType at h ⊢
          rw [hc]
          exact h
        · rw [List.getElem_set_ne (Ne.symm hkf)]
          exact hcompat k (by simpa using hk) hk'
      · intro hcons k hk hk'
        by_cases hkf : k = f
        · subst hkf
          have h := hhas hcons k (by simpa using hk) hk'
          rw [hget] at h
          rw [List.getElem_set_self]
          unfold HasType at h ⊢
          rw [hc]
          exact h
        · rw [List.getElem_set_ne (Ne.symm hkf)]
          exact hhas hcons k (by simpa using hk) hk'
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread hlookup
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨hlk, ⟨T_d, hd, hn, hτwf, hlay⟩, hwfυs⟩ := hwf
      have hwf_f := Values.WellFormed.get hwfυs f hf
      rw [hget] at hwf_f
      have hc := hinner.toBC_congr hr' hto
      refine ⟨hlk, ⟨T_d, hd, hn, hτwf, fun τf hτf => ?_⟩,
        Values.WellFormed.set hwfυs hf (ih hto hnode hwf_f hr' hp')⟩
      obtain ⟨hlenυ, hcompat⟩ := hlay τf hτf
      refine ⟨by simpa using hlenυ, fun k hk hk' => ?_⟩
      by_cases hkf : k = f
      · subst hkf
        have h := hcompat k (by simpa using hk) hk'
        rw [hget] at h
        rw [List.getElem_set_self]
        unfold CompatType at h ⊢
        rw [hc]
        exact h
      · rw [List.getElem_set_ne (Ne.symm hkf)]
        exact hcompat k (by simpa using hk) hk'
  | ifThenElse hv hP hout hinner ih =>
      intro Α ad hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨hcw, h2, hcompat, h4, h5⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨ih hto hnode hcw hr' hp', h2, ?_, h4, h5⟩
      unfold CompatType at hcompat ⊢
      rw [hc]
      exact hcompat

/-- `Value.WellFormed.write_pinAlong` with the node's well-formedness asked only at the index
    the write reaches it at (`Value.alphaAt`). -/
theorem Value.WellFormed.write_pinAlong_at {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {w w' nt old : Value} {P : PathElems}
    (hwrite : Write w P nt w') (hto : nt.toBC = old.toBC) :
    ∀ {Α : BC.LftSet} {ad : Bool},
      (old.WellFormed D Δ Γ (Value.alphaAt Γ Α w P) ad →
        nt.WellFormed D Δ Γ (Value.alphaAt Γ Α w P) ad) →
      w.WellFormed D Δ Γ Α ad → Read w P old → w.PinAlong P →
      w'.WellFormed D Δ Γ Α ad := by
  induction hwrite with
  | base hP hout =>
      intro Α ad hnode hwf hread _
      subst hP hout
      have h := hread.det (.base rfl rfl)
      subst h
      exact hnode hwf
  | var hv hP _ _ _ | cyclicMutBorrow hv hP _ _ _ | pinnedMutBorrow hv hP _ _ _
  | virtualMutLoan hv hP _ _ _ | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _
  | deadShrBorrow hv hP _ _ _ | cyclicResLoan hv hP _ _ _ =>
      intro Α ad _ _ _ hpa
      subst hv hP
      exact (hpa.not_none rfl).elim
  | activatedResBorrow hv hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨h1, hcw, hty⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨h1, ih hto (by simpa only [Value.alphaAt] using hnode) hcw hr' hp', ?_⟩
      unfold HasType at hty ⊢
      rw [hc]
      exact hty
  | activatedResLoan hv hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨h0, h1, hcw, hty⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨h0, h1, ih hto (by simpa only [Value.alphaAt] using hnode) hcw hr' hp', ?_⟩
      unfold HasType at hty ⊢
      rw [hc]
      exact hty
  | derefBox hv hP hout hinner ih | fakeMutLoan hv hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      exact ih hto (by simpa only [Value.alphaAt] using hnode) hwf hr' hp'
  | derefMutBorrow hv hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨hle, hcompat, hsub, hcw, hτ⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨hle, ?_, hsub, ih hto (by simpa only [Value.alphaAt] using hnode) hcw hr' hp', hτ⟩
      unfold CompatType at hcompat ⊢
      rw [hc]
      exact hcompat
  | shrLoan hv hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨hvis, hcw⟩ := hwf
      exact ⟨hvis, ih hto (by simpa only [Value.alphaAt] using hnode) hcw hr' hp'⟩
  | @resLoan v v_n out v_c v'_c res vis ℓ α₀ α τ_p β₀ β τ_f τs projs Pi hv hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      cases res with
      | false => exact (hpa.not_none rfl).elim
      | true =>
          obtain ⟨hp', hr'⟩ := hpa.step hread rfl
          obtain ⟨h1, h2, h3, hcw, hcompat, h6, h7, -, h9, h10, h11, h12⟩ := hwf
          have hc := hinner.toBC_congr hr' hto
          refine ⟨h1, h2, h3, ih hto (by simpa only [Value.alphaAt] using hnode) hcw hr' hp', ?_, h6, h7, fun h => absurd h (by simp),
            h9, h10, h11, h12⟩
          unfold CompatType at hcompat ⊢
          rw [hc]
          exact hcompat
  | fieldTuple hv hlookup hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread hlookup
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwf_i := Values.WellFormed.get hwf _ hi
      rw [hget] at hwf_i
      exact Values.WellFormed.set hwf hi (ih hto (by simpa only [Value.alphaAt, hlookup] using hnode) hwf_i hr' hp')
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout hinner
      ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread hlookup
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨T_d, hd, h1, h2, h3, h4, h5, h6, hlenυ, hcompat, hhas, hwfυs, hwfa⟩ := hwf
      have hwf_f := Values.WellFormed.get hwfυs f hf
      rw [hget] at hwf_f
      have hc := hinner.toBC_congr hr' hto
      refine ⟨T_d, hd, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_,
        Values.WellFormed.set hwfυs hf (ih hto (by simpa only [Value.alphaAt, hlookup] using hnode) hwf_f hr' hp'), hwfa⟩
      · simpa using hlenυ
      · intro k hk hk'
        by_cases hkf : k = f
        · subst hkf
          have h := hcompat k (by simpa using hk) hk'
          rw [hget] at h
          rw [List.getElem_set_self]
          unfold CompatType at h ⊢
          rw [hc]
          exact h
        · rw [List.getElem_set_ne (Ne.symm hkf)]
          exact hcompat k (by simpa using hk) hk'
      · intro hcons k hk hk'
        by_cases hkf : k = f
        · subst hkf
          have h := hhas hcons k (by simpa using hk) hk'
          rw [hget] at h
          rw [List.getElem_set_self]
          unfold HasType at h ⊢
          rw [hc]
          exact h
        · rw [List.getElem_set_ne (Ne.symm hkf)]
          exact hhas hcons k (by simpa using hk) hk'
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread hlookup
      obtain ⟨hf, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨hlk, ⟨T_d, hd, hn, hτwf, hlay⟩, hwfυs⟩ := hwf
      have hwf_f := Values.WellFormed.get hwfυs f hf
      rw [hget] at hwf_f
      have hc := hinner.toBC_congr hr' hto
      refine ⟨hlk, ⟨T_d, hd, hn, hτwf, fun τf hτf => ?_⟩,
        Values.WellFormed.set hwfυs hf (ih hto (by simpa only [Value.alphaAt, hlookup] using hnode) hwf_f hr' hp')⟩
      obtain ⟨hlenυ, hcompat⟩ := hlay τf hτf
      refine ⟨by simpa using hlenυ, fun k hk hk' => ?_⟩
      by_cases hkf : k = f
      · subst hkf
        have h := hcompat k (by simpa using hk) hk'
        rw [hget] at h
        rw [List.getElem_set_self]
        unfold CompatType at h ⊢
        rw [hc]
        exact h
      · rw [List.getElem_set_ne (Ne.symm hkf)]
        exact hcompat k (by simpa using hk) hk'
  | ifThenElse hv hP hout hinner ih =>
      intro Α ad hnode hwf hread hpa
      subst hv hP hout
      obtain ⟨hp', hr'⟩ := hpa.step hread rfl
      obtain ⟨hcw, h2, hcompat, h4, h5⟩ := hwf
      have hc := hinner.toBC_congr hr' hto
      refine ⟨ih hto (by simpa only [Value.alphaAt] using hnode) hcw hr' hp', h2, ?_, h4, h5⟩
      unfold CompatType at hcompat ⊢
      rw [hc]
      exact hcompat

/-! ### Reads around a write along a pin path -/

/-- **Reads after a write that keeps the children of the written node**, along a pin path: a
    read of the new environment is the written node, a read of the old environment, or a
    strict ancestor of the written node, which is a node of the pin spine. -/
theorem EnvWrite.keepPin_read_back {Ω Ω' : Env} {π ρ : Path} {root ov nv x : Value}
    (hl : Ω.lookup π.pos = some root) (hm : Read root π.projs ov) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π nv Ω') (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : EnvRead Ω' ρ x) :
    (ρ = π ∧ x = nv) ∨ EnvRead Ω ρ x ∨
      (∃ e S y, ρ.pos = π.pos ∧ π.projs = ρ.projs ++ e :: S ∧ EnvRead Ω ρ y ∧
        Write y (e :: S) nv x ∧ y.pinSpineHead = true) := by
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₁ out
  have he : v₁ = root := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  obtain ⟨hlx, hrx⟩ := hx
  rename_i r
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, Env.lookup_update_self hl] at hlx
    cases hlx
    rcases hwv.read_cases hrx with ⟨_, hs⟩ | ⟨S, hR, hn⟩ | ⟨S, hS, hSne, old, hold, hwo⟩
    · exact .inr (.inl (.base (hpos ▸ hl) hs))
    · cases S with
      | nil =>
          left
          refine ⟨?_, hn.det (.base rfl rfl)⟩
          cases ρ
          cases π
          simp only at hpos hR ⊢
          subst hpos
          simp [hR]
      | cons e S =>
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
          rw [← hc e] at hce
          refine .inr (.inl (.base (hpos ▸ hl) ?_))
          rw [hR]
          exact hm.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)
    · cases S with
      | nil => exact (hSne rfl).elim
      | cons e S =>
          refine .inr (.inr ⟨e, S, old, hpos.symm, hS, .base (hpos ▸ hl) hold, hwo, ?_⟩)
          rw [hS] at hpa
          exact hpa.head_of_read hold
  · rw [Env.lookup_update_ne hpos] at hlx
    exact .inr (.inl (.base hlx hrx))

/-- **Reads before a write that keeps the children of the written node**, along a pin path. -/
theorem EnvWrite.keepPin_read_fwd {Ω Ω' : Env} {π ρ : Path} {root ov nv x : Value}
    (hl : Ω.lookup π.pos = some root) (hm : Read root π.projs ov) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π nv Ω') (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : EnvRead Ω ρ x) :
    (ρ = π ∧ x = ov) ∨ EnvRead Ω' ρ x ∨
      (∃ e S y, ρ.pos = π.pos ∧ π.projs = ρ.projs ++ e :: S ∧ EnvRead Ω' ρ y ∧
        Write x (e :: S) nv y ∧ x.pinSpineHead = true) := by
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₁ out
  have he : v₁ = root := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  obtain ⟨hlx, hrx⟩ := hx
  rename_i r
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, hl] at hlx
    cases hlx
    have hl₂ : (Ω.update π.pos out).lookup ρ.pos = some out := hpos ▸ Env.lookup_update_self hl
    by_cases hPR : π.projs <+: ρ.projs
    · obtain ⟨S, hS⟩ := hPR
      rw [← hS] at hrx
      obtain ⟨m, hmr, hms⟩ := hrx.split
      have hme := hmr.det hm
      subst hme
      cases S with
      | nil =>
          left
          refine ⟨?_, hms.det (.base rfl rfl)⟩
          cases ρ
          cases π
          simp only at hpos hS ⊢
          subst hpos
          simp [← hS]
      | cons e S =>
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hms
          rw [hc e] at hce
          refine .inr (.inl (.base hl₂ ?_))
          rw [← hS]
          exact hwv.readback.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)
    · by_cases hRP : ρ.projs <+: π.projs
      · obtain ⟨S, hS⟩ := hRP
        cases S with
        | nil => exact (hPR (by simp [← hS])).elim
        | cons e S =>
            rw [← hS] at hwv
            obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hwv
            have he := hv₁.det hrx
            subst he
            refine .inr (.inr ⟨e, S, v₁', hpos.symm, hS.symm, .base hl₂ hw₀.readback, hw₁, ?_⟩)
            rw [← hS] at hpa
            exact hpa.head_of_read hrx
      · exact .inr (.inl (.base hl₂ ((hwv.read_disjoint_value ⟨hPR, hRP⟩).mpr hrx)))
  · exact .inr (.inl (.base (by rw [Env.lookup_update_ne hpos]; exact hlx) hrx))

end BorrowCheck.LLBCA
