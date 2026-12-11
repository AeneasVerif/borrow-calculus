module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotPass

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Hidden mode is permanent along a path. -/
theorem Value.snapshotPathMode_true (v : Value) (P : PathElems) :
    v.snapshotPathMode P true = true := by
  induction P generalizing v with
  | nil => rfl
  | cons e P ih =>
      simp only [Value.snapshotPathMode]
      cases v.childAt e with
      | none => rfl
      | some c =>
          have hm : v.snapshotChildMode true = true := by
            cases v with
            | lit | var | tuple | box | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
            | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
            | deadShrBorrow | bot | adt | variants | resLoan | resBorrow | activatedResLoan
            | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr =>
                simp only [Value.snapshotChildMode]
          simp only [hm]
          exact ih c

/-- A path whose final mode is visible starts in visible mode. -/
theorem Value.snapshotPathMode_eq_false {v : Value} {P : PathElems} {hidden : Bool}
    (h : v.snapshotPathMode P hidden = false) : hidden = false := by
  cases hidden with
  | false => rfl
  | true =>
      rw [Value.snapshotPathMode_true] at h
      exact h

/-- Crossing an old cyclic owner enables the hidden mode. -/
theorem Read.snapshotPathMode_of_cycle {v r : Value} {P : PathElems} (h : Read v P r)
    (hh : PathElem.cycle ∈ P) (hidden : Bool) : v.snapshotPathMode P hidden = true := by
  induction P generalizing v hidden with
  | nil => cases hh
  | cons e P ih =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      simp only [Value.snapshotPathMode, hc]
      rcases List.mem_cons.mp hh with rfl | hm
      · have hm : v.snapshotChildMode hidden = true := by
          cases v with
          | cyclicMutBorrow => simp only [Value.snapshotChildMode]
          | lit | var | tuple | box | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
          | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
          | deadShrBorrow | bot | adt | variants | resLoan | resBorrow | activatedResLoan
          | activatedResBorrow | cyclicResLoan | cyclicResBorrow | ifThenElse | fnPtr =>
              simp [Value.childAt] at hc
        simp only [hm]
        exact Value.snapshotPathMode_true c P
      · exact ih hi hm _

/-- In visible mode every child of the pass is the pass of the child. -/
theorem Value.cyclicSnapshot_childAt_visible {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (bases : SnapTable) (A : BC.LftSet) :
    (v.cyclicSnapshot bases false A).childAt e =
      some (c.cyclicSnapshot bases (v.snapshotChildMode false)
        (Value.alphaAt bases.ctx A v [e])) := by
  cases v with
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt]
      | var | deref | bot | cycle | loan | field => cases hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | var =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt]
      | deref | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | box | mutBorrow | pinnedMutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt]
      | var | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt]
      | var | deref | bot | loan | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow α p₀ p q₀ q inner | deadShrBorrow α t₀ t inner | bot inner t =>
      cases e with
      | bot =>
          cases inner with
          | none => simp [Value.childAt] at hc
          | some w =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst c
              simp only [Value.cyclicSnapshot, Value.childAt, Value.cyclicSnapshotOpt,
                Value.snapshotChildMode, Value.alphaAt]
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | tuple =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt,
            hc]
          exact Values.cyclicSnapshot_lookup hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons αs τs vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt,
            hc, Bool.false_and, SnapTable.realizeFields_of_not bases _ (.inr (.inl rfl))]
          exact Values.cyclicSnapshot_lookup hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode, Value.alphaAt,
            hc]
          exact Values.cyclicSnapshot_lookup hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- One step of the local index, read through the child. -/
private theorem Value.alphaAt_cons_child {Γ : BC.LftCtx} {A : BC.LftSet} {v c : Value}
    {e : PathElem} {P : PathElems} (hc : v.childAt e = some c) :
    Value.alphaAt Γ A v (e :: P) = Value.alphaAt Γ (Value.alphaAt Γ A v [e]) c P := by
  have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  exact Value.alphaAt_append (P := [e]) (Q := P) hr

theorem Read.cyclicSnapshot_visible {v r : Value} {P : PathElems}
    (hr : Read v P r) (bases : SnapTable) (hidden : Bool) (A : BC.LftSet)
    (hm : v.snapshotPathMode P hidden = false) :
    Read (v.cyclicSnapshot bases hidden A) P
      (r.cyclicSnapshot bases false (Value.alphaAt bases.ctx A v P)) := by
  have hh := Value.snapshotPathMode_eq_false hm
  subst hh
  induction P generalizing v A with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst r
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hr
      simp only [Value.snapshotPathMode, hc] at hm
      have hcm := Value.snapshotPathMode_eq_false hm
      rw [hcm] at hm
      rw [Value.alphaAt_cons_child hc]
      have hchild := Value.cyclicSnapshot_childAt_visible hc bases A
      rw [hcm] at hchild
      exact Read.cons_iff.mpr ⟨_, hchild, ih hi _ hm⟩

/-- `Env.alphaAt_append` for an unfolded path append. -/
theorem Env.alphaAt_append' {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    {Q : PathElems} (hread : EnvRead Ω π v) :
    Ω.alphaAt Γ ⟨π.pos, π.projs ++ Q⟩ = Value.alphaAt Γ (Ω.alphaAt Γ π) v Q :=
  Env.alphaAt_append hread

def Env.snapshotPathMode (Ω : Env) (π : Path) : Bool :=
  match Ω.lookup π.pos with
  | none => false
  | some v => v.snapshotPathMode π.projs false

theorem Env.cyclicSnapshot_lookup
    {Ω : Env} {i : Nat} {v : Value} (h : Ω.lookup i = some v)
    (bases : SnapTable) :
    (Ω.cyclicSnapshot bases).lookup i = some (v.cyclicSnapshot bases false ∅) := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp h
  simp only at heq
  subst old
  simp only [Env.lookup, Env.cyclicSnapshot_bindings, hget, Option.map_some]

/-- Reads survive the pass, up to the realizations of the exposed abstract ADTs
    crossed in hidden mode. -/
theorem EnvRead.cyclicSnapshot
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (bases : SnapTable) :
    ∃ r', EnvRead (Ω.cyclicSnapshot bases) π r' ∧
      Value.RealizedStar bases.decls bases.ctx
        (v.cyclicSnapshot bases (Ω.snapshotPathMode π) (Ω.alphaAt bases.ctx π)) r' := by
  cases h with
  | base hlook hr =>
      simp only [Env.snapshotPathMode, Env.alphaAt, hlook]
      obtain ⟨r', hr', hstar⟩ := hr.cyclicSnapshot bases false ∅
      exact ⟨r', .base (Env.cyclicSnapshot_lookup hlook bases) hr', hstar⟩

/-- Exact reads along visible paths. -/
theorem EnvRead.cyclicSnapshot_visible
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (bases : SnapTable) (hm : Ω.snapshotPathMode π = false) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (v.cyclicSnapshot bases false (Ω.alphaAt bases.ctx π)) := by
  cases h with
  | base hlook hr =>
      simp only [Env.snapshotPathMode, hlook] at hm
      simp only [Env.alphaAt, hlook]
      exact .base (Env.cyclicSnapshot_lookup hlook bases)
        (hr.cyclicSnapshot_visible bases false ∅ hm)

theorem EnvRead.snapshotPathMode_of_cycle
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (hh : PathElem.cycle ∈ π.projs) : Ω.snapshotPathMode π = true := by
  cases h with
  | base hlook hr =>
      simp only [Env.snapshotPathMode, hlook]
      exact hr.snapshotPathMode_of_cycle hh false

theorem EnvRead.cyclicSnapshot_cml
    {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) (bases : SnapTable) :
    ∃ xs, EnvRead (Ω.cyclicSnapshot bases) π
      (.cyclicMutLoan vis ℓ Α_c α (bases ℓ) (List.replicate τs.length (bases.lview ℓ) ++ xs)) ∧
      ∀ (Δ : BC.TyVarCtx), bases.decls.WellFormed →
        (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ))).WellFormed
          bases.decls Δ →
        (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ) ++ xs)).WellFormed
          bases.decls Δ ∧ ∀ (Γ' : BC.LftCtx) (G : BC.LftSet),
        BC.Subtype bases.decls Δ Γ' G
          (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ) ++ xs))
          (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ))) := by
  obtain ⟨r', hr', hstar⟩ := h.cyclicSnapshot bases
  simp only [Value.cyclicSnapshot] at hstar
  obtain ⟨τs', rfl, xs, rfl, hle⟩ := hstar.inv_cyclicMutLoan
  exact ⟨xs, hr', hle⟩

theorem EnvRead.cyclicSnapshot_cml_shared
    {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) (bases : SnapTable) :
    ∃ xs, EnvRead (Ω.cyclicSnapshot bases) π
      (.cyclicMutLoan vis ℓ Α_c α (bases ℓ) (List.replicate τs.length (bases.lview ℓ) ++ xs)) ∧
      ∀ (Δ : BC.TyVarCtx), bases.decls.WellFormed →
        (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ))).WellFormed
          bases.decls Δ →
        (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ) ++ xs)).WellFormed
          bases.decls Δ ∧ ∀ Γ' : BC.LftCtx,
        BC.SharedSubtype bases.decls Δ Γ'
          (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ) ++ xs))
          (latestFuture (bases ℓ) (List.replicate τs.length (bases.lview ℓ))) := by
  obtain ⟨r', hr', hstar⟩ := h.cyclicSnapshot bases
  simp only [Value.cyclicSnapshot] at hstar
  obtain ⟨xs, rfl, hle⟩ := Value.RealizedStar.inv_cyclicMutLoan_shared hstar
  exact ⟨xs, hr', hle⟩

theorem EnvRead.cyclicSnapshot_cmb
    {Ω : Env} {π : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (h : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)) (bases : SnapTable) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c (v.cyclicSnapshot bases true Α_c)) := by
  obtain ⟨r', hr', hstar⟩ := h.cyclicSnapshot bases
  simp only [Value.cyclicSnapshot] at hstar
  rw [hstar.inv_cyclicMutBorrow] at hr'
  exact hr'

end BorrowCheck.LLBCA

end
