module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBFolds

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: reads across the forget

The folds of `ForgetSteps` only rewrite constructor nodes along no-borrow-loan paths, keeping their
children, so every other node of the borrow's current value is read at the same path before and
after them. -/

/-- A node that is not a constructor node (box, tuple or ADT value): a no-borrow-loan path never
    stops strictly above it, and a fold never writes it. -/
def Value.NotStruct : Value → Prop
  | .box _ => False
  | .tuple _ => False
  | .adt .. => False
  | _ => True

/-- A no-borrow-loan path read down a prefix continues as a no-borrow-loan path. -/
theorem Value.NoBorrowLoanPath.read_append : ∀ (R : PathElems) {S : PathElems} {v old : Value},
    v.NoBorrowLoanPath (R ++ S) → Read v R old → old.NoBorrowLoanPath S
  | [], _, _, _, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | e :: R, S, v, old, h, hr => by
      obtain ⟨c, hc, hcR⟩ := Read.cons_iff.mp hr
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.NoBorrowLoanPath.read_append R h hcR
          | _ => simp [Value.NoBorrowLoanPath] at h
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hwP⟩ := h
              simp only [Value.childAt] at hc
              rw [hc] at hw
              cases hw
              exact Value.NoBorrowLoanPath.read_append R hwP hcR
          | _ => simp [Value.NoBorrowLoanPath] at h
      | adt T n cons a τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hwP⟩ := h
                  simp only [Value.childAt] at hc
                  rw [hc] at hw
                  cases hw
                  exact Value.NoBorrowLoanPath.read_append R hwP hcR
              | _ => simp [Value.NoBorrowLoanPath] at h
          | false =>
              cases e with
              | _ => simp [Value.NoBorrowLoanPath] at h
      | _ => cases e with
          | _ => simp [Value.NoBorrowLoanPath] at h

/-- A node strictly above the end of a no-borrow-loan path is a constructor node. -/
theorem Value.NoBorrowLoanPath.not_notStruct {v : Value} {e : PathElem} {S : PathElems}
    (h : v.NoBorrowLoanPath (e :: S)) : ¬ v.NotStruct := by
  cases v with
  | box => simp [Value.NotStruct]
  | tuple => simp [Value.NotStruct]
  | adt => simp [Value.NotStruct]
  | _ => cases e with
      | _ => simp [Value.NoBorrowLoanPath] at h

/-- Writing strictly below a constructor node gives a constructor node. -/
theorem Write.not_notStruct_of_cons {old new out : Value} {e : PathElem} {S : PathElems}
    (hw : Write old (e :: S) new out) (ho : ¬ old.NotStruct) : ¬ out.NotStruct := by
  cases hw with
  | base hp _ => cases hp
  | derefBox hv _ hout _ =>
      subst hout
      simp [Value.NotStruct]
  | fieldTuple hv _ _ hout _ =>
      subst hout
      simp [Value.NotStruct]
  | fieldAdt hv _ _ hout _ =>
      subst hout
      simp [Value.NotStruct]
  | var hv _ _ _ | derefMutBorrow hv _ _ _ | cyclicMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
  | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _ | bot hv _ _ _ | shrLoan hv _ _ _
  | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _
  | activatedResBorrow hv _ _ _ | resLoan hv _ _ _ | activatedResLoan hv _ _ _
  | cyclicResLoan hv _ _ _ | ifThenElse hv _ _ _ =>
      subst hv
      simp [Value.NotStruct] at ho
  | fieldVariants hv _ _ _ _ =>
      subst hv
      simp [Value.NotStruct] at ho

/-- **One fold write keeps the other nodes, read back.** -/
theorem Write.noBorrowLoanPath_read_back {v v' u u' x : Value} {P R : PathElems}
    (hfp : v.NoBorrowLoanPath P) (hr : Read v P u) (hw : Write v P u' v')
    (hc : ∀ e, u.childAt e = u'.childAt e) (hu' : ¬ u'.NotStruct)
    (hx : x.NotStruct) (hR : Read v' R x) : Read v R x := by
  rcases Write.read_cases hw hR with ⟨-, h⟩ | ⟨S, rfl, hS⟩ | ⟨S, rfl, hne, old, hold, hwo⟩
  · exact h
  · cases S with
    | nil =>
        cases Read.det hS (.base rfl rfl)
        exact absurd hx hu'
    | cons e S =>
        obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hS
        rw [← hc e] at hce
        exact hr.append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S =>
        exact absurd hx (hwo.not_notStruct_of_cons
          (Value.NoBorrowLoanPath.not_notStruct (Value.NoBorrowLoanPath.read_append R hfp hold)))

/-- **One fold write keeps the other nodes, read forward.** -/
theorem Write.noBorrowLoanPath_read_fwd {v v' u u' x : Value} {P R : PathElems}
    (hfp : v.NoBorrowLoanPath P) (hr : Read v P u) (hw : Write v P u' v')
    (hc : ∀ e, u.childAt e = u'.childAt e) (hu : ¬ u.NotStruct)
    (hx : x.NotStruct) (hR : Read v R x) : Read v' R x := by
  by_cases hpre : P <+: R
  · obtain ⟨S, rfl⟩ := hpre
    obtain ⟨mid, hmid, hS⟩ := Read.split hR
    cases Read.det hmid hr
    cases S with
    | nil =>
        cases Read.det hS (.base rfl rfl)
        exact absurd hx hu
    | cons e S =>
        obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hS
        rw [hc e] at hce
        exact (Write.readback hw).append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
  · by_cases hpre' : R <+: P
    · obtain ⟨S, rfl⟩ := hpre'
      cases S with
      | nil => exact absurd (by simp) hpre
      | cons e S =>
          exact absurd hx
            (Value.NoBorrowLoanPath.not_notStruct (Value.NoBorrowLoanPath.read_append R hfp hR))
    · exact (Write.read_disjoint_value hw ⟨hpre, hpre'⟩).mpr hR

/-- **The fold sequence keeps every non-constructor node** of the borrow's current value, at
    the same path. -/
theorem ForgetSteps.read_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    {R : PathElems} {x : Value} (hx : x.NotStruct) : Read vN R x ↔ Read v₀ R x := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := h
  suffices key : ∀ k, k ≤ n → ∀ v, vs[k]? = some v → (Read v R x ↔ Read v₀ R x) from
    key n le_rfl vN hN
  intro k
  induction k with
  | zero =>
      intro _ v hv
      rw [h0] at hv
      cases hv
      exact Iff.rfl
  | succ k ih =>
      intro hk v' hv'
      have hkn : k < n := by omega
      obtain ⟨hfp, hr, hfv, hw⟩ := hst k Pis[k] γss[k] vs[k] us[k] us'[k] v'
        (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega)) hv'
      have ihk := ih (by omega) vs[k] (List.getElem?_eq_getElem (by omega))
      cases hfv with
      | value hv₀ hv₁ =>
          have hc : ∀ e, us[k].childAt e = us'[k].childAt e := by
            intro e
            rw [hv₀, hv₁]
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse => rfl
          have hu : ¬ us[k].NotStruct := by
            rw [hv₀]
            simp [Value.NotStruct]
          have hu' : ¬ us'[k].NotStruct := by
            rw [hv₁]
            simp [Value.NotStruct]
          exact ⟨fun hR => ihk.mp (hw.noBorrowLoanPath_read_back hfp hr hc hu' hx hR),
            fun hR => hw.noBorrowLoanPath_read_fwd hfp hr hc hu hx (ihk.mpr hR)⟩

theorem Path.append_nil_elems (π : Path) : π ++ ([] : PathElems) = π := by
  obtain ⟨p, P⟩ := π
  change (⟨p, P ++ []⟩ : Path) = ⟨p, P⟩
  rw [List.append_nil]

open Classical in
/-- The position of a node of `Ω` once a `⊥` is inserted at `π`: below `π`, one `⊥` deeper. -/
noncomputable def Path.underBot (π ρ : Path) : Path :=
  if π.IsPrefix ρ then ⟨ρ.pos, π.projs ++ .bot :: ρ.projs.drop π.projs.length⟩ else ρ

theorem Path.underBot_append (π : Path) (S : PathElems) :
    π.underBot (π ++ S) = π ++ (PathElem.bot :: S) := by
  have h : π.IsPrefix (π ++ S) := ⟨rfl, List.prefix_append _ _⟩
  simp only [Path.underBot, h, if_true]
  change (⟨π.pos, π.projs ++ .bot :: (π.projs ++ S).drop π.projs.length⟩ : Path) = _
  rw [List.drop_left]
  rfl

theorem Path.underBot_of_not {π ρ : Path} (h : ¬ π.IsPrefix ρ) : π.underBot ρ = ρ := by
  simp [Path.underBot, h]

theorem Path.underBot_injective (π : Path) : Function.Injective π.underBot := by
  intro ρ ρ' he
  by_cases h : π.IsPrefix ρ
  · obtain ⟨hp, S, hS⟩ := h
    obtain ⟨p, P⟩ := ρ
    change π.pos = p at hp
    change π.projs ++ S = P at hS
    subst hp hS
    have h1 : π.underBot ⟨π.pos, π.projs ++ S⟩ = π ++ (PathElem.bot :: S) :=
      Path.underBot_append π S
    rw [h1] at he
    by_cases h' : π.IsPrefix ρ'
    · obtain ⟨hp', S', hS'⟩ := h'
      obtain ⟨p', P'⟩ := ρ'
      change π.pos = p' at hp'
      change π.projs ++ S' = P' at hS'
      subst hp' hS'
      have h1' : π.underBot ⟨π.pos, π.projs ++ S'⟩ = π ++ (PathElem.bot :: S') :=
        Path.underBot_append π S'
      rw [h1'] at he
      have := congrArg Path.projs he
      change π.projs ++ PathElem.bot :: S = π.projs ++ PathElem.bot :: S' at this
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at this
      rw [this]
    · rw [Path.underBot_of_not h'] at he
      exact absurd (he ▸ ⟨rfl, List.prefix_append _ _⟩ : π.IsPrefix ρ') h'
  · rw [Path.underBot_of_not h] at he
    by_cases h' : π.IsPrefix ρ'
    · obtain ⟨hp', S', hS'⟩ := h'
      obtain ⟨p', P'⟩ := ρ'
      change π.pos = p' at hp'
      change π.projs ++ S' = P' at hS'
      subst hp' hS'
      have h1' : π.underBot ⟨π.pos, π.projs ++ S'⟩ = π ++ (PathElem.bot :: S') :=
        Path.underBot_append π S'
      rw [h1'] at he
      exact absurd (he.symm ▸ ⟨rfl, List.prefix_append _ _⟩ : π.IsPrefix ρ) h
    · rw [Path.underBot_of_not h'] at he
      exact he

section ForgetReads

variable {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {β₀ : Lifetime} {a : Option Lifetime}
  {τ_p₀ τ_p : BC.Ty} {v₀ vN : Value} {τ_b : BC.Ty}

/-- **A node after the forget write, read back**: below the new `⊥`, the source's node one `⊥`
    shallower (`Path.underBot`), the same except for the forgotten borrow itself (whose current
    value is folded) and the strict ancestors of `π` (written below). -/
theorem EnvWrite.forget_read_back
    (hr : EnvRead Ω π (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ : Path} {x : Value} (hx : EnvRead Ω' ρ x) (hns : x.NotStruct) :
    (ρ = π ∧ x = .bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) ∨
    ∃ ρ₀, ρ = π.underBot ρ₀ ∧
      (EnvRead Ω ρ₀ x ∨ (ρ₀ = π ∧ x = .mutBorrow ℓ β₀ a τ_p₀ τ_p vN) ∨
        ∃ S, π = ρ₀ ++ S ∧ S ≠ [] ∧ ∃ old, EnvRead Ω ρ₀ old ∧
          Write old S (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) x) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · exact .inr ⟨ρ, (Path.underBot_of_not hd.1).symm, .inl hrE⟩
  · cases S with
    | nil =>
        cases Read.det hS (.base rfl rfl)
        exact .inl ⟨Path.append_nil_elems π, rfl⟩
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hS
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil =>
                cases Read.det hcS (.base rfl rfl)
                have h1 := Path.underBot_append π []
                rw [Path.append_nil_elems] at h1
                exact .inr ⟨π, h1.symm, .inr (.inl ⟨rfl, rfl⟩)⟩
            | cons e S =>
                obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hcS
                cases e with
                | deref =>
                    simp only [Value.childAt, Option.some.injEq] at hd
                    subst hd
                    refine .inr ⟨π ++ (PathElem.deref :: S), (Path.underBot_append π _).symm, .inl ?_⟩
                    obtain ⟨p, P⟩ := π
                    exact EnvRead.append hr (Read.cons_iff.mpr ⟨v₀, rfl, (hrel S x hns).mp hdS⟩)
                | _ => simp [Value.childAt] at hd
        | _ => simp [Value.childAt] at hc
  · subst hπ
    have hnp : ¬ (ρ ++ S).IsPrefix ρ := by
      rintro ⟨-, h⟩
      have := h.length_le
      simp only [Path.append_projs, List.length_append] at this
      cases S with
      | nil => exact hne rfl
      | cons => simp only [List.length_cons] at this; omega
    exact .inr ⟨ρ, (Path.underBot_of_not hnp).symm, .inr (.inr ⟨S, rfl, hne, old, hold, hwo⟩)⟩

/-- **A node of the source, read forward after the forget write.** -/
theorem EnvWrite.forget_read_fwd
    (hr : EnvRead Ω π (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ₀ : Path} {x : Value} (hx : EnvRead Ω ρ₀ x) (hns : x.NotStruct) :
    EnvRead Ω' (π.underBot ρ₀) x ∨ (ρ₀ = π ∧ x = .mutBorrow ℓ β₀ a τ_p₀ τ_p v₀) ∨
      ∃ S, π = ρ₀ ++ S ∧ S ≠ [] ∧ ∃ new, EnvRead Ω' ρ₀ new ∧
        Write x S (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) new := by
  by_cases hp : π.IsPrefix ρ₀
  · obtain ⟨hpos, S, hS⟩ := hp
    obtain ⟨p, P⟩ := ρ₀
    change π.pos = p at hpos
    change π.projs ++ S = P at hS
    subst hpos hS
    rw [show (⟨π.pos, π.projs ++ S⟩ : Path) = π ++ S from rfl, Path.underBot_append]
    obtain ⟨mid, hmid, hmS⟩ := EnvRead.split hx
    obtain ⟨p, P⟩ := π
    cases EnvRead.det hmid hr
    cases S with
    | nil =>
        cases Read.det hmS (.base rfl rfl)
        exact .inr (.inl ⟨Path.append_nil_elems _, rfl⟩)
    | cons e S =>
        obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hmS
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            refine .inl (EnvRead.append hw.read_written (Read.cons_iff.mpr ⟨_, rfl,
              Read.cons_iff.mpr ⟨vN, rfl, (hrel S x hns).mpr hdS⟩⟩))
        | _ => simp [Value.childAt] at hd
  · rw [Path.underBot_of_not hp]
    by_cases hp' : ρ₀.IsPrefix π
    · obtain ⟨hpos, S, hS⟩ := hp'
      have hne : S ≠ [] := by
        rintro rfl
        exact hp ⟨hpos.symm, by rw [← hS]; simp⟩
      refine .inr (.inr ⟨S, ?_, hne, ?_⟩)
      · obtain ⟨p, P⟩ := π
        change ρ₀.pos = p at hpos
        change ρ₀.projs ++ S = P at hS
        subst hpos hS
        rfl
      · cases hw with
        | base hl hwr hΩ' =>
            obtain ⟨p, P⟩ := π
            change ρ₀.pos = p at hpos
            change ρ₀.projs ++ S = P at hS
            subst hpos hS
            obtain ⟨old, out, hro, hwo, hwout⟩ := Write.split hwr
            cases hx with
            | base hl' hrd =>
                rw [hl] at hl'
                cases hl'
                cases Read.det hrd hro
                refine ⟨out, ?_, hwo⟩
                subst hΩ'
                exact .base (Env.lookup_update_self hl) (Write.readback hwout)
    · exact .inl ((EnvWrite.read_disjoint hw ⟨hp, hp'⟩).mpr hx)

/-- A non-constructor node whose spine head is unset. -/
theorem Value.notStruct_of_head {x : Value} (h : x.mutableSpineHead = false) : x.NotStruct := by
  cases x with
  | box | tuple | adt => simp [Value.mutableSpineHead] at h
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | bot | fnPtr | ifThenElse | variants => trivial

/-- A strict ancestor of the forgotten borrow, rewritten by the forget, has its spine head set. -/
theorem forget_ancestor_head {root : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    {ρ₀ : Path} {S : PathElems} (hπ : π = ρ₀ ++ S) (hne : S ≠ []) {old x nb : Value}
    (hold : EnvRead Ω ρ₀ old) (hwo : Write old S nb x) : x.mutableSpineHead = true := by
  subst hπ
  cases hold with
  | base hl' hrd =>
      change Ω.lookup ρ₀.pos = _ at hl
      rw [hl] at hl'
      cases hl'
      rw [← hwo.mutableSpineHead_eq hne]
      refine MutRead.ancestor_head hmr hrd (List.prefix_append _ _) fun h => hne ?_
      simpa using h

/-- **A leaf after the forget, read back** (spine head unset: loans, shared borrows, pinned and
    cyclic borrows, literals, …). -/
theorem EnvWrite.forget_leaf_back {root : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ : Path} {x : Value} (hx : EnvRead Ω' ρ x) (hs : x.mutableSpineHead = false) :
    ∃ ρ₀, ρ = π.underBot ρ₀ ∧ EnvRead Ω ρ₀ x := by
  rcases EnvWrite.forget_read_back (.base hl hmr.toRead) hw hrel hx (Value.notStruct_of_head hs)
    with ⟨-, rfl⟩ | ⟨ρ₀, hρ, h | ⟨-, rfl⟩ | ⟨S, hπ, hne, old, hold, hwo⟩⟩
  · simp [Value.mutableSpineHead] at hs
  · exact ⟨ρ₀, hρ, h⟩
  · simp [Value.mutableSpineHead] at hs
  · rw [forget_ancestor_head hl hmr hπ hne hold hwo] at hs
    cases hs

/-- **A leaf of the source, read forward after the forget.** -/
theorem EnvWrite.forget_leaf_fwd {root : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ₀ : Path} {x : Value} (hx : EnvRead Ω ρ₀ x) (hs : x.mutableSpineHead = false) :
    EnvRead Ω' (π.underBot ρ₀) x := by
  rcases EnvWrite.forget_read_fwd (.base hl hmr.toRead) hw hrel hx (Value.notStruct_of_head hs)
    with h | ⟨-, rfl⟩ | ⟨S, hπ, hne, -, -, -⟩
  · exact h
  · simp [Value.mutableSpineHead] at hs
  · subst hπ
    cases hx with
    | base hl' hrd =>
        change Ω.lookup ρ₀.pos = _ at hl
        rw [hl] at hl'
        cases hl'
        have h := MutRead.ancestor_head hmr hrd (List.prefix_append _ _) fun h => hne (by simpa using h)
        rw [hs] at h
        cases h

/-- **A mutable borrow after the forget, read back**, with the same header. -/
theorem EnvWrite.forget_mutBorrow_back {root : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ : Path} {ℓ' : LoanId} {a₀' : Lifetime} {a' : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hx : EnvRead Ω' ρ (.mutBorrow ℓ' a₀' a' p₀ p c)) :
    ∃ ρ₀ c₀, ρ = π.underBot ρ₀ ∧ EnvRead Ω ρ₀ (.mutBorrow ℓ' a₀' a' p₀ p c₀) := by
  rcases EnvWrite.forget_read_back (.base hl hmr.toRead) hw hrel hx trivial
    with ⟨-, he⟩ | ⟨ρ₀, hρ, h | ⟨rfl, he⟩ | ⟨S, hπ, hne, old, hold, hwo⟩⟩
  · cases he
  · exact ⟨ρ₀, c, hρ, h⟩
  · simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := he
    exact ⟨ρ₀, v₀, hρ, .base hl hmr.toRead⟩
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S =>
        obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwo
        exact ⟨ρ₀, w, hρ, hold⟩

/-- **A mutable borrow of the source, read forward after the forget**, with the same header. -/
theorem EnvWrite.forget_mutBorrow_fwd {root : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ₀ : Path} {ℓ' : LoanId} {a₀' : Lifetime} {a' : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hx : EnvRead Ω ρ₀ (.mutBorrow ℓ' a₀' a' p₀ p c)) :
    ∃ c', EnvRead Ω' (π.underBot ρ₀) (.mutBorrow ℓ' a₀' a' p₀ p c') := by
  rcases EnvWrite.forget_read_fwd (.base hl hmr.toRead) hw hrel hx trivial
    with h | ⟨rfl, he⟩ | ⟨S, hπ, hne, new, hnew, hwn⟩
  · exact ⟨c, h⟩
  · simp only [Value.mutBorrow.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := he
    have h1 := Path.underBot_append ρ₀ []
    rw [Path.append_nil_elems] at h1
    rw [h1]
    obtain ⟨p', P'⟩ := ρ₀
    exact ⟨vN, EnvRead.append hw.read_written (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)⟩
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S =>
        obtain ⟨w, rfl⟩ := Write.mutBorrow_target_inv hwn
        have hnp : ¬ π.IsPrefix ρ₀ := by
          rintro ⟨-, h⟩
          have := h.length_le
          rw [hπ] at this
          simp only [Path.append_projs, List.length_append, List.length_cons] at this
          omega
        rw [Path.underBot_of_not hnp]
        exact ⟨w, hnew⟩

/-- **A reserved loan after the forget, read back**, with the same header. -/
theorem EnvWrite.forget_resLoan_back {root : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀' b₀ : Lifetime} {a' b : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hx : EnvRead Ω' ρ (.resLoan res ℓ' a₀' a' p c vis b₀ b f ts)) :
    ∃ ρ₀ c₀, ρ = π.underBot ρ₀ ∧ EnvRead Ω ρ₀ (.resLoan res ℓ' a₀' a' p c₀ vis b₀ b f ts) := by
  rcases EnvWrite.forget_read_back (.base hl hmr.toRead) hw hrel hx trivial
    with ⟨-, he⟩ | ⟨ρ₀, hρ, h | ⟨-, he⟩ | ⟨S, hπ, hne, old, hold, hwo⟩⟩
  · cases he
  · exact ⟨ρ₀, c, hρ, h⟩
  · cases he
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S =>
        obtain ⟨w, rfl⟩ := Write.resLoan_source_inv hwo
        exact ⟨ρ₀, w, hρ, hold⟩

/-- **A reserved loan of the source, read forward after the forget**, with the same header. -/
theorem EnvWrite.forget_resLoan_fwd {root : Value}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    {ρ₀ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀' b₀ : Lifetime} {a' b : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hx : EnvRead Ω ρ₀ (.resLoan res ℓ' a₀' a' p c vis b₀ b f ts)) :
    ∃ c', EnvRead Ω' (π.underBot ρ₀) (.resLoan res ℓ' a₀' a' p c' vis b₀ b f ts) := by
  rcases EnvWrite.forget_read_fwd (.base hl hmr.toRead) hw hrel hx trivial
    with h | ⟨-, he⟩ | ⟨S, hπ, hne, new, hnew, hwn⟩
  · exact ⟨c, h⟩
  · cases he
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S =>
        obtain ⟨w, rfl⟩ := Write.resLoan_target_inv hwn
        have hnp : ¬ π.IsPrefix ρ₀ := by
          rintro ⟨-, h⟩
          have := h.length_le
          rw [hπ] at this
          simp only [Path.append_projs, List.length_append, List.length_cons] at this
          omega
        rw [Path.underBot_of_not hnp]
        exact ⟨w, hnew⟩

/-- **Pinned links across the forget**: a pinned borrow and its loan are leaves, kept or moved one
    `⊥` deeper; the subtyping and typing facts weaken to the new context. -/
theorem EnvWrite.forget_pinnedLinks {root : Value} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx}
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    (hW : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hpl : Env.PinnedLinks D Δ Γ Ω) : Env.PinnedLinks D Δ Γ' Ω' := by
  intro π_b ℓ' α₀ β τ_p_0 τ_p τ_c v_c hx
  obtain ⟨ρ₀, -, hx₀⟩ := EnvWrite.forget_leaf_back hl hmr hw hrel hx rfl
  obtain ⟨π_l, vis, α_l, τ_f, τs, hl₀, hsub, hty⟩ := hpl ρ₀ ℓ' α₀ β τ_p_0 τ_p τ_c v_c hx₀
  exact ⟨π.underBot π_l, vis, α_l, τ_f, τs, EnvWrite.forget_leaf_fwd hl hmr hw hrel hl₀ rfl,
    hsub.mono hW, hty.mono hW⟩

/-- **The links of `Env.WellFormedAndLive` across the forget**, given the local well-formedness
    and the validity of the new bindings: loans, borrows and the other leaves are kept or moved
    one `⊥` deeper (`Path.underBot`, injective), the link facts weaken to the new context. -/
theorem Env.WellFormedAndLive.forget {root : Value} {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hl : Ω.lookup π.pos = some root) (hmr : MutRead root π.projs (.mutBorrow ℓ β₀ a τ_p₀ τ_p v₀))
    (hw : EnvWrite Ω π (.bot (some (.mutBorrow ℓ β₀ a τ_p₀ τ_p vN)) τ_b) Ω')
    (hrel : ∀ R x, x.NotStruct → (Read vN R x ↔ Read v₀ R x))
    (hW : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hbind : ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ (Env.hctx Γ' Ω') ∅)
    (hall : Env.AllValidLifetimes Γ' Ω') :
    Env.WellFormedAndLive D Δ Γ' Ω' := by
  have backLeaf {ρ : Path} {x : Value} (hs : x.mutableSpineHead = false)
      (hx : EnvRead Ω' ρ x) : ∃ ρ₀, ρ = π.underBot ρ₀ ∧ EnvRead Ω ρ₀ x :=
    EnvWrite.forget_leaf_back hl hmr hw hrel hx hs
  have fwdLeaf {ρ₀ : Path} {x : Value} (hs : x.mutableSpineHead = false)
      (hx : EnvRead Ω ρ₀ x) : EnvRead Ω' (π.underBot ρ₀) x :=
    EnvWrite.forget_leaf_fwd hl hmr hw hrel hx hs
  have backLoan {ρ : Path} {r : Value} {ℓ' : LoanId}
      (hx : EnvRead Ω' ρ r) (hid : r.loanId = some ℓ') :
      ∃ ρ₀ r₀, ρ = π.underBot ρ₀ ∧ EnvRead Ω ρ₀ r₀ ∧ r₀.loanId = some ℓ' := by
    rcases Value.loanId_eq_some_iff.mp hid with ⟨vis, a₀, a, f, fs, rfl⟩ |
      ⟨vis, A, a, f, fs, rfl⟩ | ⟨vis, a, c, rfl⟩ |
      ⟨res, a₀, a, p, c, vis, b₀, b, f, fs, rfl⟩ | ⟨vis, A, b₀, b, f, fs, c, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, c₀, hρ, hx₀⟩ := EnvWrite.forget_resLoan_back hl hmr hw hrel hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
  have backBorrow {ρ : Path} {r : Value} {ℓ' : LoanId}
      (hx : EnvRead Ω' ρ r) (hid : r.mutBorrowId = some ℓ') :
      ∃ ρ₀ r₀, ρ = π.underBot ρ₀ ∧ EnvRead Ω ρ₀ r₀ ∧ r₀.mutBorrowId = some ℓ' := by
    rcases Value.mutBorrowId_eq_some_iff.mp hid with ⟨a₀, a, p₀, p, c, rfl⟩ |
      ⟨A, b, p₀, p, c₀, c, v, rfl⟩ | ⟨res, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ |
      ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ | ⟨a₀, _, p₀, p, c, v, rfl⟩
    · obtain ⟨ρ₀, c₀, hρ, hx₀⟩ := EnvWrite.forget_mutBorrow_back hl hmr hw hrel hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
    · obtain ⟨ρ₀, hρ, hx₀⟩ := backLeaf rfl hx
      exact ⟨ρ₀, _, hρ, hx₀, rfl⟩
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hty
    bindingsWf := hbind
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := ?_
    crbToCrlH := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_
    allLive := hall }
  · intro π_l vis ℓ' a₀ a f fs hx
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨π_b, b₀, b, p₀, p, c, hb, hrel'⟩ := hwf.mlToMbH hx₀
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨c', hb'⟩ := EnvWrite.forget_mutBorrow_fwd hl hmr hw hrel hb
      exact ⟨_, b₀, b, p₀, p, c', .inl hb', ⟨hrel'.1, hrel'.2.mono hW⟩⟩
    · exact ⟨_, b₀, b, p₀, p, c, .inr ⟨τ_c, fwdLeaf rfl hb⟩, ⟨hrel'.1, hrel'.2.mono hW⟩⟩
  · intro π_b ℓ' a₀ a p₀ p c hx
    obtain ⟨ρ₀, c₀, -, hx₀⟩ := EnvWrite.forget_mutBorrow_back hl hmr hw hrel hx
    obtain ⟨π_l, vis, b₀, b, f, fs, hl', hrel'⟩ := hwf.mbToMlH hx₀
    exact ⟨_, vis, b₀, b, f, fs, fwdLeaf rfl hl', ⟨hrel'.1, hrel'.2.mono hW⟩⟩
  · intro π_l vis ℓ' A a f fs hx
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨π_b, b, p₀, p, c₀, c, v, hb, hty'⟩ := hwf.cmlToCmbH hx₀
    exact ⟨_, b, p₀, p, c₀, c, v, fwdLeaf rfl hb, hty'.mono hW⟩
  · intro π_b ℓ' A b p₀ p c₀ c v hx
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨π_l, vis, a, f, fs, hl', hty'⟩ := hwf.cmbToCmlH hx₀
    exact ⟨_, vis, a, f, fs, fwdLeaf rfl hl', hty'.mono hW⟩
  · intro π_l res vis ℓ' a₀ b₀ b a p f fs c hx
    obtain ⟨ρ₀, c₀, -, hx₀⟩ := EnvWrite.forget_resLoan_back hl hmr hw hrel hx
    obtain ⟨π_b, res', a', b', p', f₀', f', fs', hb, hp, hf⟩ := hwf.rlToRbH hx₀
    exact ⟨_, res', a', b', p', f₀', f', fs', fwdLeaf rfl hb, hp.mono hW, hf.mono hW⟩
  · intro π_b res ℓ' a₀ a b₀ b p f₀ f fs hx
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨π_l, res', vis, a', b', p', f', fs', c, hl', hp, hf⟩ := hwf.rbToRlH hx₀
    obtain ⟨c', hl''⟩ := EnvWrite.forget_resLoan_fwd hl hmr hw hrel hl'
    exact ⟨_, res', vis, a', b', p', f', fs', c', hl'', hp.mono hW, hf.mono hW⟩
  · intro π_l vis ℓ' A b₀ b f fs c hx
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨π_b, b', f₀', f', p, fs', hb, hty', hf⟩ := hwf.crlToCrbH hx₀
    exact ⟨_, b', f₀', f', p, fs', fwdLeaf rfl hb, hty'.mono hW, hf.mono hW⟩
  · intro π_b ℓ' A b₀ b f₀ f p fs hx
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨π_l, vis, b', f', fs', c, hl', hty', hf⟩ := hwf.crbToCrlH hx₀
    exact ⟨_, vis, b', f', fs', c, fwdLeaf rfl hl', hty'.mono hW, hf.mono hW⟩
  · intro ρ ρ' ℓ' v v' hx hx' hi hi'
    obtain ⟨ρ₀, v₀', hρ, hx₀, hi₀⟩ := backLoan hx hi
    obtain ⟨ρ₁, v₁, hρ', hx₁, hi₁⟩ := backLoan hx' hi'
    rw [hρ, hρ', hwf.loanUnique hx₀ hx₁ hi₀ hi₁]
  · intro ρ ρ' ℓ' v v' hx hx' hi hi'
    obtain ⟨ρ₀, v₀', hρ, hx₀, hi₀⟩ := backBorrow hx hi
    obtain ⟨ρ₁, v₁, hρ', hx₁, hi₁⟩ := backBorrow hx' hi'
    rw [hρ, hρ', hwf.borrowUnique hx₀ hx₁ hi₀ hi₁]
  · intro π_b ℓ' a₀ τ₀ a τ hx
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨π_l, vis, β, v_l, hl', hle, hsub⟩ := hwf.sbToSlH hx₀
    exact ⟨_, vis, β, v_l, fwdLeaf rfl hl', hW.lftLe hle, hsub.mono hW⟩
  · intro ρ ρ' t lit lit' vis vis' hx hx'
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨ρ₁, -, hx₁⟩ := backLeaf rfl hx'
    exact hwf.symbolicAgreement hx₀ hx₁
  · intro ρ ρ' t lit vis bit v τ₀ τ hx hx'
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨ρ₁, -, hx₁⟩ := backLeaf rfl hx'
    exact hwf.symbolicConditionalAgreement hx₀ hx₁
  · intro ρ ρ' t bit bit' v v' τ₀ τ τ₀' τ' hx hx'
    obtain ⟨ρ₀, -, hx₀⟩ := backLeaf rfl hx
    obtain ⟨ρ₁, -, hx₁⟩ := backLeaf rfl hx'
    exact hwf.conditionalAgreement hx₀ hx₁

end ForgetReads

end BorrowCheck.LLBCA

end
