module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeMetadata
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.EnlargeRead
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.EnlargeCyclicSets

@[expose] public section

/-! # Weak well-formedness across `ReorgEnd-EnlargeCyclicSet`

The step rewrites the stored set of both halves of one cyclic pair. Every
observation `WeakHeads` makes of the environment is unchanged, except that the
heads of the rewritten pair now carry the larger set. -/

namespace BorrowCheck.LLBCA

namespace WeakHeads

/-- Replace the stored set of the head of kind `k` and identifier `ℓ`. -/
def setAt (k : Nat) (ℓ : LoanId) (A' : BC.LftSet)
    (h : Option (Nat × LoanId × BC.Shape × BC.LftSet)) :
    Option (Nat × LoanId × BC.Shape × BC.LftSet) :=
  h.map fun x => if x.1 = k ∧ x.2.1 = ℓ then (x.1, x.2.1, x.2.2.1, A') else x

theorem setAt_some (k : Nat) (ℓ : LoanId) (A' : BC.LftSet) (k' : Nat) (ℓ' : LoanId)
    (s : BC.Shape) (A : BC.LftSet) :
    setAt k ℓ A' (some (k', ℓ', s, A)) =
      some (k', ℓ', s, if k' = k ∧ ℓ' = ℓ then A' else A) := by
  by_cases h : k' = k ∧ ℓ' = ℓ
  · simp only [setAt, Option.map_some, h, and_self, if_true]
  · simp only [setAt, Option.map_some, h, if_false]

theorem setAt_eq_some {k : Nat} {ℓ : LoanId} {A' : BC.LftSet}
    {h : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    {k' : Nat} {ℓ' : LoanId} {s : BC.Shape} {A : BC.LftSet}
    (he : setAt k ℓ A' h = some (k', ℓ', s, A)) :
    ∃ A₀, h = some (k', ℓ', s, A₀) ∧ A = if k' = k ∧ ℓ' = ℓ then A' else A₀ := by
  cases h with
  | none => simp [setAt] at he
  | some x =>
      obtain ⟨k₀, ℓ₀, s₀, A₀⟩ := x
      rw [setAt_some] at he
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨A₀, rfl, rfl⟩

theorem setAt_idem (k : Nat) (ℓ : LoanId) (A' : BC.LftSet)
    (h : Option (Nat × LoanId × BC.Shape × BC.LftSet)) :
    setAt k ℓ A' (setAt k ℓ A' h) = setAt k ℓ A' h := by
  cases h with
  | none => rfl
  | some x =>
      obtain ⟨k₀, ℓ₀, s₀, A₀⟩ := x
      rw [setAt_some, setAt_some]
      by_cases hc : k₀ = k ∧ ℓ₀ = ℓ
      · simp only [hc, and_self, if_true]
      · simp only [hc, if_false]

theorem setAt_id (k : Nat) (ℓ : LoanId) (A' : BC.LftSet)
    (h : Option (Nat × LoanId × BC.Shape × BC.LftSet)) :
    (setAt k ℓ A' h).map (fun p => p.2.1) = h.map (fun p => p.2.1) := by
  cases h with
  | none => rfl
  | some x =>
      obtain ⟨k₀, ℓ₀, s₀, A₀⟩ := x
      rw [setAt_some]
      rfl

/-- A head whose kind or identifier differs from the rewritten one is fixed. -/
theorem setAt_fix {k : Nat} {ℓ : LoanId} {A' : BC.LftSet}
    {h : Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (hne : ∀ s A, h ≠ some (k, ℓ, s, A)) : setAt k ℓ A' h = h := by
  cases h with
  | none => rfl
  | some x =>
      obtain ⟨k₀, ℓ₀, s₀, A₀⟩ := x
      rw [setAt_some]
      by_cases hc : k₀ = k ∧ ℓ₀ = ℓ
      · obtain ⟨rfl, rfl⟩ := hc
        exact (hne s₀ A₀ rfl).elim
      · simp only [hc, if_false]

end WeakHeads

private theorem disjoint_ne {p q : Path} (h : Path.Disjoint p q) : q ≠ p := by
  rintro rfl
  exact h.1 ⟨rfl, List.prefix_refl _⟩

private theorem append_ne_self {π : Path} {S : PathElems} (hS : S ≠ []) : π ++ S ≠ π := by
  intro he
  have hp : π.projs ++ S = π.projs := congrArg Path.projs he
  exact hS (by simpa using hp)

/-- Reads after a child-preserving write, related to reads before it through
    maps on the heads that fix every node except the written one. -/
theorem EnvWrite.read_heads_map_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Path} {old new : Value}
    {fL fB : Option (Nat × LoanId × BC.Shape × BC.LftSet) →
      Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ)
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hc : BC.Compat D old.toBC new.toBC)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hnew : WeakHeads.loan new = fL (WeakHeads.loan old) ∧
      WeakHeads.borrow new = fB (WeakHeads.borrow old))
    (hfix : ∀ {π v}, EnvRead Ω π v → π ≠ p →
      fL (WeakHeads.loan v) = WeakHeads.loan v ∧
        fB (WeakHeads.borrow v) = WeakHeads.borrow v)
    {π : Path} {w : Value} (hv : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧
      WeakHeads.loan w = fL (WeakHeads.loan v) ∧
        WeakHeads.borrow w = fB (WeakHeads.borrow v) := by
  rcases hw.read_cases hv with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew'⟩ |
    ⟨S, hp, hS, u, hu, hwrite⟩
  · have hf := hfix hold (disjoint_ne hdisj)
    exact ⟨w, hold, hf.1.symm, hf.2.symm⟩
  · cases S with
    | nil =>
        have he := hnew'.det (.base rfl rfl)
        subst w
        exact ⟨old, hr.append (.base rfl rfl), hnew⟩
    | cons e S =>
        obtain ⟨child, he, hchild⟩ := Read.cons_iff.mp hnew'
        have hold : Read old (e :: S) w :=
          Read.cons_iff.mpr ⟨child, (hchildren e).trans he, hchild⟩
        have hf := hfix (hr.append hold) (append_ne_self (by simp))
        exact ⟨w, hr.append hold, hf.1.symm, hf.2.symm⟩
  · have hr' : EnvRead Ω (π ++ S) old := hp ▸ hr
    obtain ⟨u₀, hu₀, hread⟩ := hr'.split
    have he := hu₀.det hu
    subst u₀
    have hh := hwrite.weak_heads_ancestor hD hΔ hread hS (hu.weak_value hb) hc
    have hf := hfix hu (fun he => append_ne_self hS (he ▸ hp).symm)
    exact ⟨u, hu, hh.1.symm.trans hf.1.symm, hh.2.symm.trans hf.2.symm⟩

/-- The forward direction of `EnvWrite.read_heads_map_back`. -/
theorem EnvWrite.read_heads_map_fwd
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Path} {old new : Value}
    {fL fB : Option (Nat × LoanId × BC.Shape × BC.LftSet) →
      Option (Nat × LoanId × BC.Shape × BC.LftSet)}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ)
    (hb' : ∀ q ∈ Ω'.bindings, q.2.WeakWellFormed D Δ)
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hc : BC.Compat D old.toBC new.toBC)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hnew : WeakHeads.loan new = fL (WeakHeads.loan old) ∧
      WeakHeads.borrow new = fB (WeakHeads.borrow old))
    (hfix : ∀ {π v}, EnvRead Ω π v → π ≠ p →
      fL (WeakHeads.loan v) = WeakHeads.loan v ∧
        fB (WeakHeads.borrow v) = WeakHeads.borrow v)
    {π : Path} {v : Value} (hv : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧
      WeakHeads.loan w = fL (WeakHeads.loan v) ∧
        WeakHeads.borrow w = fB (WeakHeads.borrow v) := by
  rcases (hw.reverse hr).read_cases hv with ⟨hdisj, hnewr⟩ | ⟨S, rfl, hold⟩ |
    ⟨S, hp, hS, u, hu, hwrite⟩
  · have hf := hfix hv (disjoint_ne hdisj)
    exact ⟨v, hnewr, hf.1.symm, hf.2.symm⟩
  · cases S with
    | nil =>
        have he := hold.det (.base rfl rfl)
        subst v
        exact ⟨new, hw.readback.append (.base rfl rfl), hnew⟩
    | cons e S =>
        obtain ⟨child, he, hchild⟩ := Read.cons_iff.mp hold
        have hnew' : Read new (e :: S) v :=
          Read.cons_iff.mpr ⟨child, (hchildren e).symm.trans he, hchild⟩
        have hf := hfix hv (append_ne_self (by simp))
        exact ⟨v, hw.readback.append hnew', hf.1.symm, hf.2.symm⟩
  · have hr' : EnvRead Ω' (π ++ S) new := hp ▸ hw.readback
    obtain ⟨u₀, hu₀, hread⟩ := hr'.split
    have he := hu₀.det hu
    subst u₀
    have hh := hwrite.weak_heads_ancestor hD hΔ hread hS (hu.weak_value hb') hc.symm
    have hf := hfix hv (fun he => append_ne_self hS (he ▸ hp).symm)
    exact ⟨u, hu, hh.1.trans hf.1.symm, hh.2.trans hf.2.symm⟩

/-- Weak well-formedness transports along a relation of reads under which the
    heads agree up to rewriting the stored set of one loan identifier, provided
    the rewritten loan and borrow kinds belong to the same pair family. -/
theorem Env.WeakWellFormed.heads_transport_setAt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {kL kB : Nat} {ℓ : LoanId} {Α_c A' : BC.LftSet}
    (hc₁ : ∀ ℓ' : LoanId, (1 = kL ∧ ℓ' = ℓ) ↔ (1 = kB ∧ ℓ' = ℓ))
    (hc₄ : ∀ ℓ' : LoanId, (4 = kL ∧ ℓ' = ℓ) ↔ (3 = kB ∧ ℓ' = ℓ))
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hsetL : ∀ {π v s A}, EnvRead Ω π v →
      WeakHeads.loan v = some (kL, ℓ, s, A) → A = Α_c)
    (hsetB : ∀ {π v s A}, EnvRead Ω π v →
      WeakHeads.borrow v = some (kB, ℓ, s, A) → A = Α_c)
    (hb : ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ)
    (hforward : ∀ {π v}, EnvRead Ω π v → ∃ w, EnvRead Ω' π w ∧
      WeakHeads.loan w = WeakHeads.setAt kL ℓ A' (WeakHeads.loan v) ∧
      WeakHeads.borrow w = WeakHeads.setAt kB ℓ A' (WeakHeads.borrow v))
    (hback : ∀ {π w}, EnvRead Ω' π w → ∃ v, EnvRead Ω π v ∧
      WeakHeads.loan w = WeakHeads.setAt kL ℓ A' (WeakHeads.loan v) ∧
      WeakHeads.borrow w = WeakHeads.setAt kB ℓ A' (WeakHeads.borrow v))
    (hsa : ∀ {π w}, EnvRead Ω' π w → w.StrongAdtHere D) :
    Ω'.WeakWellFormed D Δ Γ := by
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, hsa, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' ℓ' v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, he₀, -⟩ := hback hr
    obtain ⟨v₁, h₁, he₁, -⟩ := hback hr'
    apply hs.loanUnique h₀ h₁
    · rw [WeakHeads.loan_id, ← WeakHeads.setAt_id kL ℓ A', ← he₀, ← WeakHeads.loan_id]
      exact hid
    · rw [WeakHeads.loan_id, ← WeakHeads.setAt_id kL ℓ A', ← he₁, ← WeakHeads.loan_id]
      exact hid'
  · intro π π' ℓ' v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, -, he₀⟩ := hback hr
    obtain ⟨v₁, h₁, -, he₁⟩ := hback hr'
    apply hs.borrowUnique h₀ h₁
    · rw [WeakHeads.borrow_id, ← WeakHeads.setAt_id kB ℓ A', ← he₀,
        ← WeakHeads.borrow_id]
      exact hid
    · rw [WeakHeads.borrow_id, ← WeakHeads.setAt_id kB ℓ A', ← he₁,
        ← WeakHeads.borrow_id]
      exact hid'
  · intro π vis ℓ' α₀ α tf ts hr
    obtain ⟨v₀, h₀, he₀, -⟩ := hback hr
    obtain ⟨A₀, hl₀, -⟩ := WeakHeads.setAt_eq_some he₀.symm
    obtain ⟨vis₀, γ₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.mutLoan hl₀
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hbr, hc⟩ := hs.mlToMb h₀
    obtain ⟨v', hbr', -, hb'⟩ := hforward hbr
    obtain ⟨δ₀, δ, tp₀', tp', vc', rfl, hp⟩ :=
      WeakHeads.mutBorrow (hb'.trans (WeakHeads.setAt_some _ _ _ _ _ _ _))
    exact ⟨π_b, δ₀, δ, tp₀', tp', vc', hbr',
      BC.Compat.ofShapeRec (hr.weak_value hb).1.toL (hbr'.weak_value hb).2.2.1.toL
        (hr.weak_value hb).1.closed (hbr'.weak_value hb).2.2.1.closed
        (hf.symm.trans (hc.toShape.trans hp.symm))⟩
  · intro π ℓ' β₀ β pin tp vc hr
    obtain ⟨v₀, h₀, -, hb₀⟩ := hback hr
    obtain ⟨A₀, hm₀, -⟩ := WeakHeads.setAt_eq_some hb₀.symm
    obtain ⟨γ₀, γ, pin₀, tp₀, vc₀, rfl, hp⟩ := WeakHeads.mutBorrow hm₀
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl h₀
    obtain ⟨v', hl', hloan, -⟩ := hforward hl
    obtain ⟨vis', δ₀, δ, tf', ts', rfl, hf⟩ :=
      WeakHeads.mutLoan (hloan.trans (WeakHeads.setAt_some _ _ _ _ _ _ _))
    exact ⟨π_l, vis', δ₀, δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hl'.weak_value hb).1.toL (hr.weak_value hb).2.2.1.toL
        (hl'.weak_value hb).1.closed (hr.weak_value hb).2.2.1.closed
        (hf.trans (hc.toShape.trans hp))⟩
  · intro π vis ℓ' A α tf ts hr
    obtain ⟨v₀, h₀, he₀, -⟩ := hback hr
    obtain ⟨A₀, hl₀, rfl⟩ := WeakHeads.setAt_eq_some he₀.symm
    obtain ⟨vis₀, γ, tf₀, ts₀, rfl, hf⟩ := WeakHeads.cyclicLoan hl₀
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hbr, hc⟩ := hs.cmlToCmb h₀
    obtain ⟨v', hbr', -, hb'⟩ := hforward hbr
    have hb'' := hb'.trans (WeakHeads.setAt_some _ _ _ _ _ _ _)
    rw [← if_congr (hc₁ ℓ') rfl rfl] at hb''
    obtain ⟨δ, tp'₀, tp', tc'₀, tc', vc', rfl, hp⟩ := WeakHeads.cyclicBorrow hb''
    exact ⟨π_b, δ, tp'₀, tp', tc'₀, tc', vc', hbr',
      BC.Compat.ofShapeRec (hbr'.weak_value hb).2.2.1.toBC ((hr.weak_value hb).1).toL
        (hbr'.weak_value hb).2.2.1.toBC_closed ((hr.weak_value hb).1).closed
        (hp.trans (hc.toShape.trans hf))⟩
  · intro π ℓ' A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, -, hb₀⟩ := hback hr
    obtain ⟨A₀, hm₀, rfl⟩ := WeakHeads.setAt_eq_some hb₀.symm
    obtain ⟨γ, sp₀, sp, sc₀, sc, vc₀, rfl, hp⟩ := WeakHeads.cyclicBorrow hm₀
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := hs.cmbToCml h₀
    obtain ⟨v', hl', hloan, -⟩ := hforward hl
    have hl'' := hloan.trans (WeakHeads.setAt_some _ _ _ _ _ _ _)
    rw [if_congr (hc₁ ℓ') rfl rfl] at hl''
    obtain ⟨vis', δ, tf', ts', rfl, hf⟩ := WeakHeads.cyclicLoan hl''
    exact ⟨π_l, vis', δ, tf', ts', hl',
      BC.Compat.ofShapeRec (hr.weak_value hb).2.2.1.toBC ((hl'.weak_value hb).1).toL
        (hr.weak_value hb).2.2.1.toBC_closed ((hl'.weak_value hb).1).closed
        (hp.symm.trans (hc.toShape.trans hf.symm))⟩
  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, -⟩ := hback hl
    obtain ⟨vr, hr₀, -, hm_r⟩ := hback hr
    obtain ⟨Al, hl₁, -⟩ := WeakHeads.setAt_eq_some he_l.symm
    obtain ⟨Ar, hr₁, -⟩ := WeakHeads.setAt_eq_some hm_r.symm
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.reserved_heads hl₀ hr₀ hl₁ hr₁ hwl.2.2.2.2.1 hwr.1 hwr.2.2.1
  · intro π_l π_b vis ℓ' A β_l₀ β_b₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b vc hl hr
    obtain ⟨vl, hl₀, he_l, -⟩ := hback hl
    obtain ⟨vr, hr₀, -, hm_r⟩ := hback hr
    obtain ⟨Al, hl₁, hAl⟩ := WeakHeads.setAt_eq_some he_l.symm
    obtain ⟨Ar, hr₁, hAr⟩ := WeakHeads.setAt_eq_some hm_r.symm
    have hA : Al = Ar := by
      by_cases hcond : 4 = kL ∧ ℓ' = ℓ
      · have h3 := (hc₄ ℓ').mp hcond
        obtain ⟨rfl, rfl⟩ := hcond
        obtain ⟨rfl, -⟩ := h3
        exact (hsetL hl₀ hl₁).trans (hsetB hr₀ hr₁).symm
      · have h3 : ¬ (3 = kB ∧ ℓ' = ℓ) := fun h => hcond ((hc₄ ℓ').mpr h)
        rw [if_neg hcond] at hAl
        rw [if_neg h3] at hAr
        exact hAl.symm.trans hAr
    subst hA
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.cyclic_reserved_heads hl₀ hr₀ hl₁ hr₁ hwl.2.1 hwr.1 hwr.2.1

private theorem enlarge_children_mut {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value} :
    ∀ e, (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).childAt e =
      (Value.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c).childAt e :=
  PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl

private theorem enlarge_children_res {vis : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value} :
    ∀ e, (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c).childAt e =
      (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).childAt e :=
  PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl

private theorem leaf_children {v w : Value} (hv : ∀ e, v.childAt e = none)
    (hw : ∀ e, w.childAt e = none) : ∀ e, v.childAt e = w.childAt e :=
  fun e => (hv e).trans (hw e).symm

/-! ### Closed cycles

The cyclic heads (`Value.cycleHead`) of the reads before and after an enlarge
write agree up to rewriting the stored set of the enlarged pair, which is
enough to transport `Env.ClosedCycles`. -/

/-- Rewrites the stored set of the cyclic head of kind `k` and identifier `ℓ`. -/
def cycleSetAt (k : Nat) (ℓ : LoanId) (A' : BC.LftSet) :
    Option (Nat × LoanId × Option Lifetime × BC.LftSet) →
      Option (Nat × LoanId × Option Lifetime × BC.LftSet) :=
  Option.map fun p => if p.1 = k ∧ p.2.1 = ℓ then (p.1, p.2.1, p.2.2.1, A') else p

theorem cycleSetAt_some (k : Nat) (ℓ : LoanId) (A' : BC.LftSet) (k' : Nat) (ℓ' : LoanId)
    (o : Option Lifetime) (A : BC.LftSet) :
    cycleSetAt k ℓ A' (some (k', ℓ', o, A)) =
      some (k', ℓ', o, if k' = k ∧ ℓ' = ℓ then A' else A) := by
  by_cases hc : k' = k ∧ ℓ' = ℓ
  · simp only [cycleSetAt, Option.map_some, hc, and_self, if_true]
  · simp only [cycleSetAt, Option.map_some, hc, if_false]

theorem EnvWrite.read_cycleHead_map_back {Ω Ω' : Env} {p : Path} {old new : Value}
    {f : Option (Nat × LoanId × Option Lifetime × BC.LftSet) →
      Option (Nat × LoanId × Option Lifetime × BC.LftSet)}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hnew : new.cycleHead = f old.cycleHead)
    (hfix : ∀ {π v}, EnvRead Ω π v → π ≠ p → f v.cycleHead = v.cycleHead)
    {π : Path} {w : Value} (hv : EnvRead Ω' π w) :
    ∃ v, EnvRead Ω π v ∧ w.cycleHead = f v.cycleHead := by
  rcases hw.read_cases hv with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew'⟩ |
    ⟨S, hp, hS, u, hu, hwrite⟩
  · exact ⟨w, hold, (hfix hold (disjoint_ne hdisj)).symm⟩
  · cases S with
    | nil =>
        have he := hnew'.det (.base rfl rfl)
        subst w
        exact ⟨old, hr.append (.base rfl rfl), hnew⟩
    | cons e S =>
        obtain ⟨child, he, hchild⟩ := Read.cons_iff.mp hnew'
        have hold : Read old (e :: S) w :=
          Read.cons_iff.mpr ⟨child, (hchildren e).trans he, hchild⟩
        exact ⟨w, hr.append hold, (hfix (hr.append hold) (append_ne_self (by simp))).symm⟩
  · have hf := hfix hu (fun he => append_ne_self hS (he ▸ hp).symm)
    exact ⟨u, hu, (hwrite.cycleHead_eq hS).symm.trans hf.symm⟩

theorem EnvWrite.read_cycleHead_map_fwd {Ω Ω' : Env} {p : Path} {old new : Value}
    {f : Option (Nat × LoanId × Option Lifetime × BC.LftSet) →
      Option (Nat × LoanId × Option Lifetime × BC.LftSet)}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hnew : new.cycleHead = f old.cycleHead)
    (hfix : ∀ {π v}, EnvRead Ω π v → π ≠ p → f v.cycleHead = v.cycleHead)
    {π : Path} {v : Value} (hv : EnvRead Ω π v) :
    ∃ w, EnvRead Ω' π w ∧ w.cycleHead = f v.cycleHead := by
  rcases (hw.reverse hr).read_cases hv with ⟨hdisj, hnewr⟩ | ⟨S, rfl, hold⟩ |
    ⟨S, hp, hS, u, hu, hwrite⟩
  · exact ⟨v, hnewr, (hfix hv (disjoint_ne hdisj)).symm⟩
  · cases S with
    | nil =>
        have he := hold.det (.base rfl rfl)
        subst v
        exact ⟨new, hw.readback.append (.base rfl rfl), hnew⟩
    | cons e S =>
        obtain ⟨child, he, hchild⟩ := Read.cons_iff.mp hold
        have hnew' : Read new (e :: S) v :=
          Read.cons_iff.mpr ⟨child, (hchildren e).symm.trans he, hchild⟩
        exact ⟨v, hw.readback.append hnew', (hfix hv (append_ne_self (by simp))).symm⟩
  · have hf := hfix hv (fun he => append_ne_self hS (he ▸ hp).symm)
    exact ⟨u, hu, (hwrite.cycleHead_eq hS).trans hf.symm⟩

/-- Closed cycles transport along a relation of reads under which the cyclic
    heads agree up to a map that rewrites the stored sets uniformly within each
    pair family (`k / 2`). -/
theorem Env.ClosedCycles.cycleHead_transport {Ω Ω' : Env}
    {g : Option (Nat × LoanId × Option Lifetime × BC.LftSet) →
      Option (Nat × LoanId × Option Lifetime × BC.LftSet)}
    {F : Nat → LoanId → BC.LftSet → BC.LftSet}
    (hg : ∀ k ℓ o A, g (some (k, ℓ, o, A)) = some (k, ℓ, o, F (k / 2) ℓ A))
    (hg₀ : g none = none) (hc : Ω.ClosedCycles)
    (hfwd : ∀ {π v}, EnvRead Ω π v → ∃ w, EnvRead Ω' π w ∧ w.cycleHead = g v.cycleHead)
    (hback : ∀ {π w}, EnvRead Ω' π w →
      ∃ v, EnvRead Ω π v ∧ w.cycleHead = g v.cycleHead) :
    Ω'.ClosedCycles := by
  have hinv : ∀ {h k ℓ o A}, some (k, ℓ, o, A) = g h →
      ∃ B, h = some (k, ℓ, o, B) ∧ A = F (k / 2) ℓ B := by
    intro h k ℓ o A he
    cases h with
    | none => rw [hg₀] at he; cases he
    | some q =>
        obtain ⟨k', ℓ', o', B⟩ := q
        rw [hg] at he
        cases he
        exact ⟨B, rfl, rfl⟩
  constructor
  · intro π_l vis ℓ A α τ_f τs hx
    obtain ⟨y, hy, hhy⟩ := hback hx
    obtain ⟨B, hyB, rfl⟩ := hinv hhy
    obtain ⟨vis', α', f', ts', rfl⟩ := Value.cycleHead_cml hyB
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := hc.1 hy
    obtain ⟨z, hz, hhz⟩ := hfwd hb
    rw [show (Value.cyclicMutBorrow ℓ B β τ_p_0 τ_p τ_c_0 τ_c v_c).cycleHead =
      some (1, ℓ, none, B) from rfl, hg] at hhz
    obtain ⟨β', p'₀, p', c'₀, c', v', rfl⟩ := Value.cycleHead_cmb hhz
    exact ⟨π_b, β', p'₀, p', c'₀, c', v', hz, hpre⟩
  · intro π_b ℓ A β₀ β_b τ_b_0 τ_b τ_p τs hx
    obtain ⟨y, hy, hhy⟩ := hback hx
    obtain ⟨B, hyB, rfl⟩ := hinv hhy
    obtain ⟨β', f₀', f', p', ts', rfl⟩ := Value.cycleHead_crb hyB
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hpre⟩ := hc.2 hy
    obtain ⟨z, hz, hhz⟩ := hfwd hl
    rw [show (Value.cyclicResLoan vis ℓ B β₀ β τ_f τs' v_c).cycleHead =
      some (3, ℓ, some β₀, B) from rfl, hg] at hhz
    obtain ⟨vis'', β'', f'', ts'', v'', rfl⟩ := Value.cycleHead_crl hhz
    exact ⟨π_l, vis'', β'', f'', ts'', v'', hz, hpre⟩

theorem cycleSetAt_fix {k : Nat} {ℓ : LoanId} {A' : BC.LftSet}
    {h : Option (Nat × LoanId × Option Lifetime × BC.LftSet)}
    (hne : ∀ o A, h ≠ some (k, ℓ, o, A)) : cycleSetAt k ℓ A' h = h := by
  cases h with
  | none => rfl
  | some q =>
      obtain ⟨k', ℓ', o, A⟩ := q
      rw [cycleSetAt_some]
      by_cases hc : k' = k ∧ ℓ' = ℓ
      · obtain ⟨rfl, rfl⟩ := hc
        exact (hne o A rfl).elim
      · simp only [hc, if_false]

theorem cycleSetAt_inv {k : Nat} {ℓ : LoanId} {A' : BC.LftSet}
    {h : Option (Nat × LoanId × Option Lifetime × BC.LftSet)}
    {k' : Nat} {ℓ' : LoanId} {o : Option Lifetime} {A : BC.LftSet}
    (he : cycleSetAt k ℓ A' h = some (k', ℓ', o, A)) : ∃ B, h = some (k', ℓ', o, B) := by
  cases h with
  | none => cases he
  | some q =>
      obtain ⟨k'', ℓ'', o', B⟩ := q
      rw [cycleSetAt_some] at he
      cases he
      exact ⟨B, rfl⟩

theorem Value.cycleHead_loanId {v : Value} {k : Nat} {ℓ : LoanId} {o : Option Lifetime}
    {A : BC.LftSet} (h : v.cycleHead = some (k, ℓ, o, A)) (hk : k = 0 ∨ k = 3) :
    v.loanId = some ℓ := by
  unfold Value.cycleHead at h
  split at h
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    rfl
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    omega
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    omega
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    rfl
  next => cases h

theorem Value.cycleHead_borrowId {v : Value} {k : Nat} {ℓ : LoanId} {o : Option Lifetime}
    {A : BC.LftSet} (h : v.cycleHead = some (k, ℓ, o, A)) (hk : k = 1 ∨ k = 2) :
    v.mutBorrowId = some ℓ := by
  unfold Value.cycleHead at h
  split at h
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    omega
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    rfl
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    rfl
  next =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    omega
  next => cases h

/-- A write that keeps the children and the cyclic head of the written node preserves
    closed cycles. -/
theorem Env.ClosedCycles.write_sameHead {Ω Ω' : Env} {p : Path} {old new : Value}
    (hc : Ω.ClosedCycles) (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω p old)
    (hchildren : ∀ e, old.childAt e = new.childAt e)
    (hhead : new.cycleHead = old.cycleHead) : Ω'.ClosedCycles :=
  hc.cycleHead_transport (g := id) (F := fun _ _ B => B) (fun _ _ _ _ => rfl) rfl
    (fun hv => hw.read_cycleHead_map_fwd (f := id) hr hchildren hhead (fun _ _ => rfl) hv)
    (fun hv => hw.read_cycleHead_map_back (f := id) hr hchildren hhead (fun _ _ => rfl) hv)

/-- `Reorg-EnlargeCyclicSet-Mutable` preserves closed cycles. -/
theorem Env.ClosedCycles.enlargeMut {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hc : Ω.ClosedCycles) (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω') :
    Ω'.ClosedCycles := by
  have hl₁ := hwb.enlargeMut_loan_read hb hl
  have hnew₁ : (Value.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c).cycleHead =
      cycleSetAt 1 ℓ Α'_c (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).cycleHead := by
    simp [Value.cycleHead, cycleSetAt_some]
  have hfix₁ : ∀ {π v}, EnvRead Ω π v → π ≠ π_b →
      cycleSetAt 1 ℓ Α'_c v.cycleHead = v.cycleHead := by
    intro π v hv hne
    refine cycleSetAt_fix fun o A he => hne ?_
    exact hs.borrowUnique hb hv rfl (Value.cycleHead_borrowId he (.inl rfl))
  have back₁ := fun {π w} (h : EnvRead Ω₁ π w) =>
    hwb.read_cycleHead_map_back hb enlarge_children_mut hnew₁ hfix₁ h
  have fwd₁ := fun {π v} (h : EnvRead Ω π v) =>
    hwb.read_cycleHead_map_fwd hb enlarge_children_mut hnew₁ hfix₁ h
  have hfix₂ : ∀ {π v}, EnvRead Ω₁ π v → π ≠ π_l →
      cycleSetAt 0 ℓ Α'_c v.cycleHead = v.cycleHead := by
    intro π v hv hne
    refine cycleSetAt_fix fun o A he => hne ?_
    obtain ⟨v₀, h₀, he₀⟩ := back₁ hv
    rw [he] at he₀
    obtain ⟨B, hB⟩ := cycleSetAt_inv he₀.symm
    exact hs.loanUnique hl h₀ rfl (Value.cycleHead_loanId hB (.inl rfl))
  have hnew₂ : (Value.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s).cycleHead =
      cycleSetAt 0 ℓ Α'_c (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_s).cycleHead := by
    simp [Value.cycleHead, cycleSetAt_some]
  have back₂ := fun {π w} (h : EnvRead Ω' π w) =>
    hwl.read_cycleHead_map_back hl₁ (leaf_children
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) hnew₂ hfix₂ h
  have fwd₂ := fun {π v} (h : EnvRead Ω₁ π v) =>
    hwl.read_cycleHead_map_fwd hl₁ (leaf_children
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) hnew₂ hfix₂ h
  refine hc.cycleHead_transport
    (g := fun h => cycleSetAt 0 ℓ Α'_c (cycleSetAt 1 ℓ Α'_c h))
    (F := fun f ℓ' B => if f = 0 ∧ ℓ' = ℓ then Α'_c else B) ?_ rfl ?_ ?_
  · intro k ℓ' o B
    simp only [cycleSetAt_some, Option.some.injEq, Prod.mk.injEq, true_and]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      rcases k with _ | _ | k
      · simp
      · simp
      · simp
    · simp [hℓ]
  · intro π v hv
    obtain ⟨v₁, h₁, e₁⟩ := fwd₁ hv
    obtain ⟨w, h', e₂⟩ := fwd₂ h₁
    exact ⟨w, h', e₂.trans (congrArg _ e₁)⟩
  · intro π w hw
    obtain ⟨v₁, h₁, e₂⟩ := back₂ hw
    obtain ⟨v, h, e₁⟩ := back₁ h₁
    exact ⟨v, h, e₂.trans (congrArg _ e₁)⟩

/-- `Reorg-EnlargeCyclicSet-Reserved` preserves closed cycles. -/
theorem Env.ClosedCycles.enlargeRes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hc : Ω.ClosedCycles) (hs : Ω.WeakWellFormed D Δ Γ)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω') :
    Ω'.ClosedCycles := by
  have hb₁ := hwl.enlargeRes_borrow_read hl hb
  have hnew₁ : (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).cycleHead =
      cycleSetAt 3 ℓ Α'_c
        (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c).cycleHead := by
    simp [Value.cycleHead, cycleSetAt_some]
  have hfix₁ : ∀ {π v}, EnvRead Ω π v → π ≠ π_l →
      cycleSetAt 3 ℓ Α'_c v.cycleHead = v.cycleHead := by
    intro π v hv hne
    refine cycleSetAt_fix fun o A he => hne ?_
    exact hs.loanUnique hl hv rfl (Value.cycleHead_loanId he (.inr rfl))
  have back₁ := fun {π w} (h : EnvRead Ω₁ π w) =>
    hwl.read_cycleHead_map_back hl enlarge_children_res hnew₁ hfix₁ h
  have fwd₁ := fun {π v} (h : EnvRead Ω π v) =>
    hwl.read_cycleHead_map_fwd hl enlarge_children_res hnew₁ hfix₁ h
  have hfix₂ : ∀ {π v}, EnvRead Ω₁ π v → π ≠ π_b →
      cycleSetAt 2 ℓ Α'_c v.cycleHead = v.cycleHead := by
    intro π v hv hne
    refine cycleSetAt_fix fun o A he => hne ?_
    obtain ⟨v₀, h₀, he₀⟩ := back₁ hv
    rw [he] at he₀
    obtain ⟨B, hB⟩ := cycleSetAt_inv he₀.symm
    exact hs.borrowUnique hb h₀ rfl (Value.cycleHead_borrowId hB (.inr rfl))
  have hnew₂ : (Value.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s).cycleHead =
      cycleSetAt 2 ℓ Α'_c
        (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s).cycleHead := by
    simp [Value.cycleHead, cycleSetAt_some]
  have back₂ := fun {π w} (h : EnvRead Ω' π w) =>
    hwb.read_cycleHead_map_back hb₁ (leaf_children
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) hnew₂ hfix₂ h
  have fwd₂ := fun {π v} (h : EnvRead Ω₁ π v) =>
    hwb.read_cycleHead_map_fwd hb₁ (leaf_children
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) hnew₂ hfix₂ h
  refine hc.cycleHead_transport
    (g := fun h => cycleSetAt 2 ℓ Α'_c (cycleSetAt 3 ℓ Α'_c h))
    (F := fun f ℓ' B => if f = 1 ∧ ℓ' = ℓ then Α'_c else B) ?_ rfl ?_ ?_
  · intro k ℓ' o B
    simp only [cycleSetAt_some, Option.some.injEq, Prod.mk.injEq, true_and]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      rcases k with _ | _ | _ | _ | k
      · simp
      · simp
      · simp
      · simp
      · simp
        omega
    · simp [hℓ]
  · intro π v hv
    obtain ⟨v₁, h₁, e₁⟩ := fwd₁ hv
    obtain ⟨w, h', e₂⟩ := fwd₂ h₁
    exact ⟨w, h', e₂.trans (congrArg _ e₁)⟩
  · intro π w hw
    obtain ⟨v₁, h₁, e₂⟩ := back₂ hw
    obtain ⟨v, h, e₁⟩ := back₁ h₁
    exact ⟨v, h, e₂.trans (congrArg _ e₁)⟩

/-- `ReorgEnd-EnlargeCyclicSet-Mutable` preserves weak well-formedness. -/
theorem Env.WeakWellFormed.enlargeMut {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hD := hs.declsWf
  have hΔ := hs.tyVarsWf
  have hl₁ := hwb.enlargeMut_loan_read hb hl
  have hnb : (Value.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c).WeakWellFormed D Δ := by
    simpa only [Value.WeakWellFormed] using hs.read hb
  have hnl : (Value.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s).WeakWellFormed D Δ := by
    simpa only [Value.WeakWellFormed] using hs.read hl
  have hcb : BC.Compat D (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC
      (Value.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC := .refl (by simp only [Value.toBC])
  have hcl : BC.Compat D (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_s).toBC
      (Value.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s).toBC := by
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC])
  have hbs₁ := hwb.weak_bindings hD hΔ hs.bindingsWf hnb hb hcb
  have hbs' := hwl.weak_bindings hD hΔ hbs₁ hnl hl₁ hcl
  have hchl := leaf_children (v := .cyclicMutLoan vis ℓ Α_c α τ_f τ_s)
    (w := .cyclicMutLoan vis ℓ Α'_c α τ_f τ_s)
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
  have hnew₁ : WeakHeads.loan (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) =
        (fun h => h) (WeakHeads.loan (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) ∧
      WeakHeads.borrow (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) =
        WeakHeads.setAt 1 ℓ Α'_c
          (WeakHeads.borrow (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)) :=
    ⟨rfl, by simp [WeakHeads.borrow, WeakHeads.setAt_some]⟩
  have hfix₁ : ∀ {π v}, EnvRead Ω π v → π ≠ π_b →
      (fun h => h) (WeakHeads.loan v) = WeakHeads.loan v ∧
        WeakHeads.setAt 1 ℓ Α'_c (WeakHeads.borrow v) = WeakHeads.borrow v := by
    intro π v hv hne
    refine ⟨rfl, WeakHeads.setAt_fix fun s A he => hne ?_⟩
    exact hs.borrowUnique hb hv rfl (by rw [WeakHeads.borrow_id, he]; rfl)
  have back₁ := fun {π w} (h : EnvRead Ω₁ π w) =>
    hwb.read_heads_map_back (fL := fun h => h) (fB := WeakHeads.setAt 1 ℓ Α'_c)
      hD hΔ hs.bindingsWf hb hcb enlarge_children_mut hnew₁ hfix₁ h
  have fwd₁ := fun {π v} (h : EnvRead Ω π v) =>
    hwb.read_heads_map_fwd (fL := fun h => h) (fB := WeakHeads.setAt 1 ℓ Α'_c)
      hD hΔ hbs₁ hb hcb enlarge_children_mut hnew₁ hfix₁ h
  have hnew₂ : WeakHeads.loan (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) =
        WeakHeads.setAt 1 ℓ Α'_c (WeakHeads.loan (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s)) ∧
      WeakHeads.borrow (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) =
        (fun h => h) (WeakHeads.borrow (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s)) :=
    ⟨by simp [WeakHeads.loan, WeakHeads.setAt_some], rfl⟩
  have hfix₂ : ∀ {π v}, EnvRead Ω₁ π v → π ≠ π_l →
      WeakHeads.setAt 1 ℓ Α'_c (WeakHeads.loan v) = WeakHeads.loan v ∧
        (fun h => h) (WeakHeads.borrow v) = WeakHeads.borrow v := by
    intro π v hv hne
    refine ⟨WeakHeads.setAt_fix fun s A he => hne ?_, rfl⟩
    obtain ⟨v₀, h₀, hle, -⟩ := back₁ hv
    refine hs.loanUnique hl h₀ rfl ?_
    rw [WeakHeads.loan_id]
    exact (congrArg (Option.map fun p => p.2.1) (hle.symm.trans he)).trans rfl
  have back₂ := fun {π w} (h : EnvRead Ω' π w) =>
    hwl.read_heads_map_back (fL := WeakHeads.setAt 1 ℓ Α'_c) (fB := fun h => h)
      hD hΔ hbs₁ hl₁ hcl hchl hnew₂ hfix₂ h
  have fwd₂ := fun {π v} (h : EnvRead Ω₁ π v) =>
    hwl.read_heads_map_fwd (fL := WeakHeads.setAt 1 ℓ Α'_c) (fB := fun h => h)
      hD hΔ hbs' hl₁ hcl hchl hnew₂ hfix₂ h
  refine hs.heads_transport_setAt (kL := 1) (kB := 1) (ℓ := ℓ) (Α_c := Α_c)
    (A' := Α'_c)
    (fun _ => Iff.rfl) (fun _ => by simp) ?_ ?_ hbs' ?_ ?_
    (hwl.strongAdt_transport hl₁ hchl
      (hwb.strongAdt_transport hb enlarge_children_mut hs.strongAdt
        (fun _ _ _ _ _ _ _ _ he => by cases he))
      (fun _ _ _ _ _ _ _ _ he => by cases he))
  · intro π v s A hv he
    obtain ⟨vis', α', τ', ts', rfl, -⟩ := WeakHeads.cyclicLoan he
    by_contra hA
    exact hv.ne_of_ne hl (fun h => hA (by cases h; rfl)) (hs.loanUnique hl hv rfl rfl)
  · intro π v s A hv he
    obtain ⟨α', tp'₀, tp', tc'₀, tc', u', rfl, -⟩ := WeakHeads.cyclicBorrow he
    by_contra hA
    exact hv.ne_of_ne hb (fun h => hA (by cases h; rfl)) (hs.borrowUnique hb hv rfl rfl)
  · intro π v hv
    obtain ⟨v₁, h₁, el₁, eb₁⟩ := fwd₁ hv
    obtain ⟨w, h', el₂, eb₂⟩ := fwd₂ h₁
    exact ⟨w, h', el₂.trans (congrArg (WeakHeads.setAt 1 ℓ Α'_c) el₁), eb₂.trans eb₁⟩
  · intro π w hw
    obtain ⟨v₁, h₁, el₂, eb₂⟩ := back₂ hw
    obtain ⟨v, h, el₁, eb₁⟩ := back₁ h₁
    exact ⟨v, h, el₂.trans (congrArg (WeakHeads.setAt 1 ℓ Α'_c) el₁), eb₂.trans eb₁⟩

/-- `ReorgEnd-EnlargeCyclicSet-Reserved` preserves weak well-formedness. -/
theorem Env.WeakWellFormed.enlargeRes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hD := hs.declsWf
  have hΔ := hs.tyVarsWf
  have hb₁ := hwl.enlargeRes_borrow_read hl hb
  have hnl : (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).WeakWellFormed D Δ := by
    simpa only [Value.WeakWellFormed] using hs.read hl
  have hnb : (Value.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s).WeakWellFormed D Δ := by
    simpa only [Value.WeakWellFormed] using hs.read hb
  have hcl : BC.Compat D (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c).toBC
      (Value.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c).toBC := by
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC])
  have hcb : BC.Compat D (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s).toBC
      (Value.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s).toBC :=
    .refl (by simp only [Value.toBC])
  have hbs₁ := hwl.weak_bindings hD hΔ hs.bindingsWf hnl hl hcl
  have hbs' := hwb.weak_bindings hD hΔ hbs₁ hnb hb₁ hcb
  have hchb := leaf_children (v := .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s)
    (w := .cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s)
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
  have hnew₁ : WeakHeads.loan (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) =
        WeakHeads.setAt 4 ℓ Α'_c
          (WeakHeads.loan (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c)) ∧
      WeakHeads.borrow (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) =
        (fun h => h) (WeakHeads.borrow (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c)) :=
    ⟨by simp [WeakHeads.loan, WeakHeads.setAt_some], rfl⟩
  have hfix₁ : ∀ {π v}, EnvRead Ω π v → π ≠ π_l →
      WeakHeads.setAt 4 ℓ Α'_c (WeakHeads.loan v) = WeakHeads.loan v ∧
        (fun h => h) (WeakHeads.borrow v) = WeakHeads.borrow v := by
    intro π v hv hne
    refine ⟨WeakHeads.setAt_fix fun s A he => hne ?_, rfl⟩
    exact hs.loanUnique hl hv rfl (by rw [WeakHeads.loan_id, he]; rfl)
  have back₁ := fun {π w} (h : EnvRead Ω₁ π w) =>
    hwl.read_heads_map_back (fL := WeakHeads.setAt 4 ℓ Α'_c) (fB := fun h => h)
      hD hΔ hs.bindingsWf hl hcl enlarge_children_res hnew₁ hfix₁ h
  have fwd₁ := fun {π v} (h : EnvRead Ω π v) =>
    hwl.read_heads_map_fwd (fL := WeakHeads.setAt 4 ℓ Α'_c) (fB := fun h => h)
      hD hΔ hbs₁ hl hcl enlarge_children_res hnew₁ hfix₁ h
  have hnew₂ : WeakHeads.loan (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) =
        (fun h => h) (WeakHeads.loan (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s)) ∧
      WeakHeads.borrow (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) =
        WeakHeads.setAt 3 ℓ Α'_c
          (WeakHeads.borrow (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s)) :=
    ⟨rfl, by simp [WeakHeads.borrow, WeakHeads.setAt_some]⟩
  have hfix₂ : ∀ {π v}, EnvRead Ω₁ π v → π ≠ π_b →
      (fun h => h) (WeakHeads.loan v) = WeakHeads.loan v ∧
        WeakHeads.setAt 3 ℓ Α'_c (WeakHeads.borrow v) = WeakHeads.borrow v := by
    intro π v hv hne
    refine ⟨rfl, WeakHeads.setAt_fix fun s A he => hne ?_⟩
    obtain ⟨v₀, h₀, -, hbe⟩ := back₁ hv
    refine hs.borrowUnique hb h₀ rfl ?_
    rw [WeakHeads.borrow_id]
    exact (congrArg (Option.map fun p => p.2.1) (hbe.symm.trans he)).trans rfl
  have back₂ := fun {π w} (h : EnvRead Ω' π w) =>
    hwb.read_heads_map_back (fL := fun h => h) (fB := WeakHeads.setAt 3 ℓ Α'_c)
      hD hΔ hbs₁ hb₁ hcb hchb hnew₂ hfix₂ h
  have fwd₂ := fun {π v} (h : EnvRead Ω₁ π v) =>
    hwb.read_heads_map_fwd (fL := fun h => h) (fB := WeakHeads.setAt 3 ℓ Α'_c)
      hD hΔ hbs' hb₁ hcb hchb hnew₂ hfix₂ h
  refine hs.heads_transport_setAt (kL := 4) (kB := 3) (ℓ := ℓ) (Α_c := Α_c) (A' := Α'_c)
    (fun _ => by simp) (fun _ => by simp) ?_ ?_ hbs' ?_ ?_
    (hwb.strongAdt_transport hb₁ hchb
      (hwl.strongAdt_transport hl enlarge_children_res hs.strongAdt
        (fun _ _ _ _ _ _ _ _ he => by cases he))
      (fun _ _ _ _ _ _ _ _ he => by cases he))
  · intro π v s A hv he
    obtain ⟨vis', b₀', b', f', ts', c', rfl, -⟩ := WeakHeads.cyclicResLoan he
    by_contra hA
    exact hv.ne_of_ne hl (fun h => hA (by cases h; rfl)) (hs.loanUnique hl hv rfl rfl)
  · intro π v s A hv he
    obtain ⟨b₀', b', f₀', f', p', ts', rfl, -⟩ := WeakHeads.cyclicResBorrow he
    by_contra hA
    exact hv.ne_of_ne hb (fun h => hA (by cases h; rfl)) (hs.borrowUnique hb hv rfl rfl)
  · intro π v hv
    obtain ⟨v₁, h₁, el₁, eb₁⟩ := fwd₁ hv
    obtain ⟨w, h', el₂, eb₂⟩ := fwd₂ h₁
    exact ⟨w, h', el₂.trans el₁, eb₂.trans (congrArg (WeakHeads.setAt 3 ℓ Α'_c) eb₁)⟩
  · intro π w hw
    obtain ⟨v₁, h₁, el₂, eb₂⟩ := back₂ hw
    obtain ⟨v, h, el₁, eb₁⟩ := back₁ h₁
    exact ⟨v, h, el₂.trans el₁, eb₂.trans (congrArg (WeakHeads.setAt 3 ℓ Α'_c) eb₁)⟩

/-- `EnlargeCyclicSets` preserves weak well-formedness. -/
theorem Env.WeakWellFormed.enlargeCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Γ' : LftCtx} {Ω Ω' : Env} (he : EnlargeCyclicSets Γ' Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ) : Ω'.WeakWellFormed D Δ Γ := by
  refine EnlargeCyclicSets.preserve (P := fun Ω => Ω.WeakWellFormed D Δ Γ) ?_ he hs
  intro Ω Ω' hd hs
  cases hd with
  | mutable hb hl _ _ hwb hwl => exact hs.enlargeMut hb hl hwb hwl
  | reserved hl hb _ _ hwl hwb => exact hs.enlargeRes hl hb hwl hwb

/-- `EnlargeCyclicSets` preserves weak well-formedness and closed cycles. -/
theorem Env.ClosedCycles.enlargeCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Γ' : LftCtx} {Ω Ω' : Env} (he : EnlargeCyclicSets Γ' Ω Ω')
    (hs : Ω.WeakWellFormed D Δ Γ ∧ Ω.ClosedCycles) :
    Ω'.WeakWellFormed D Δ Γ ∧ Ω'.ClosedCycles := by
  refine EnlargeCyclicSets.preserve
    (P := fun Ω => Ω.WeakWellFormed D Δ Γ ∧ Ω.ClosedCycles) ?_ he hs
  intro Ω Ω' hd hs
  cases hd with
  | mutable hb hl _ _ hwb hwl =>
      exact ⟨hs.1.enlargeMut hb hl hwb hwl, hs.2.enlargeMut hs.1 hb hl hwb hwl⟩
  | reserved hl hb _ _ hwl hwb =>
      exact ⟨hs.1.enlargeRes hl hb hwl hwb, hs.2.enlargeRes hs.1 hl hb hwl hwb⟩

end BorrowCheck.LLBCA

end
