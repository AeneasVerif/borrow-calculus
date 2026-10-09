module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Move

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Ending a reserved borrow

`Reorg-ReservedBorrow` (`c = false`) and `Reorg-CyclicReservedBorrow-BreakCycle`
(`c = true`): the loan `resLo c ℓ v τ_l` at `π_l` becomes `ML ℓ τ_l` and the
borrow `resBo c ℓ τ_b` at `π_b` becomes `MB ℓ v`. Old and new values are related
by `Skel NoNode (RJump …)`; the loan content moves from `π_l ++ [loan]` to
`π_b ++ [*]` (`rF`), and back along `rG`. -/

/-- The old loan: `RL ℓ v τ` or `CRL ℓ τ v`. -/
def resLo : Bool → LLBC.LoanId → LLBC.Value → BC.Value → LLBC.Value
  | false, ℓ, v, τ => .resLoan ℓ v τ
  | true, ℓ, v, τ => .cyclicResLoan ℓ τ v

/-- The old borrow: `RB ℓ τ` or `CRB ℓ τ`. -/
def resBo : Bool → LLBC.LoanId → BC.Value → LLBC.Value
  | false, ℓ, τ => .resBorrow ℓ τ
  | true, ℓ, τ => .cyclicResBorrow ℓ τ

/-- The jump steps of the two rules. -/
def RJump (c : Bool) (ℓ : LLBC.LoanId) (v : LLBC.Value) (τ_l τ_b : BC.Value)
    (u u' : LLBC.Value) : Prop :=
  (u = resLo c ℓ v τ_l ∧ u' = .mutLoan ℓ τ_l) ∨ (u = resBo c ℓ τ_b ∧ u' = .mutBorrow ℓ v)

/-- The relation of the two rules. -/
abbrev RRel (c : Bool) (ℓ : LLBC.LoanId) (v : LLBC.Value) (τ_l τ_b : BC.Value) :
    LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (RJump c ℓ v τ_l τ_b)

/-- Root agreement: a congruence or one of the two jumps. -/
def RAgree (D : BC.DeclCtx) (c : Bool) (ℓ : LLBC.LoanId) (v : LLBC.Value) (τ_l τ_b : BC.Value)
    (w w' : LLBC.Value) : Prop :=
  Agree D NoNode (RJump c ℓ v τ_l τ_b) w w' ∨ RJump c ℓ v τ_l τ_b w w'

/-- The premises of the two rules together with the old invariant. -/
structure RSetup (D : BC.DeclCtx) (Ω Ω₁ Ω' : LLBC.Env) (π_l π_b : LLBC.Path)
    (ℓ : LLBC.LoanId) (v : LLBC.Value) (τ_l τ_b : BC.Value) (c : Bool) : Prop where
  inv : EnvInv D Ω
  hl : LLBC.EnvRead Ω π_l (resLo c ℓ v τ_l)
  hb : LLBC.EnvRead Ω π_b (resBo c ℓ τ_b)
  disj : π_l.Disjoint π_b
  w1 : LLBC.EnvWrite Ω π_l (.mutLoan ℓ τ_l) Ω₁
  w2 : LLBC.EnvWrite Ω₁ π_b (.mutBorrow ℓ v) Ω'

/-- New path ↦ old path. -/
noncomputable abbrev rG (π_l π_b : LLBC.Path) : LLBC.Path → LLBC.Path :=
  reloc (π_b ++ [LLBC.PathElem.deref]) (π_l ++ [LLBC.PathElem.loan])

/-- Old path ↦ new path. -/
noncomputable abbrev rF (π_l π_b : LLBC.Path) : LLBC.Path → LLBC.Path :=
  reloc (π_l ++ [LLBC.PathElem.loan]) (π_b ++ [LLBC.PathElem.deref])

/-! ## The two values -/

section Values

variable {c : Bool} {ℓ : LLBC.LoanId} {v : LLBC.Value} {τ τ_b : BC.Value}

theorem resLo_read_cons {R : LLBC.PathElems} {w : LLBC.Value} (h : LLBC.Read v R w) :
    LLBC.Read (resLo c ℓ v τ) (LLBC.PathElem.loan :: R) w := by
  cases c with
  | false => exact .resLoan rfl rfl h
  | true => exact .cyclicResLoan rfl rfl h

theorem resLo_read : LLBC.Read (resLo c ℓ v τ) [LLBC.PathElem.loan] v :=
  resLo_read_cons (.base rfl rfl)

theorem loan_resLo : loan (resLo c ℓ v τ) = some ℓ := by
  cases c with
  | false => rfl
  | true => rfl

theorem exclusiveLoan_resLo : exclusiveLoan (resLo c ℓ v τ) = some ℓ := by
  cases c with
  | false => rfl
  | true => rfl

theorem exclusive_resLo : exclusive (resLo c ℓ v τ) = none := by
  cases c with
  | false => rfl
  | true => rfl

theorem current_resLo : current (resLo c ℓ v τ) = some (ℓ, v) := by
  cases c with
  | false => rfl
  | true => rfl

theorem transparent_resLo : TransparentLoan (resLo c ℓ v τ) := by
  cases c with
  | false => exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  | true => exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)

theorem layout_resLo (D : BC.DeclCtx) : (resLo c ℓ v τ).layout D = some τ := by
  cases c with
  | false => simp [resLo, LLBC.Value.layout]
  | true => simp [resLo, LLBC.Value.layout]

theorem read_resLo_inv {R : LLBC.PathElems} {u : LLBC.Value} (h : LLBC.Read (resLo c ℓ v τ) R u) :
    (R = [] ∧ u = resLo c ℓ v τ) ∨ ∃ R', R = LLBC.PathElem.loan :: R' ∧ LLBC.Read v R' u := by
  cases R with
  | nil => exact Or.inl ⟨rfl, read_nil_inv h⟩
  | cons e R' =>
      obtain ⟨i, hi, hc, hr⟩ := read_cons_inv h
      cases c with
      | false =>
          simp only [resLo, children, List.length_singleton, Nat.lt_one_iff] at hi hr
          subst hi
          simp only [resLo, childPath, Option.some.injEq] at hc
          subst hc
          exact Or.inr ⟨R', rfl, hr⟩
      | true =>
          simp only [resLo, children, List.length_singleton, Nat.lt_one_iff] at hi hr
          subst hi
          simp only [resLo, childPath, Option.some.injEq] at hc
          subst hc
          exact Or.inr ⟨R', rfl, hr⟩

theorem resLo_inj {v' : LLBC.Value} {τ' : BC.Value} (h : resLo c ℓ v τ = resLo c ℓ v' τ') :
    v = v' := by
  cases c with
  | false =>
      simp only [resLo, LLBC.Value.resLoan.injEq] at h
      exact h.2.1
  | true =>
      simp only [resLo, LLBC.Value.cyclicResLoan.injEq] at h
      exact h.2.2

theorem resLo_ne_mutLoan {ℓ' : LLBC.LoanId} {τ' : BC.Value} : resLo c ℓ v τ ≠ .mutLoan ℓ' τ' := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

theorem resLo_ne_mutBorrow {ℓ' : LLBC.LoanId} {w : LLBC.Value} :
    resLo c ℓ v τ ≠ .mutBorrow ℓ' w := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

theorem resLo_ne_cyclicMutBorrow {ℓ' : LLBC.LoanId} {τ' : BC.Value} {w : LLBC.Value} :
    resLo c ℓ v τ ≠ .cyclicMutBorrow ℓ' τ' w := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

theorem resLo_ne_shrLoan {ℓ' : LLBC.LoanId} {w : LLBC.Value} : resLo c ℓ v τ ≠ .shrLoan ℓ' w := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

theorem not_hasField_resLo {i : Nat} : ¬ HasField (resLo c ℓ v τ) i := by
  cases c with
  | false => exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | true => exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)

theorem exclusive_resBo : exclusive (resBo c ℓ τ_b) = some ℓ := by
  cases c with
  | false => rfl
  | true => rfl

theorem loan_resBo : loan (resBo c ℓ τ_b) = none := by
  cases c with
  | false => rfl
  | true => rfl

theorem read_resBo_inv {R : LLBC.PathElems} {u : LLBC.Value} (h : LLBC.Read (resBo c ℓ τ_b) R u) :
    R = [] ∧ u = resBo c ℓ τ_b := by
  cases R with
  | nil => exact ⟨rfl, read_nil_inv h⟩
  | cons e R' =>
      obtain ⟨i, hi, _⟩ := read_cons_inv h
      cases c with
      | false => simp [resBo, children] at hi
      | true => simp [resBo, children] at hi

theorem concrete_resBo : ConcreteCell (resBo c ℓ τ_b) := by
  cases c with
  | false => trivial
  | true => trivial

theorem not_hasField_resBo {i : Nat} : ¬ HasField (resBo c ℓ τ_b) i := by
  cases c with
  | false => exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | true => exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)

theorem not_transparent_resBo : ¬ TransparentLoan (resBo c ℓ τ_b) := by
  intro ht
  cases c with
  | false =>
      rcases ht with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · cases h
      · cases h
      · cases h
  | true =>
      rcases ht with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · cases h
      · cases h
      · cases h

theorem resBo_ne_mutBorrow {ℓ' : LLBC.LoanId} {w : LLBC.Value} :
    resBo c ℓ τ_b ≠ .mutBorrow ℓ' w := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

theorem resBo_ne_cyclicMutBorrow {ℓ' : LLBC.LoanId} {τ' : BC.Value} {w : LLBC.Value} :
    resBo c ℓ τ_b ≠ .cyclicMutBorrow ℓ' τ' w := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

theorem resBo_ne_box {b : LLBC.BoxId} {w : LLBC.Value} : resBo c ℓ τ_b ≠ .box b w := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

theorem resBo_ne_shrLoan {ℓ' : LLBC.LoanId} {w : LLBC.Value} : resBo c ℓ τ_b ≠ .shrLoan ℓ' w := by
  cases c with
  | false => exact fun h => by cases h
  | true => exact fun h => by cases h

/-- One-layer inversion of the transported relation at the old loan. -/
theorem RelF.resLo_inv {M : Nat → Path → Value → LLBC.Value → Prop}
    {MS : Nat → Path → BC.Value → LLBC.Value → Prop} {D : BC.DeclCtx} {H : Heap}
    {Ω : LLBC.Env} {σ : IdSubst} {n : Nat} {π : Path} {v_l : Value}
    (h : RelF M MS D H Ω σ n π v_l (resLo c ℓ v τ)) :
    n = 0 ∨ ∃ k, n = k + 1 ∧ σ.loan ℓ = some π ∧ M (k + 1) π v_l v ∧
      LayoutCompat D v_l (resLo c ℓ v τ) := by
  cases c with
  | false =>
      cases h with
      | zero hm => exact Or.inl hm
      | resLoan hm hr hσ hM hc =>
          cases hr
          exact Or.inr ⟨_, hm, hσ, hM, hc⟩
      | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
      | mutBorrow _ _ hr | shrBorrow _ _ hr | resBorrow _ _ hr | cyclicMutLoan _ hr
      | cyclicMutBorrow _ hr | cyclicResLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
          cases hr
  | true =>
      cases h with
      | zero hm => exact Or.inl hm
      | cyclicResLoan hm hr hσ hM hc =>
          cases hr
          exact Or.inr ⟨_, hm, hσ, hM, hc⟩
      | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
      | mutBorrow _ _ hr | shrBorrow _ _ hr | resBorrow _ _ hr | cyclicMutLoan _ hr
      | cyclicMutBorrow _ hr | resLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
          cases hr

/-- One-layer inversion of the transported relation at the old borrow. -/
theorem RelF.resBo_inv {M : Nat → Path → Value → LLBC.Value → Prop}
    {MS : Nat → Path → BC.Value → LLBC.Value → Prop} {D : BC.DeclCtx} {H : Heap}
    {Ω : LLBC.Env} {σ : IdSubst} {n : Nat} {π : Path} {v_l : Value}
    (h : RelF M MS D H Ω σ n π v_l (resBo c ℓ τ_b)) :
    n = 0 ∨ ∃ k π' τ' v_t v_r ρ_l τ_f, n = k + 1 ∧ v_l = .ptr π' τ' ∧ σ.loan ℓ = some π' ∧
      LLBC.EnvRead Ω ρ_l (resLo c ℓ v_r τ_f) ∧ HeapRead H π' v_t ∧ M k π' v_t v_r ∧
      LayoutCompat D v_l (resBo c ℓ τ_b) := by
  cases c with
  | false =>
      cases h with
      | zero hm => exact Or.inl hm
      | resBorrow hm hl hr hσ hloan hheap _ hM hc =>
          cases hr
          exact Or.inr ⟨_, _, _, _, _, _, _, hm, hl, hσ, hloan, hheap, hM, hc⟩
      | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
      | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
      | cyclicMutBorrow _ hr | cyclicResLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
          cases hr
  | true =>
      cases h with
      | zero hm => exact Or.inl hm
      | cyclicResBorrow hm hl hr hσ hloan hheap _ hM hc =>
          cases hr
          exact Or.inr ⟨_, _, _, _, _, _, _, hm, hl, hσ, hloan, hheap, hM, hc⟩
      | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
      | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
      | cyclicMutBorrow _ hr | cyclicResLoan _ hr | resBorrow _ _ hr | box _ _ hr =>
          cases hr

end Values

/-! ## Paths -/

theorem Path.isPrefix_of_append {π ρ : LLBC.Path} {R : LLBC.PathElems}
    (h : (π ++ R).IsPrefix ρ) : π.IsPrefix ρ := by
  obtain ⟨hpos, R', hR'⟩ := h
  refine ⟨hpos, R ++ R', ?_⟩
  rw [← hR']
  show π.projs ++ (R ++ R') = (π.projs ++ R) ++ R'
  simp

theorem Path.snoc_inj {π ρ : LLBC.Path} {e e' : LLBC.PathElem} (h : ρ ++ [e] = π ++ [e']) :
    ρ = π ∧ e = e' := by
  have hpos : (ρ ++ [e]).pos = (π ++ [e']).pos := congrArg LLBC.Path.pos h
  have hpr : (ρ ++ [e]).projs = (π ++ [e']).projs := congrArg LLBC.Path.projs h
  change ρ.pos = π.pos at hpos
  change ρ.projs ++ [e] = π.projs ++ [e'] at hpr
  obtain ⟨h1, h2⟩ := List.append_inj' hpr rfl
  simp only [List.cons.injEq, and_true] at h2
  refine ⟨?_, h2⟩
  obtain ⟨i, P⟩ := ρ
  obtain ⟨j, Q⟩ := π
  simp only at hpos h1
  subst hpos h1
  rfl

theorem reloc_root {X Y : LLBC.Path} (hX : X.projs ≠ []) (i : Nat) :
    reloc X Y ⟨i, []⟩ = ⟨i, []⟩ := by
  apply reloc_of_not
  intro hp
  obtain ⟨_, R, hR⟩ := hp
  exact hX (List.append_eq_nil_iff.mp hR).1

theorem reloc_snoc_ne {X Y ρ : LLBC.Path} {e e' : LLBC.PathElem} {π : LLBC.Path}
    (hX : X = π ++ [e']) (h : e ≠ e' ∨ ρ ≠ π) : reloc X Y (ρ ++ [e]) = reloc X Y ρ ++ [e] := by
  rcases reloc_snoc X Y ρ e with h' | h'
  · exact h'
  · subst hX
    obtain ⟨h1, h2⟩ := Path.snoc_inj h'
    rcases h with h | h
    · exact absurd h2 h
    · exact absurd h1 h

variable {D : BC.DeclCtx} {Ω Ω₁ Ω' : LLBC.Env} {π_l π_b : LLBC.Path} {ℓ : LLBC.LoanId}
  {v : LLBC.Value} {τ_l τ_b : BC.Value} {c : Bool}

theorem rG_append (R : LLBC.PathElems) :
    rG π_l π_b (π_b ++ [LLBC.PathElem.deref] ++ R) = π_l ++ [LLBC.PathElem.loan] ++ R :=
  reloc_append _ _ R

theorem rF_append (R : LLBC.PathElems) :
    rF π_l π_b (π_l ++ [LLBC.PathElem.loan] ++ R) = π_b ++ [LLBC.PathElem.deref] ++ R :=
  reloc_append _ _ R

theorem rG_self : rG π_l π_b (π_b ++ [LLBC.PathElem.deref]) = π_l ++ [LLBC.PathElem.loan] :=
  reloc_self _ _

theorem rF_self : rF π_l π_b (π_l ++ [LLBC.PathElem.loan]) = π_b ++ [LLBC.PathElem.deref] :=
  reloc_self _ _

theorem rG_of_not {ρ : LLBC.Path} (h : ¬ π_b.IsPrefix ρ) : rG π_l π_b ρ = ρ :=
  reloc_of_not (fun hp => h (Path.isPrefix_of_append hp))

theorem rF_of_not {ρ : LLBC.Path} (h : ¬ π_l.IsPrefix ρ) : rF π_l π_b ρ = ρ :=
  reloc_of_not (fun hp => h (Path.isPrefix_of_append hp))

theorem rG_root (i : Nat) : rG π_l π_b ⟨i, []⟩ = ⟨i, []⟩ := by
  apply reloc_root
  show π_b.projs ++ [LLBC.PathElem.deref] ≠ []
  simp

theorem rG_snoc {ρ : LLBC.Path} {e : LLBC.PathElem} (h : e ≠ .deref ∨ ρ ≠ π_b) :
    rG π_l π_b (ρ ++ [e]) = rG π_l π_b ρ ++ [e] :=
  reloc_snoc_ne rfl h

theorem rF_snoc {ρ : LLBC.Path} {e : LLBC.PathElem} (h : e ≠ .loan ∨ ρ ≠ π_l) :
    rF π_l π_b (ρ ++ [e]) = rF π_l π_b ρ ++ [e] :=
  reloc_snoc_ne rfl h

theorem not_snoc_isPrefix (π : LLBC.Path) (e : LLBC.PathElem) : ¬ (π ++ [e]).IsPrefix π :=
  not_isPrefix_of_strict rfl (by simp)

theorem RSetup.rG_l (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) : rG π_l π_b π_l = π_l :=
  reloc_of_not (fun hp => h.disj.2 (Path.isPrefix_of_append hp))

theorem rG_b : rG π_l π_b π_b = π_b := reloc_of_not (not_snoc_isPrefix π_b _)

theorem rF_l : rF π_l π_b π_l = π_l := reloc_of_not (not_snoc_isPrefix π_l _)

theorem RSetup.rF_b (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) : rF π_l π_b π_b = π_b :=
  reloc_of_not (fun hp => h.disj.1 (Path.isPrefix_of_append hp))

/-! ## Basic facts -/

theorem RJump.no_reads {a b x y : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems}
    (hJ : RJump c ℓ v τ_l τ_b a b) (ha : LLBC.Read a (e :: Q) x) (hb : LLBC.Read b (e :: Q) y) :
    False := by
  rcases hJ with ⟨_, hb'⟩ | ⟨ha', _⟩
  · subst hb'
    obtain ⟨i, hi, _⟩ := read_cons_inv hb
    simp [children] at hi
  · subst ha'
    exact List.cons_ne_nil _ _ (read_resBo_inv ha).1

theorem RSetup.hb₁ (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) :
    LLBC.EnvRead Ω₁ π_b (resBo c ℓ τ_b) := by
  obtain ⟨u, hu, hcase⟩ := EnvWrite.read_old h.w1 h.hb h.disj.1
  rcases hcase with ⟨R, hR, _, _⟩ | ⟨hu', _⟩
  · have hp : π_b.IsPrefix π_l := by
      rw [hR]
      exact Path.isPrefix_append π_b R
    exact absurd hp h.disj.2
  · subst hu'
    exact hu

theorem RSetup.newB (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) :
    LLBC.EnvRead Ω' π_b (.mutBorrow ℓ v) :=
  EnvWrite.read_self h.w2

theorem RSetup.newL (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) :
    LLBC.EnvRead Ω' π_l (.mutLoan ℓ τ_l) := by
  have h₁ : LLBC.EnvRead Ω₁ π_l (.mutLoan ℓ τ_l) := EnvWrite.read_self h.w1
  obtain ⟨u, hu, hcase⟩ := EnvWrite.read_old h.w2 h₁ h.disj.2
  rcases hcase with ⟨R, hR, _, _⟩ | ⟨hu', _⟩
  · have hp : π_l.IsPrefix π_b := by
      rw [hR]
      exact Path.isPrefix_append π_l R
    exact absurd hp h.disj.1
  · subst hu'
    exact hu

theorem RSetup.newV (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) :
    LLBC.EnvRead Ω' (π_b ++ [LLBC.PathElem.deref]) v :=
  h.newB.append (.mutBorrow rfl rfl (.base rfl rfl))

/-- The layout facts of the linked pair. -/
theorem RSetup.linked (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) :
    BC.Compat D τ_l τ_b ∧ v.Compatible D τ_b := by
  obtain ⟨ρ', v_l, hr, hlink⟩ := h.inv.exclusiveLinked π_b _ ℓ h.hb exclusive_resBo
  obtain ⟨ℓ₁, _, hll, heb⟩ := hlink.ids
  rw [exclusive_resBo] at heb
  cases heb
  have hρ := h.inv.loanUnique _ _ _ _ ℓ hr h.hl hll loan_resLo
  subst hρ
  cases LLBC.EnvRead.deterministic hr h.hl
  cases c with
  | false =>
      cases hlink with
      | resLoan hvl hvb hc hcv =>
          cases hvl
          cases hvb
          exact ⟨hc, hcv⟩
      | mutLoan hvl | cyclicMutLoan hvl | cyclicResLoan hvl => cases hvl
  | true =>
      cases hlink with
      | cyclicResLoan hvl hvb hc hcv =>
          cases hvl
          cases hvb
          exact ⟨hc, hcv⟩
      | mutLoan hvl | cyclicMutLoan hvl | resLoan hvl => cases hvl

theorem RSetup.compat (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) : v.Compatible D τ_l := by
  obtain ⟨hc, τ_v, hτ, hcv⟩ := h.linked
  exact ⟨τ_v, hτ, .trans hcv (.symm hc)⟩

theorem RSetup.hjl (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {u u' : LLBC.Value}
    (hJ : RJump c ℓ v τ_l τ_b u u') : LayRel D u u' := by
  rcases hJ with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
  · subst hu hu'
    intro τ hτ
    rw [layout_resLo] at hτ
    cases hτ
    exact ⟨τ_l, by simp [LLBC.Value.layout], .refl rfl⟩
  · subst hu hu'
    intro τ hτ
    have hlb : (resBo c ℓ τ_b).layout D =
        some (.mutBorrow LLBC.erasedLifetime τ_b τ_b) := by
      cases c with
      | false => simp [resBo, LLBC.Value.layout]
      | true => simp [resBo, LLBC.Value.layout]
    rw [hlb] at hτ
    cases hτ
    obtain ⟨_, τ_v, hτ_v, hcv⟩ := h.linked
    have hτ_v' : v.layout D = some τ_v := hτ_v
    exact ⟨.mutBorrow LLBC.erasedLifetime τ_v τ_v, by simp [LLBC.Value.layout, hτ_v'],
      .mutBorrow rfl rfl (.symm hcv) (.symm hcv)⟩

theorem RSetup.hjw (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {u u' : LLBC.Value}
    (hJ : RJump c ℓ v τ_l τ_b u u') : LayoutWf D u' := by
  rcases hJ with ⟨_, hu'⟩ | ⟨_, hu'⟩
  · subst hu'
    refine .intro ⟨τ_l, by simp [LLBC.Value.layout]⟩ ?_ trivial
    intro w hw
    simp [children] at hw
  · subst hu'
    have hv : LayoutWf D v := (h.inv.layoutWf_read h.hl).read resLo_read
    obtain ⟨τ_v, hτ_v⟩ : ∃ τ, v.layout D = some τ := by
      cases hv with
      | intro hlay => exact hlay
    refine .intro ⟨.mutBorrow LLBC.erasedLifetime τ_v τ_v, by simp [LLBC.Value.layout, hτ_v]⟩ ?_
      trivial
    intro w hw
    simp only [children, List.mem_singleton] at hw
    subst hw
    exact hv

/-! ## Reads in the new environment -/

theorem rAfter {u₁ w u₂ u₀ x : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write u₁ P w u₂) (hs : RRel c ℓ v τ_l τ_b u₀ u₁) (hr₀ : LLBC.Read u₀ P x)
    (hr₁ : LLBC.Read u₁ P x) (hx : RRel c ℓ v τ_l τ_b x w) :
    RRel c ℓ v τ_l τ_b u₀ u₂ ∧ (P ≠ [] → SkelRoot (RRel c ℓ v τ_l τ_b) u₀ u₂) :=
  Skel.after (fun h => (h : False).elim) (fun hJ ha hb => RJump.no_reads hJ ha hb) hw hs hr₀
    hr₁ hx

/-- The value at a path strictly above the writes. -/
theorem RSetup.combine (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {ρ : LLBC.Path}
    {u₀ u₁ u : LLBC.Value} (h0 : LLBC.EnvRead Ω ρ u₀) (h1 : LLBC.EnvRead Ω₁ ρ u₁)
    (c1 : (∃ R, π_l = ρ ++ R ∧ R ≠ [] ∧ LLBC.Write u₀ R (.mutLoan ℓ τ_l) u₁) ∨
      (u₁ = u₀ ∧ π_l.Disjoint ρ))
    (c2 : (∃ R, π_b = ρ ++ R ∧ R ≠ [] ∧ LLBC.Write u₁ R (.mutBorrow ℓ v) u) ∨
      (u = u₁ ∧ π_b.Disjoint ρ)) :
    SkelRoot (RRel c ℓ v τ_l τ_b) u₀ u := by
  have jl : RRel c ℓ v τ_l τ_b (resLo c ℓ v τ_l) (.mutLoan ℓ τ_l) := .jump (Or.inl ⟨rfl, rfl⟩)
  have jb : RRel c ℓ v τ_l τ_b (resBo c ℓ τ_b) (.mutBorrow ℓ v) := .jump (Or.inr ⟨rfl, rfl⟩)
  rcases c1 with ⟨R₁, hR₁, hne₁, hw₁⟩ | ⟨hu₁, _⟩
  · have hl' : LLBC.Read u₀ R₁ (resLo c ℓ v τ_l) := EnvRead.split h0 (hR₁ ▸ h.hl)
    have hs₁ := rAfter hw₁ (.refl rfl) hl' hl' jl
    rcases c2 with ⟨R₂, hR₂, hne₂, hw₂⟩ | ⟨hu, _⟩
    · have hb₀ : LLBC.Read u₀ R₂ (resBo c ℓ τ_b) := EnvRead.split h0 (hR₂ ▸ h.hb)
      have hb₁ : LLBC.Read u₁ R₂ (resBo c ℓ τ_b) := EnvRead.split h1 (hR₂ ▸ h.hb₁)
      exact (rAfter hw₂ hs₁.1 hb₀ hb₁ jb).2 hne₂
    · subst hu
      exact hs₁.2 hne₁
  · subst hu₁
    rcases c2 with ⟨R₂, hR₂, hne₂, hw₂⟩ | ⟨hu, _⟩
    · have hb₀ : LLBC.Read u₁ R₂ (resBo c ℓ τ_b) := EnvRead.split h0 (hR₂ ▸ h.hb)
      exact (rAfter hw₂ (.refl rfl) hb₀ hb₀ jb).2 hne₂
    · subst hu
      exact .refl rfl

/-- Classification of the reads of the new environment. -/
theorem RSetup.bw (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) :
    (∃ R, ρ = π_b ++ R ∧ LLBC.Read (.mutBorrow ℓ v) R u) ∨ (ρ = π_l ∧ u = .mutLoan ℓ τ_l) ∨
      (¬ π_b.IsPrefix ρ ∧ ¬ π_l.IsPrefix ρ ∧
        ∃ u₀, LLBC.EnvRead Ω ρ u₀ ∧ SkelRoot (RRel c ℓ v τ_l τ_b) u₀ u) := by
  rcases EnvWrite.read_new h.w2 hr with ⟨R, hρ, hR⟩ | ⟨u₁, hu₁, c2⟩
  · exact Or.inl ⟨R, hρ, hR⟩
  · have hpb : ¬ π_b.IsPrefix ρ := by
      rcases c2 with ⟨R, hR, hne, _⟩ | ⟨_, hd⟩
      · exact not_isPrefix_of_strict hR hne
      · exact hd.1
    rcases EnvWrite.read_new h.w1 hu₁ with ⟨R', hρ', hR'⟩ | ⟨u₀, hu₀, c1⟩
    · cases R' with
      | nil =>
          have hu₁' := read_nil_inv hR'
          subst hu₁'
          have hρ'' : ρ = π_l := by simpa using hρ'
          rcases c2 with ⟨R, hR, _, _⟩ | ⟨hu, _⟩
          · have hp : π_l.IsPrefix π_b := by
              rw [hR, hρ'']
              exact Path.isPrefix_append _ _
            exact absurd hp h.disj.1
          · exact Or.inr (Or.inl ⟨hρ'', hu⟩)
      | cons e R' =>
          obtain ⟨i, hi, _⟩ := read_cons_inv hR'
          simp [children] at hi
    · have hpl : ¬ π_l.IsPrefix ρ := by
        rcases c1 with ⟨R, hR, hne, _⟩ | ⟨_, hd⟩
        · exact not_isPrefix_of_strict hR hne
        · exact hd.1
      exact Or.inr (Or.inr ⟨hpb, hpl, u₀, hu₀, h.combine hu₀ hu₁ c1 c2⟩)

/-- Old reads other than the ended loan and borrow survive, moved by `rF`. -/
theorem RSetup.fw (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {ρ : LLBC.Path}
    {u₀ : LLBC.Value} (hr : LLBC.EnvRead Ω ρ u₀) (hnl : u₀ ≠ resLo c ℓ v τ_l)
    (hnb : u₀ ≠ resBo c ℓ τ_b) :
    ∃ u, LLBC.EnvRead Ω' (rF π_l π_b ρ) u ∧ SkelRoot (RRel c ℓ v τ_l τ_b) u₀ u := by
  by_cases hpl : π_l.IsPrefix ρ
  · have hρ := Path.eq_append_of_isPrefix hpl
    have hR : LLBC.Read (resLo c ℓ v τ_l) (ρ.projs.drop π_l.projs.length) u₀ :=
      EnvRead.split h.hl (hρ ▸ hr)
    rcases read_resLo_inv hR with ⟨_, hu⟩ | ⟨R', hR', hv⟩
    · exact absurd hu hnl
    · rw [hρ, hR']
      have he : π_l ++ (LLBC.PathElem.loan :: R') = π_l ++ [LLBC.PathElem.loan] ++ R' := by
        rw [Path.append_assoc]
        rfl
      rw [he, rF_append, Path.append_assoc]
      exact ⟨u₀, h.newB.append (.mutBorrow rfl rfl hv), .refl rfl⟩
  · by_cases hpb : π_b.IsPrefix ρ
    · have hρ := Path.eq_append_of_isPrefix hpb
      have hR : LLBC.Read (resBo c ℓ τ_b) (ρ.projs.drop π_b.projs.length) u₀ :=
        EnvRead.split h.hb (hρ ▸ hr)
      exact absurd (read_resBo_inv hR).2 hnb
    · rw [rF_of_not hpl]
      obtain ⟨u₁, hu₁, c1⟩ := EnvWrite.read_old h.w1 hr hpl
      obtain ⟨u, hu, c2⟩ := EnvWrite.read_old h.w2 hu₁ hpb
      exact ⟨u, hu, h.combine hr hu₁ c1 c2⟩

theorem RSetup.rF_rG (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) : rF π_l π_b (rG π_l π_b ρ) = ρ := by
  apply reloc_inv
  by_cases hB : (π_b ++ [LLBC.PathElem.deref]).IsPrefix ρ
  · exact Or.inl hB
  · right
    intro hA
    have hpl := Path.isPrefix_of_append hA
    rcases h.bw hr with ⟨R, hρ, _⟩ | ⟨hρ, _⟩ | ⟨_, hpl', _⟩
    · subst hρ
      exact Path.not_isPrefix_append_of_disjoint (Path.disjoint_symm h.disj) R hpl
    · subst hρ
      exact not_snoc_isPrefix ρ _ hA
    · exact hpl' hpl

theorem RSetup.hinj (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (ρ₁ ρ₂ : LLBC.Path)
    (w₁ w₂ : LLBC.Value) (h₁ : LLBC.EnvRead Ω' ρ₁ w₁) (h₂ : LLBC.EnvRead Ω' ρ₂ w₂)
    (he : rG π_l π_b ρ₁ = rG π_l π_b ρ₂) : ρ₁ = ρ₂ := by
  have := congrArg (rF π_l π_b) he
  rwa [h.rF_rG h₁, h.rF_rG h₂] at this

theorem RSetup.eq_l (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) (he : rG π_l π_b ρ = π_l) : ρ = π_l := by
  have := h.rF_rG hr
  rw [he, rF_l] at this
  exact this.symm

theorem RSetup.eq_b (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) (he : rG π_l π_b ρ = π_b) : ρ = π_b := by
  have := h.rF_rG hr
  rw [he, h.rF_b] at this
  exact this.symm

/-- Every new read maps back along `rG` to an old read with root agreement. -/
theorem RSetup.hbwd (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (ρ' : LLBC.Path)
    (w' : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ' w') :
    ∃ w, LLBC.EnvRead Ω (rG π_l π_b ρ') w ∧ RAgree D c ℓ v τ_l τ_b w w' := by
  rcases h.bw hr with ⟨R, hρ, hR⟩ | ⟨hρ, hu⟩ | ⟨hpb, _, u₀, hu₀, hroot⟩
  · subst ρ'
    cases R with
    | nil =>
        have hw := read_nil_inv hR
        subst hw
        rw [Path.append_nil, rG_b]
        exact ⟨_, h.hb, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    | cons e R =>
        obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hR
        simp only [children, List.length_singleton, Nat.lt_one_iff] at hi hr'
        subst hi
        simp only [childPath, Option.some.injEq] at hc
        subst hc
        have he : π_b ++ (LLBC.PathElem.deref :: R) = π_b ++ [LLBC.PathElem.deref] ++ R := by
          rw [Path.append_assoc]
          rfl
        rw [he, rG_append, Path.append_assoc]
        exact ⟨w', h.hl.append (resLo_read_cons hr'), Or.inl (Or.inl (.refl rfl))⟩
  · subst ρ' hu
    rw [h.rG_l]
    exact ⟨_, h.hl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · rw [rG_of_not hpb]
    exact ⟨u₀, hu₀, Or.inl (Or.inl hroot)⟩

theorem RAgree.ops (hjl : ∀ {u u' : LLBC.Value}, RJump c ℓ v τ_l τ_b u u' → LayRel D u u') :
    AgreeOps D (RAgree D c ℓ v τ_l τ_b) where
  loan h hl := by
    rcases h with h | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).loan h hl
    · subst hw hw'
      rw [loan_resLo]
      exact hl
    · subst hw'
      cases hl
  exclusive h hl := by
    rcases h with h | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).exclusive h hl
    · subst hw'
      cases hl
    · subst hw hw'
      rw [exclusive_resBo]
      exact hl
  exclusiveLoan h hl := by
    rcases h with h | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).exclusiveLoan h hl
    · subst hw hw'
      rw [exclusiveLoan_resLo]
      exact hl
    · subst hw'
      cases hl
  shrBorrow h := by
    rcases h with h | ⟨_, hw'⟩ | ⟨_, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).shrBorrow h
    · cases hw'
    · cases hw'
  box h := by
    rcases h with h | ⟨_, hw'⟩ | ⟨_, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).box h
    · cases hw'
    · cases hw'
  shrLoan h hl := by
    rcases h with h | ⟨hw, _⟩ | ⟨hw, _⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).shrLoan h hl
    · exact absurd hw.symm resLo_ne_shrLoan
    · exact absurd hw.symm resBo_ne_shrLoan
  concreteCell h hc := by
    rcases h with h | ⟨_, hw'⟩ | ⟨hw, _⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).concreteCell h hc
    · subst hw'
      exact hc.elim
    · subst hw
      exact concrete_resBo

/-! ## Environment invariant -/

theorem RSetup.envSkel (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) :
    EnvSkel NoNode (RJump c ℓ v τ_l τ_b) Ω Ω' := by
  have hΩ₁ : EnvSkel NoNode (RJump c ℓ v τ_l τ_b) Ω Ω₁ :=
    EnvWrite.skel h.hl h.w1 (.jump (Or.inl ⟨rfl, rfl⟩))
  exact EnvWrite.skel_after (fun h => (h : False).elim)
    (fun hJ ha hb => RJump.no_reads hJ ha hb) hΩ₁ h.hb h.hb₁ h.w2 (.jump (Or.inr ⟨rfl, rfl⟩))

theorem RSetup.hwf (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (b : LLBC.Binder)
    (v' : LLBC.Value) (hm : (b, v') ∈ Ω'.bindings) : LayoutWf D v' := by
  obtain ⟨u, hu, he⟩ := elemsSkel_bindings_bwd h.envSkel hm
  exact he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b u hu)

theorem RSetup.hlinkL (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (ρ : LLBC.Path)
    (v_l v'_l : LLBC.Value) (ρ_b : LLBC.Path) (v_b : LLBC.Value) (ℓ' : LLBC.LoanId)
    (hr' : LLBC.EnvRead Ω' ρ v'_l) (hex : exclusiveLoan v'_l = some ℓ')
    (hr : LLBC.EnvRead Ω (rG π_l π_b ρ) v_l) (hag : RAgree D c ℓ v τ_l τ_b v_l v'_l)
    (hb : LLBC.EnvRead Ω ρ_b v_b) (hlink : Linked D v_l v_b) :
    ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧ Linked D v'_l v'_b := by
  have hml : v'_l = .mutLoan ℓ τ_l → ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧
      Linked D v'_l v'_b := fun he => ⟨π_b, _, h.newB, .mutLoan he rfl h.compat⟩
  rcases hag with (hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩) | ⟨_, hw'⟩ | ⟨_, hw'⟩
  · obtain ⟨ℓ₁, _, hll, heb⟩ := hlink.ids
    by_cases hne : ℓ₁ = ℓ
    · subst hne
      have hρ := h.eq_l hr' (h.inv.loanUnique _ _ _ _ ℓ₁ hr h.hl hll loan_resLo)
      subst hρ
      exact hml (LLBC.EnvRead.deterministic hr' h.newL)
    · obtain ⟨u, hu, hroot_b⟩ := h.fw hb
        (fun hx => by subst hx; rw [exclusive_resLo] at heb; cases heb)
        (fun hx => by subst hx; rw [exclusive_resBo] at heb; exact hne (Option.some.inj heb).symm)
      exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex
  · exact hml hw'
  · subst hw'
    cases hex

theorem RSetup.hlinkB (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (ρ : LLBC.Path)
    (v_b v'_b : LLBC.Value) (ρ_l : LLBC.Path) (v_l : LLBC.Value) (ℓ' : LLBC.LoanId)
    (hr' : LLBC.EnvRead Ω' ρ v'_b) (hex : exclusive v'_b = some ℓ')
    (hr : LLBC.EnvRead Ω (rG π_l π_b ρ) v_b) (hag : RAgree D c ℓ v τ_l τ_b v_b v'_b)
    (hl : LLBC.EnvRead Ω ρ_l v_l) (hlink : Linked D v_l v_b) :
    ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧ Linked D v'_l v'_b := by
  have hmb : v'_b = .mutBorrow ℓ v → ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧
      Linked D v'_l v'_b := fun he => ⟨π_l, _, h.newL, .mutLoan rfl he h.compat⟩
  rcases hag with (hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩) | ⟨_, hw'⟩ | ⟨_, hw'⟩
  · obtain ⟨ℓ₁, _, hll, heb⟩ := hlink.ids
    by_cases hne : ℓ₁ = ℓ
    · subst hne
      have hρ := h.eq_b hr' (h.inv.exclusiveUnique _ _ _ _ ℓ₁ hr h.hb heb exclusive_resBo)
      subst hρ
      exact hmb (LLBC.EnvRead.deterministic hr' h.newB)
    · obtain ⟨u, hu, hroot_l⟩ := h.fw hl
        (fun hx => by subst hx; rw [loan_resLo] at hll; exact hne (Option.some.inj hll).symm)
        (fun hx => by subst hx; rw [loan_resBo] at hll; cases hll)
      exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex
  · subst hw'
    cases hex
  · exact hmb hw'

/-- Reading through a rewritten value: either the same path in the old value,
    or a path that crosses the new borrow. -/
theorem RSetup.read_through {x x' w' : LLBC.Value} {Pi : LLBC.PathElems}
    (hs : RRel c ℓ v τ_l τ_b x x') (hr : LLBC.Read x' Pi w') :
    (∃ w, LLBC.Read x Pi w ∧ RAgree D c ℓ v τ_l τ_b w w') ∨
      (∃ P₁ X, Pi = P₁ ++ (LLBC.PathElem.deref :: X) ∧ LLBC.Read x P₁ (resBo c ℓ τ_b) ∧
        LLBC.Read v X w') := by
  induction Pi generalizing x x' with
  | nil =>
      have hw := read_nil_inv hr
      subst hw
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | hJ
      · exact Or.inl ⟨x, .base rfl rfl, Or.inl (Or.inl hroot)⟩
      · exact (hN : False).elim
      · exact Or.inl ⟨x, .base rfl rfl, Or.inr hJ⟩
  | cons e Q ih =>
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | hJ
      · obtain ⟨⟨hlen, hch⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
        obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
        have hj' : j < (children x).length := hlen ▸ hj
        have hcj' : childPath x j = some e := (hcp j).symm.trans hcj
        rcases ih (hch j hj') hr' with ⟨w, hw, hag⟩ | ⟨P₁, X, hQ, hP₁, hX⟩
        · exact Or.inl ⟨w, read_cons hj' hcj' hw, hag⟩
        · exact Or.inr ⟨e :: P₁, X, by simp [hQ], read_cons hj' hcj' hP₁, hX⟩
      · exact (hN : False).elim
      · rcases hJ with ⟨_, hx'⟩ | ⟨hx, hx'⟩
        · subst hx'
          obtain ⟨i, hi, _⟩ := read_cons_inv hr
          simp [children] at hi
        · subst hx hx'
          obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
          simp only [children, List.length_singleton, Nat.lt_one_iff] at hi hr'
          subst hi
          simp only [childPath, Option.some.injEq] at hc
          subst hc
          exact Or.inr ⟨[], Q, rfl, .base rfl rfl, hr'⟩

/-- A new current value comes from an old current value. -/
theorem RSetup.current_bwd (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {ρ : LLBC.Path}
    {v_b x' : LLBC.Value} {ℓ₁ : LLBC.LoanId} (hr : LLBC.EnvRead Ω' ρ v_b)
    (hcur : current v_b = some (ℓ₁, x')) :
    ∃ ρ₀ v₀ x, LLBC.EnvRead Ω ρ₀ v₀ ∧ current v₀ = some (ℓ₁, x) ∧ RRel c ℓ v τ_l τ_b x x' := by
  obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hr
  rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
  · obtain ⟨x, hcur', hx⟩ := hag.current hcur
    exact ⟨_, _, x, hw, hcur', hx⟩
  · subst hw'
    cases hcur
  · subst hw'
    simp only [Sim.current, Option.some.injEq, Prod.mk.injEq] at hcur
    obtain ⟨hℓ, hx⟩ := hcur
    subst hℓ hx
    exact ⟨_, _, v, h.hl, current_resLo, .refl rfl⟩

theorem pathDerefCount_deref (X : LLBC.PathElems) :
    pathDerefCount (LLBC.PathElem.deref :: X) = 1 + pathDerefCount X := by
  simp [pathDerefCount, derefCount]

theorem RSetup.hdep (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (ℓ₁ ℓ₂ : LLBC.LoanId)
    (k : Nat) (hd : BorrowDep Ω' ℓ₁ ℓ₂ k) : BorrowDep Ω ℓ₁ ℓ₂ k := by
  have hops := RAgree.ops (D := D) h.hjl
  induction hd with
  | borrow hread hcur hpath hexcl hk =>
      obtain ⟨_, _, x, hv₀, hcur', hx⟩ := h.current_bwd hread hcur
      rcases RSetup.read_through (D := D) hx hpath with ⟨w, hw, hag'⟩ | ⟨P₁, X, hPi, hP₁, hX⟩
      · exact .borrow hv₀ hcur' hw (hops.exclusive hag' hexcl) hk
      · refine .trans (.borrow hv₀ hcur' hP₁ exclusive_resBo rfl)
          (.borrow h.hl current_resLo hX hexcl rfl) ?_
        rw [hk, hPi, pathDerefCount_append, pathDerefCount_deref]
        omega
  | loan hread hcur hpath hexcl hk =>
      obtain ⟨_, _, x, hv₀, hcur', hx⟩ := h.current_bwd hread hcur
      rcases RSetup.read_through (D := D) hx hpath with ⟨w, hw, hag'⟩ | ⟨P₁, X, hPi, hP₁, hX⟩
      · exact .loan hv₀ hcur' hw (hops.exclusiveLoan hag' hexcl) hk
      · refine .trans (.borrow hv₀ hcur' hP₁ exclusive_resBo rfl)
          (.loan h.hl current_resLo hX hexcl rfl) ?_
        rw [hk, hPi, pathDerefCount_append, pathDerefCount_deref]
        omega
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem RSetup.envInv (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) : EnvInv D Ω' :=
  EnvInv.corr (RAgree.ops h.hjl) (rG π_l π_b) h.inv h.hwf h.hbwd h.hinj h.hlinkL h.hlinkB
    h.hdep

/-! ## The relation -/

/-- No new value is a reserved borrow of `ℓ`. -/
def RSide (ℓ : LLBC.LoanId) (u : LLBC.Value) : Prop :=
  (∀ τ, u ≠ .resBorrow ℓ τ) ∧ (∀ τ, u ≠ .cyclicResBorrow ℓ τ)

theorem RSetup.hside (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (ρ : LLBC.Path)
    (u : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ u) : RSide ℓ u := by
  obtain ⟨w, hw, hag⟩ := h.hbwd ρ u hr
  have hops := RAgree.ops (D := D) h.hjl
  have hno : exclusive u = some ℓ → u = .mutBorrow ℓ v := by
    intro hx
    have hρ := h.eq_b hr (h.inv.exclusiveUnique _ _ _ _ ℓ hw h.hb (hops.exclusive hag hx)
      exclusive_resBo)
    subst hρ
    exact LLBC.EnvRead.deterministic hr h.newB
  constructor
  · intro τ hu
    subst hu
    cases hno rfl
  · intro τ hu
    subst hu
    cases hno rfl

theorem RSetup.relNode (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {H : Heap}
    {σ : IdSubst} {n : Nat} {π : Path} {v_l : Value} {X X' : LLBC.Value}
    (hst : Step NoNode (RJump c ℓ v τ_l τ_b) X X') (_ : SideDeep (RSide ℓ) X')
    (hf : RelF (SkelM D H Ω' σ NoNode (RJump c ℓ v τ_l τ_b) (RSide ℓ))
      (SkelMS D H Ω' σ NoNode (RJump c ℓ v τ_l τ_b) (RSide ℓ)) D H Ω σ n π v_l X) :
    Rel D H Ω' σ n π v_l X' := by
  have hsd : SideDeep (RSide ℓ) v := SideDeep.ofEnv h.hside h.newV
  rcases hst with ⟨hN, _⟩ | hJ
  · exact (hN : False).elim
  rcases hJ with ⟨hX, hX'⟩ | ⟨hX, hX'⟩
  · subst hX hX'
    rcases hf.resLo_inv with hm | ⟨k, hm, hσ, hM, hc⟩
    · exact .zero hm
    · exact .mutLoan hm rfl hσ h.newB (hM v (.refl rfl) hsd)
        (hc.layRel (h.hjl (Or.inl ⟨rfl, rfl⟩)))
  · subst hX hX'
    rcases hf.resBo_inv with hm | ⟨k, π', τ', v_t, v_r, ρ_l, τ_f, hm, hl, hσ, hloan, hheap, hM, hc⟩
    · exact .zero hm
    · have hρ := h.inv.loanUnique _ _ _ _ ℓ hloan h.hl loan_resLo loan_resLo
      subst hρ
      have hv := resLo_inj (LLBC.EnvRead.deterministic hloan h.hl)
      subst hv
      exact .mutBorrow hm hl rfl hσ hheap (hM v_r (.refl rfl) hsd)
        (hc.layRel (h.hjl (Or.inr ⟨rfl, rfl⟩)))

theorem RSetup.rel (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {H : Heap} {σ : IdSubst}
    {n : Nat} {π : Path} {v_l : Value} {X : LLBC.Value} (hr : Rel D H Ω σ n π v_l X) :
    SkelM D H Ω' σ NoNode (RJump c ℓ v τ_l τ_b) (RSide ℓ) n π v_l X := by
  have hR : ∀ u, RRel c ℓ v τ_l τ_b u u := fun _ => .refl rfl
  have hloan_ne : ∀ {u : LLBC.Value} {ℓ' : LLBC.LoanId}, loan u = some ℓ' → ℓ' ≠ ℓ →
      u ≠ resLo c ℓ v τ_l := fun hu hne he => by
    subst he
    rw [loan_resLo] at hu
    exact hne (Option.some.inj hu).symm
  have hloan_nb : ∀ {u : LLBC.Value} {ℓ' : LLBC.LoanId}, loan u = some ℓ' →
      u ≠ resBo c ℓ τ_b := fun hu he => by
    subst he
    rw [loan_resBo] at hu
    cases hu
  refine Rel.corr (NoNode.nodeStep D) h.hjl h.hside ?_ ?_ ?_ ?_ ?_
    (fun hst hnd hf => h.relNode hst hnd hf) hr
  · intro ρ ℓ' u τ hb _
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun he => resLo_ne_mutBorrow he.symm)
      (fun he => resBo_ne_mutBorrow he.symm)
    obtain ⟨u', hu', hs'⟩ := hroot.mutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_b' τ hb _
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun he => resLo_ne_cyclicMutBorrow he.symm)
      (fun he => resBo_ne_cyclicMutBorrow he.symm)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicMutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl hs
    have hne : ℓ' ≠ ℓ := fun he => hs.1 τ (by rw [he])
    obtain ⟨w', hw', hroot⟩ := h.fw hl (hloan_ne rfl hne) (hloan_nb rfl)
    obtain ⟨u', hu', hs'⟩ := hroot.resLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl hs
    have hne : ℓ' ≠ ℓ := fun he => hs.2 τ (by rw [he])
    obtain ⟨w', hw', hroot⟩ := h.fw hl (hloan_ne rfl hne) (hloan_nb rfl)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicResLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ' ℓ' u' hl
    obtain ⟨w, hw, hag⟩ := h.hbwd ρ' _ hl
    rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
    · obtain ⟨u, hu, hs'⟩ := hag.shrLoan
      subst hu
      exact ⟨_, u, hw, hs'⟩
    · cases hw'
    · cases hw'

theorem RSetup.envRel (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {H : Heap} {σ : IdSubst}
    {m : Nat} {Ω_l : Env} (hrel : EnvRel D H Ω σ m Ω_l Ω) : EnvRel D H Ω' σ m Ω_l Ω' :=
  EnvRel.skel (fun hr => h.rel hr) hrel Ω' h.envSkel
    (fun i _ hv Q w hQ => h.hside ⟨i, Q⟩ w (.base hv hQ))

/-! ## Storage separation -/

variable {Ω_l : Env} {σ : IdSubst}

theorem RSetup.hloc (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) (ρ' : LLBC.Path) (π : Path)
    (hloc : Loc Ω_l Ω' σ ρ' π) : Loc Ω_l Ω σ (rG π_l π_b ρ') π := by
  have hops := RAgree.ops (D := D) h.hjl
  induction hloc with
  | binder hm hρ hπ =>
      subst hρ
      rw [rG_root]
      exact .binder (hm.skel_bwd h.envSkel) rfl hπ
  | loan hread hloan hσ' =>
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact .loan hw (hops.loan hag hloan) hσ'
  | @mutBorrow ρ_b ρ π ℓ' u hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      rcases hag with hag | ⟨_, hw'⟩ | ⟨hw₀, hw'⟩
      · obtain ⟨x, hx, _⟩ := hag.mutBorrow
        subst hx
        have hne : ρ_b ≠ π_b := by
          intro he
          subst he
          rw [rG_b] at hw
          exact resBo_ne_mutBorrow (LLBC.EnvRead.deterministic h.hb hw)
        rw [rG_snoc (Or.inr hne)]
        exact .mutBorrow hw hσ' rfl
      · cases hw'
      · cases hw'
        subst hw₀
        have hρ := h.eq_b hread (h.inv.exclusiveUnique _ _ _ _ ℓ hw h.hb exclusive_resBo
          exclusive_resBo)
        subst hρ
        rw [rG_self]
        exact .transparentLoan (.loan h.hl loan_resLo hσ') h.hl transparent_resLo rfl
  | @cyclicMutBorrow ρ_b ρ π ℓ' τ' u hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
      · obtain ⟨x, hx, _⟩ := hag.cyclicMutBorrow
        subst hx
        rw [rG_snoc (Or.inl (by simp))]
        exact .cyclicMutBorrow hw hσ' rfl
      · cases hw'
      · cases hw'
  | @box ρ_b ρ π b u id_block hread hσ' hρ hπ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx⟩ := hops.box hag
      subst hx
      have hne : ρ_b ≠ π_b := by
        intro he
        subst he
        cases LLBC.EnvRead.deterministic hread h.newB
      rw [rG_snoc (Or.inr hne)]
      exact .box hw hσ' rfl hπ
  | @field ρ₀ ρ₁ π₀ π₁ u i _ hread hf hρ hπ ih =>
      subst hρ hπ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have hf' : HasField w i := by
        rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
        · exact hag.hasField hf
        · subst hw'
          exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
        · subst hw'
          exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
      rw [rG_snoc (Or.inl (by simp))]
      exact .field ih hw hf' rfl rfl
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have ht' : TransparentLoan w := by
        rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
        · exact hag.transparentLoan ht
        · subst hw'
          exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
        · subst hw'
          exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
      rw [rG_snoc (Or.inl (by simp))]
      exact .transparentLoan ih hw ht' rfl

theorem RSetup.inPlaceFwd (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c) {a b : LLBC.Path}
    {Pi : PathElems} (hin : InPlace Ω a Pi b) :
    InPlace Ω' (rF π_l π_b a) Pi (rF π_l π_b b) := by
  induction hin with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | @field a b Pi Pi' u i hread hf _ hPi ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread (fun he => by subst he; exact not_hasField_resLo hf)
        (fun he => by subst he; exact not_hasField_resBo hf)
      rw [rF_snoc (Or.inl (by simp))] at ih
      exact .field hu' (hroot.hasField_fwd hf) ih hPi
  | @transparentLoan a b Pi u hread ht _ ih =>
      by_cases hu : u = resLo c ℓ v τ_l
      · subst hu
        have ha := h.inv.loanUnique _ _ _ _ ℓ hread h.hl loan_resLo loan_resLo
        subst ha
        rw [rF_self] at ih
        rw [rF_l]
        exact .mutLoan h.newL h.newB ih
      · obtain ⟨u', hu', hroot⟩ := h.fw hread hu
          (fun he => by subst he; exact not_transparent_resBo ht)
        have hne : a ≠ π_l := by
          intro he
          subst he
          exact hu (LLBC.EnvRead.deterministic hread h.hl)
        rw [rF_snoc (Or.inr hne)] at ih
        exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) ih
  | @mutLoan a ρ_b b Pi ℓ' τ w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun he => resLo_ne_mutLoan he.symm)
        (fun he => by cases c with
          | false => cases he
          | true => cases he)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun he => resLo_ne_mutBorrow he.symm)
        (fun he => resBo_ne_mutBorrow he.symm)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd (fun _ => (.refl rfl : RRel c ℓ v τ_l τ_b _ _))
      subst hw'
      rw [rF_snoc (Or.inl (by simp))] at ih
      exact .mutLoan hu₁ hu₂ ih
  | @cyclicMutLoan a ρ_b b Pi ℓ' τ τ_b' w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan
        (fun he => by cases c with
          | false => cases he
          | true => cases he)
        (fun he => by cases c with
          | false => cases he
          | true => cases he)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun he => resLo_ne_cyclicMutBorrow he.symm)
        (fun he => resBo_ne_cyclicMutBorrow he.symm)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ :=
        hroot₂.cyclicMutBorrow_fwd (fun _ => (.refl rfl : RRel c ℓ v τ_l τ_b _ _))
      subst hw'
      rw [rF_snoc (Or.inl (by simp))] at ih
      exact .cyclicMutLoan hu₁ hu₂ ih

theorem RSetup.separated (h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c)
    (hsep : Separated Ω_l Ω σ) : Separated Ω_l Ω' σ :=
  Separated.corr (RAgree.ops h.hjl) (rG π_l π_b) hsep h.hbwd
    (fun ρ' π hl => h.hloc ρ' π hl)
    (fun ρ₁ ρ₂ Pi _ _ h₁ h₂ hin => by
      have := h.inPlaceFwd hin
      rwa [h.rF_rG h₁, h.rF_rG h₂] at this)

/-! ## The reorganizations -/

/-- `Reorg-ReservedBorrow` (`c = false`) and
    `Reorg-CyclicReservedBorrow-BreakCycle` (`c = true`) preserve the simulation
    invariant. -/
theorem sim_resEnd {S : State} (hl : LLBC.EnvRead Ω π_l (resLo c ℓ v τ_l))
    (hb : LLBC.EnvRead Ω π_b (resBo c ℓ τ_b)) (hdisj : π_l.Disjoint π_b)
    (hw1 : LLBC.EnvWrite Ω π_l (.mutLoan ℓ τ_l) Ω₁) (hw2 : LLBC.EnvWrite Ω₁ π_b (.mutBorrow ℓ v) Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ, hsep, hrel⟩ := hinv
  have h : RSetup D Ω Ω₁ Ω' π_l π_b ℓ v τ_l τ_b c := ⟨henv, hl, hb, hdisj, hw1, hw2⟩
  exact ⟨h.envInv, hclosed, σ, h.separated hsep, fun n => h.envRel (hrel n)⟩

end BorrowCheck.PL.Sim

end
