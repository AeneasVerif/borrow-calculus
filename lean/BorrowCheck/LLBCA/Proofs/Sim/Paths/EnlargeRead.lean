module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

/-! # Reads across a child-preserving write

`Reorg-EnlargeCyclicSet` rewrites the two halves of a cyclic pair in turn, each
time replacing a node by a node with the same children. A read of a *leaf* (a
node without children, such as the second half `CML`/`CRB`) at another path
survives such a write. -/

namespace BorrowCheck.LLBCA

/-- A leaf read at a path other than the written one survives a write that keeps
    the children of the written node (value level). -/
theorem Write.read_leaf_fwd {src out ov nv x : Value} {P R : PathElems}
    (hr : Read src P ov) (hw : Write src P nv out)
    (hc : ∀ e, ov.childAt e = nv.childAt e) (hx : Read src R x)
    (hne : R ≠ P) (hleaf : ∀ e, x.childAt e = none) : Read out R x := by
  by_cases hPR : P <+: R
  · obtain ⟨S, rfl⟩ := hPR
    obtain ⟨m, hm, hms⟩ := hx.split
    have he := hm.det hr
    subst he
    cases S with
    | nil => exact (hne (by simp)).elim
    | cons e S =>
        obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hms
        rw [hc e] at hce
        exact hw.readback.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)
  · by_cases hRP : R <+: P
    · obtain ⟨S, rfl⟩ := hRP
      cases S with
      | nil => exact (hPR (by simp)).elim
      | cons e S =>
          obtain ⟨m, hm, hms⟩ := hr.split
          have he := hm.det hx
          subst he
          obtain ⟨c, hce, -⟩ := Read.cons_iff.mp hms
          rw [hleaf e] at hce
          cases hce
    · exact (hw.read_disjoint_value ⟨hPR, hRP⟩).mpr hx

/-- A leaf read at a path other than the written one survives a write that keeps
    the children of the written node. -/
theorem EnvWrite.read_leaf_fwd {Ω Ω' : Env} {π ρ : Path} {ov nv x : Value}
    (hr : EnvRead Ω π ov) (hw : EnvWrite Ω π nv Ω')
    (hc : ∀ e, ov.childAt e = nv.childAt e) (hx : EnvRead Ω ρ x)
    (hne : ρ ≠ π) (hleaf : ∀ e, x.childAt e = none) : EnvRead Ω' ρ x := by
  obtain ⟨hl, hrv⟩ := hr
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₀ v₁ v'
  have he : v₁ = v₀ := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  obtain ⟨hlx, hrx⟩ := hx
  rename_i root
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, hl] at hlx
    cases hlx
    have hne' : ρ.projs ≠ π.projs := by
      intro hp
      apply hne
      cases ρ
      cases π
      simp_all
    exact .base (hpos ▸ Env.lookup_update_self hl) (hwv.read_leaf_fwd hrv hc hrx hne' hleaf)
  · exact .base (by rw [Env.lookup_update_ne hpos]; exact hlx) hrx

/-- Proves `∀ e, f e = g e` for `PathElem`-indexed functions that compute by
    cases on the element. -/
theorem PathElem.forall_of_cases {α : Type} {f g : PathElem → α}
    (hderef : f .deref = g .deref) (hloan : f .loan = g .loan) (hbot : f .bot = g .bot)
    (hvar : f .var = g .var) (hcycle : f .cycle = g .cycle)
    (hfield : ∀ i, f (.field i) = g (.field i))
    (hite : f .ifThenElse = g .ifThenElse) : ∀ e, f e = g e := by
  intro e
  cases e with
  | deref => exact hderef
  | loan => exact hloan
  | bot => exact hbot
  | var => exact hvar
  | cycle => exact hcycle
  | field i => exact hfield i
  | ifThenElse => exact hite

/-- Two reads of different values are at different paths. -/
theorem EnvRead.ne_of_ne {Ω : Env} {π ρ : Path} {v w : Value}
    (hv : EnvRead Ω π v) (hw : EnvRead Ω ρ w) (hne : v ≠ w) : π ≠ ρ := by
  rintro rfl
  obtain ⟨pos, P⟩ := π
  exact hne (EnvRead.det hv hw)

/-- The second half of a mutable `Reorg-EnlargeCyclicSet` step is still read
    after the first write. -/
theorem EnvWrite.enlargeMut_loan_read {Ω Ω₁ : Env} {π_b π_l : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁) :
    EnvRead Ω₁ π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s) :=
  hw.read_leaf_fwd hb
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl) hl
    (hl.ne_of_ne hb (by simp))
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)

/-- The loan of a `Reorg-DetachDeadBorrow` step is still read after the write of the
    borrow. -/
theorem EnvWrite.detach_loan_read {Ω Ω₁ : Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α' : Lifetime} {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α₀ τ_f τs))
    (hw : EnvWrite Ω π_b (.mutBorrow ℓ α' none τ_p_0 τ_p v_c) Ω₁) :
    EnvRead Ω₁ π_l (.mutLoan vis ℓ α₀ α₀ τ_f τs) :=
  hw.read_leaf_fwd hb
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl) hl
    (hl.ne_of_ne hb (by simp))
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)

/-- The second half of a reserved `Reorg-EnlargeCyclicSet` step is still read
    after the first write. -/
theorem EnvWrite.enlargeRes_borrow_read {Ω Ω₁ : Env} {π_l π_b : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hw : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁) :
    EnvRead Ω₁ π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) :=
  hw.read_leaf_fwd hl
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl) hb
    (hb.ne_of_ne hl (by simp))
    (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)

end BorrowCheck.LLBCA
