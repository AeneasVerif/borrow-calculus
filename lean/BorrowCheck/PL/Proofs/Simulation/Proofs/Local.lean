module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Move

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Rebuilding the relation from local conditions

Every pair visited by `Rel` from a named root is a reached LLBC location `ρ`
(`Reach`) together with its PL location `π` (`Loc`), and the PL value is the
one stored at `π`. `∀ n, EnvRel` therefore follows from a local condition
`LocalOK` at every reached location: `Rel.ofLocal` rebuilds `Rel n` by
induction on `n` and, at a fixed depth, by well-founded induction on the
same-depth steps `ZStep` (fields, transparent loans, mutable loans), which are
well-founded by `EnvInv`. -/

variable {D : BC.DeclCtx} {H : Heap} {Ω : LLBC.Env} {σ : IdSubst}

/-! ## Local conditions -/

/-- The non-recursive premises of the `Rel` rule for the shape of `v_r`. -/
def LocalShape (D : BC.DeclCtx) (H : Heap) (Ω : LLBC.Env) (σ : IdSubst) (π : Path)
    (v_l : Value) : LLBC.Value → Prop
  | .lit lv => v_l = .lit lv
  | .fnPtr f τs => v_l = .fnPtr f τs
  | .tuple vs => ∃ vs_l, v_l = .tuple vs_l ∧ vs_l.length = vs.length
  | .adt T c τs vs => ∃ vs_l, v_l = .adt T c τs vs_l ∧ vs_l.length = vs.length
  | .bot τ => v_l.Compatible D τ
  | .shrLoan ℓ _ => σ.loan ℓ = some π
  | .mutLoan ℓ _ => σ.loan ℓ = some π ∧ ∃ ρ_b w, LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w)
  | .mutBorrow ℓ _ => ∃ π' τ v', v_l = .ptr π' τ ∧ σ.loan ℓ = some π' ∧ HeapRead H π' v'
  | .shrBorrow ℓ τ_r => ∃ π' τ, v_l = .ptr π' τ ∧ σ.loan ℓ = some π' ∧
      ∀ ρ_l w, LLBC.EnvRead Ω ρ_l (.shrLoan ℓ w) →
        ∃ v', HeapRead H π' v' ∧ v'.Compatible D τ_r
  | .resLoan ℓ _ _ => σ.loan ℓ = some π
  | .resBorrow ℓ τ_r => ∃ π' τ v', v_l = .ptr π' τ ∧ σ.loan ℓ = some π' ∧
      HeapRead H π' v' ∧ v'.Compatible D τ_r ∧
      ∃ ρ_l w τ_f, LLBC.EnvRead Ω ρ_l (.resLoan ℓ w τ_f)
  | .cyclicMutLoan ℓ _ => σ.loan ℓ = some π ∧
      ∃ ρ_b τ_b w, LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w)
  | .cyclicMutBorrow _ τ_r _ => v_l.Compatible D τ_r
  | .cyclicResLoan ℓ _ _ => σ.loan ℓ = some π
  | .cyclicResBorrow ℓ τ_r => ∃ π' τ v', v_l = .ptr π' τ ∧ σ.loan ℓ = some π' ∧
      HeapRead H π' v' ∧ v'.Compatible D τ_r ∧
      ∃ ρ_l τ_f w, LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f w)
  | .box b _ => ∃ id_block τ v', v_l = .ptr ⟨id_block, []⟩ τ ∧ σ.box b = some id_block ∧
      HeapRead H ⟨id_block, []⟩ v'

/-- The local condition at a related pair: layouts agree and the
    non-recursive premises of the matching `Rel` rule hold. -/
def LocalOK (D : BC.DeclCtx) (H : Heap) (Ω : LLBC.Env) (σ : IdSubst) (π : Path)
    (v_l : Value) (v_r : LLBC.Value) : Prop :=
  LayoutCompat D v_l v_r ∧ LocalShape D H Ω σ π v_l v_r

/-! ## PL reads -/

theorem _root_.BorrowCheck.PL.Read.append {v w u : Value} {P Q : PathElems} (h : Read v P w) (h' : Read w Q u) :
    Read v (P ++ Q) u := by
  induction h with
  | empty hP hw =>
      subst hP hw
      exact h'
  | fieldTuple hv hi hP _ ih =>
      subst hP
      exact .fieldTuple hv hi rfl (ih h')
  | fieldAdt hv hi hP _ ih =>
      subst hP
      exact .fieldAdt hv hi rfl (ih h')

theorem _root_.BorrowCheck.PL.HeapRead.append {π : Path} {w u : Value} {Q : PathElems} (h : HeapRead H π w)
    (h' : Read w Q u) : HeapRead H (π ++ Q) u := by
  cases h with
  | base hπ hl hr =>
      subst hπ
      exact .base rfl hl (hr.append h')

theorem _root_.BorrowCheck.PL.HeapRead.fieldTuple {π : Path} {vs : List Value} {i : Nat} (hi : i < vs.length)
    (h : HeapRead H π (.tuple vs)) : HeapRead H (π ++ [PathElem.field i]) vs[i] :=
  h.append (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.empty rfl rfl))

theorem _root_.BorrowCheck.PL.HeapRead.fieldAdt {π : Path} {T : String} {c : Nat} {τs : List BC.Value}
    {vs : List Value} {i : Nat} (hi : i < vs.length) (h : HeapRead H π (.adt T c τs vs)) :
    HeapRead H (π ++ [PathElem.field i]) vs[i] :=
  h.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.empty rfl rfl))

/-! ## Loan identifiers of an environment -/

theorem Values.loans_of_mem {w : LLBC.Value} {vs : List LLBC.Value} (hw : w ∈ vs) :
    ∀ ℓ ∈ w.loans, ℓ ∈ LLBC.Values.loans vs := by
  induction vs with
  | nil => cases hw
  | cons u us ih =>
      intro ℓ hℓ
      simp only [LLBC.Values.loans, List.mem_append]
      rcases List.mem_cons.mp hw with h | h
      · subst h
        exact .inl hℓ
      · exact .inr (ih h ℓ hℓ)

theorem Read.loans_sub {v w : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Read v P w) :
    ∀ ℓ ∈ w.loans, ℓ ∈ v.loans := by
  induction h with
  | base _ hw =>
      subst hw
      exact fun _ h => h
  | derefBox hv _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans]
      exact ih ℓ hℓ
  | mutBorrow hv _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr (ih ℓ hℓ)
  | shrLoan hv _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr (ih ℓ hℓ)
  | cyclicMutBorrow hv _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr (ih ℓ hℓ)
  | resLoan hv _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr (ih ℓ hℓ)
  | cyclicResLoan hv _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr (ih ℓ hℓ)
  | fieldTuple hv hf _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans]
      exact Values.loans_of_mem (List.mem_of_getElem? hf) ℓ (ih ℓ hℓ)
  | fieldAdt hv hf _ _ ih =>
      subst hv
      intro ℓ hℓ
      simp only [LLBC.Value.loans]
      exact Values.loans_of_mem (List.mem_of_getElem? hf) ℓ (ih ℓ hℓ)

theorem Env.lookup_mem_bindings {i : Nat} {v : LLBC.Value} (h : Ω.lookup i = some v) :
    ∃ b, (b, v) ∈ Ω.bindings := by
  unfold LLBC.Env.lookup at h
  cases he : Ω.elems[i]? with
  | none =>
      rw [he] at h
      cases h
  | some e =>
      rw [he] at h
      cases e with
      | frame => cases h
      | binding b v' =>
          cases h
          refine ⟨b, ?_⟩
          unfold LLBC.Env.bindings
          exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? he, rfl⟩

theorem EnvRead.loans_sub {ρ : LLBC.Path} {w : LLBC.Value} (h : LLBC.EnvRead Ω ρ w) :
    ∀ ℓ ∈ w.loans, ℓ ∈ Ω.loans := by
  cases h with
  | base hl hr =>
      intro ℓ hℓ
      obtain ⟨b, hb⟩ := Env.lookup_mem_bindings hl
      unfold LLBC.Env.loans
      exact List.mem_flatMap.mpr ⟨_, hb, Read.loans_sub hr ℓ hℓ⟩

theorem current_loans_sub {v_b v : LLBC.Value} {ℓ : LLBC.LoanId}
    (h : current v_b = some (ℓ, v)) : ∀ ℓ' ∈ v.loans, ℓ' ∈ v_b.loans := by
  intro ℓ' hℓ'
  cases v_b with
  | mutBorrow ℓ₀ w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr hℓ'
  | cyclicMutBorrow ℓ₀ τ w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr hℓ'
  | resLoan ℓ₀ w τ =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr hℓ'
  | cyclicResLoan ℓ₀ τ w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp only [LLBC.Value.loans, List.mem_cons]
      exact .inr hℓ'
  | lit | tuple | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrLoan
  | shrBorrow | box | adt | bot | fnPtr =>
      cases h

theorem exclusive_mem_loans {w : LLBC.Value} {ℓ : LLBC.LoanId} (h : exclusive w = some ℓ) :
    ℓ ∈ w.loans := by
  cases w with
  | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow =>
      cases h
      simp [LLBC.Value.loans]
  | lit | tuple | mutLoan | cyclicMutLoan | resLoan | cyclicResLoan | shrLoan
  | shrBorrow | box | adt | bot | fnPtr =>
      cases h

theorem exclusiveLoan_mem_loans {w : LLBC.Value} {ℓ : LLBC.LoanId}
    (h : exclusiveLoan w = some ℓ) : ℓ ∈ w.loans := by
  cases w with
  | mutLoan | cyclicMutLoan | resLoan | cyclicResLoan =>
      cases h
      simp [LLBC.Value.loans]
  | lit | tuple | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow | shrLoan
  | shrBorrow | box | adt | bot | fnPtr =>
      cases h

theorem BorrowDep.target_mem {ℓ ℓ' : LLBC.LoanId} {k : Nat} (h : BorrowDep Ω ℓ ℓ' k) :
    ℓ' ∈ Ω.loans := by
  induction h with
  | borrow hb hc hr hw _ =>
      exact EnvRead.loans_sub hb _ (current_loans_sub hc _
        (Read.loans_sub hr _ (exclusive_mem_loans hw)))
  | loan hb hc hr hw _ =>
      exact EnvRead.loans_sub hb _ (current_loans_sub hc _
        (Read.loans_sub hr _ (exclusiveLoan_mem_loans hw)))
  | trans _ _ _ _ ih₂ => exact ih₂

/-! ## Same-depth steps are well-founded -/

/-- `ZStep Ω ρ' ρ`: `ρ'` is a zero-weight successor of `ρ`: a field, the
    content of a transparent loan, or the content of the borrow of a (cyclic)
    mutable loan. Except for cyclic mutable loans, these are the steps of `Rel`
    that keep the depth. -/
inductive ZStep (Ω : LLBC.Env) : LLBC.Path → LLBC.Path → Prop where
  | field : ∀ {ρ ρ' : LLBC.Path} {v : LLBC.Value} {i : Nat},
      LLBC.EnvRead Ω ρ v → HasField v i → ρ' = ρ ++ [LLBC.PathElem.field i] → ZStep Ω ρ' ρ
  | loan : ∀ {ρ ρ' : LLBC.Path} {v : LLBC.Value},
      LLBC.EnvRead Ω ρ v → TransparentLoan v → ρ' = ρ ++ [LLBC.PathElem.loan] → ZStep Ω ρ' ρ
  | mutLoan : ∀ {ρ ρ_b ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {τ : BC.Value} {w : LLBC.Value},
      LLBC.EnvRead Ω ρ (.mutLoan ℓ τ) → LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) →
      ρ' = ρ_b ++ [LLBC.PathElem.deref] → ZStep Ω ρ' ρ
  | cyclicMutLoan : ∀ {ρ ρ_b ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {τ τ_b : BC.Value}
      {w : LLBC.Value},
      LLBC.EnvRead Ω ρ (.cyclicMutLoan ℓ τ) → LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      ρ' = ρ_b ++ [LLBC.PathElem.cycle] → ZStep Ω ρ' ρ

/-- Zero-weight dependencies, oriented as a well-founded relation. -/
def Dep0 (Ω : LLBC.Env) (ℓ₁ ℓ : LLBC.LoanId) : Prop := BorrowDep Ω ℓ ℓ₁ 0

theorem dep0_wf (henv : EnvInv D Ω) : WellFounded (Dep0 Ω) := by
  classical
  let m : LLBC.LoanId → Nat := fun ℓ =>
    (Ω.loans.toFinset.filter (fun ℓ' => BorrowDep Ω ℓ ℓ' 0)).card
  refine Subrelation.wf (r := InvImage (· < ·) m) ?_ (InvImage.wf m wellFounded_lt)
  intro ℓ₁ ℓ h
  show m ℓ₁ < m ℓ
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨ℓ₁, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h.target_mem, h⟩
    · intro hmem
      have := henv.acyclic ℓ₁ 0 (Finset.mem_filter.mp hmem).2
      exact absurd this (Nat.lt_irrefl 0)
  · intro x hx
    obtain ⟨hxm, hx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxm, .trans h hx rfl⟩

/-- Accessibility of every location of a region closed under fields and
    transparent loans, given accessibility of the targets of its mutable
    loans. -/
theorem acc_region (S : LLBC.Path → Prop)
    (hfield : ∀ ρ v i, S ρ → LLBC.EnvRead Ω ρ v → HasField v i →
      S (ρ ++ [LLBC.PathElem.field i]))
    (hloan : ∀ ρ v, S ρ → LLBC.EnvRead Ω ρ v → TransparentLoan v →
      S (ρ ++ [LLBC.PathElem.loan]))
    (hjump : ∀ ρ ρ_b ℓ τ w, S ρ → LLBC.EnvRead Ω ρ (.mutLoan ℓ τ) →
      LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) → Acc (ZStep Ω) (ρ_b ++ [LLBC.PathElem.deref]))
    (hcjump : ∀ ρ ρ_b ℓ τ τ_b w, S ρ → LLBC.EnvRead Ω ρ (.cyclicMutLoan ℓ τ) →
      LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      Acc (ZStep Ω) (ρ_b ++ [LLBC.PathElem.cycle])) :
    ∀ ρ, S ρ → Acc (ZStep Ω) ρ := by
  have key : ∀ s ρ v, S ρ → LLBC.EnvRead Ω ρ v → sizeOf v < s → Acc (ZStep Ω) ρ := by
    intro s
    induction s with
    | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih =>
        intro ρ v hS hv hs
        refine .intro ρ fun y hy => ?_
        cases hy with
        | @field _ _ _ i hr hf hy =>
            subst hy
            cases LLBC.EnvRead.deterministic hv hr
            rcases hf with ⟨vs, hvs, hi⟩ | ⟨T, c, τs, vs, hvs, hi⟩
            · subst hvs
              have hlt : sizeOf (vs[i]'hi) < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
              refine ih _ (vs[i]'hi) (hfield _ _ _ hS hr (.inl ⟨vs, rfl, hi⟩))
                (hr.append (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))) ?_
              simp only [LLBC.Value.tuple.sizeOf_spec] at hs
              omega
            · subst hvs
              have hlt : sizeOf (vs[i]'hi) < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
              refine ih _ (vs[i]'hi) (hfield _ _ _ hS hr (.inr ⟨T, c, τs, vs, rfl, hi⟩))
                (hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))) ?_
              simp only [LLBC.Value.adt.sizeOf_spec] at hs
              omega
        | loan hr ht hy =>
            subst hy
            cases LLBC.EnvRead.deterministic hv hr
            rcases ht with ⟨ℓ, w, hw⟩ | ⟨ℓ, w, τ, hw⟩ | ⟨ℓ, τ, w, hw⟩
            · subst hw
              refine ih _ w (hloan _ _ hS hr (.inl ⟨ℓ, w, rfl⟩))
                (hr.append (.shrLoan rfl rfl (.base rfl rfl))) ?_
              simp only [LLBC.Value.shrLoan.sizeOf_spec] at hs
              omega
            · subst hw
              refine ih _ w (hloan _ _ hS hr (.inr (.inl ⟨ℓ, w, τ, rfl⟩)))
                (hr.append (.resLoan rfl rfl (.base rfl rfl))) ?_
              simp only [LLBC.Value.resLoan.sizeOf_spec] at hs
              omega
            · subst hw
              refine ih _ w (hloan _ _ hS hr (.inr (.inr ⟨ℓ, τ, w, rfl⟩)))
                (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl))) ?_
              simp only [LLBC.Value.cyclicResLoan.sizeOf_spec] at hs
              omega
        | mutLoan hr hb hy =>
            subst hy
            exact hjump _ _ _ _ _ hS hr hb
        | cyclicMutLoan hr hb hy =>
            subst hy
            exact hcjump _ _ _ _ _ _ hS hr hb
  intro ρ hS
  by_cases hex : ∃ v, LLBC.EnvRead Ω ρ v
  · obtain ⟨v, hv⟩ := hex
    exact key _ ρ v hS hv (Nat.lt_succ_self _)
  · refine .intro ρ fun y hy => ?_
    cases hy with
    | field hr => exact absurd ⟨_, hr⟩ hex
    | loan hr => exact absurd ⟨_, hr⟩ hex
    | mutLoan hr => exact absurd ⟨_, hr⟩ hex
    | cyclicMutLoan hr => exact absurd ⟨_, hr⟩ hex

/-- The zero-weight region below a borrow content `ρ_c`. -/
def ZRegion (ρ_c : LLBC.Path) (ρ : LLBC.Path) : Prop :=
  ∃ X, ρ = ρ_c ++ X ∧ pathDerefCount X = 0

theorem ZRegion.self (ρ_c : LLBC.Path) : ZRegion ρ_c ρ_c := ⟨[], by rw [Sim.Path.append_nil], rfl⟩

theorem ZRegion.snoc {ρ_c ρ : LLBC.Path} {e : LLBC.PathElem} (h : ZRegion ρ_c ρ)
    (he : derefCount e = 0) : ZRegion ρ_c (ρ ++ [e]) := by
  obtain ⟨X, rfl, hX⟩ := h
  refine ⟨X ++ [e], by rw [Sim.Path.append_assoc], ?_⟩
  rw [pathDerefCount_append, hX]
  simpa [pathDerefCount] using he

theorem ZStep.wf (henv : EnvInv D Ω) : WellFounded (ZStep Ω) := by
  have hA : ∀ ℓ, (∀ ρ_b w, LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) →
        Acc (ZStep Ω) (ρ_b ++ [LLBC.PathElem.deref])) ∧
      (∀ ρ_b τ_b w, LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
        Acc (ZStep Ω) (ρ_b ++ [LLBC.PathElem.cycle])) := by
    intro ℓ
    induction ℓ using (dep0_wf henv).induction with
    | _ ℓ ih =>
        have hreg : ∀ (ρ_c : LLBC.Path) (w : LLBC.Value) (v_b : LLBC.Value) (ρ_b : LLBC.Path),
            LLBC.EnvRead Ω ρ_b v_b → current v_b = some (ℓ, w) →
            (∀ R x, LLBC.EnvRead Ω (ρ_c ++ R) x → LLBC.Read w R x) →
            Acc (ZStep Ω) ρ_c := by
          intro ρ_c w v_b ρ_b hb hcur hsplit
          refine acc_region (ZRegion ρ_c) (fun _ _ _ h _ _ => h.snoc rfl)
            (fun _ _ h _ _ => h.snoc rfl) ?_ ?_ _ (ZRegion.self ρ_c)
          · rintro ρ ρ_b' ℓ₁ τ w₁ ⟨X, rfl, hX⟩ hml hb'
            exact (ih ℓ₁ (.loan hb hcur (hsplit _ _ hml) rfl hX.symm)).1 ρ_b' w₁ hb'
          · rintro ρ ρ_b' ℓ₁ τ τ_b w₁ ⟨X, rfl, hX⟩ hml hb'
            exact (ih ℓ₁ (.loan hb hcur (hsplit _ _ hml) rfl hX.symm)).2 ρ_b' τ_b w₁ hb'
        constructor
        · intro ρ_b w hb
          have hw : LLBC.EnvRead Ω (ρ_b ++ [LLBC.PathElem.deref]) w :=
            hb.append (.mutBorrow rfl rfl (.base rfl rfl))
          exact hreg _ w _ ρ_b hb rfl (fun _ _ hx => EnvRead.split hw hx)
        · intro ρ_b τ_b w hb
          have hw : LLBC.EnvRead Ω (ρ_b ++ [LLBC.PathElem.cycle]) w :=
            hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
          exact hreg _ w _ ρ_b hb rfl (fun _ _ hx => EnvRead.split hw hx)
  refine ⟨fun ρ => acc_region (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun _ ρ_b ℓ _ w _ _ hb => (hA ℓ).1 ρ_b w hb)
    (fun _ ρ_b ℓ _ τ_b w _ _ hb => (hA ℓ).2 ρ_b τ_b w hb) ρ trivial⟩

/-! ## The relation from local conditions -/

theorem Rel.ofLocal {Ω_l : Env} (henv : EnvInv D Ω)
    (hloc : ∀ ρ π, Reach Ω ρ → Loc Ω_l Ω σ ρ π →
      ∃ v_r v_l, LLBC.EnvRead Ω ρ v_r ∧ HeapRead H π v_l ∧ LocalOK D H Ω σ π v_l v_r) :
    ∀ n ρ π v_r v_l, Reach Ω ρ → Loc Ω_l Ω σ ρ π → LLBC.EnvRead Ω ρ v_r →
      HeapRead H π v_l → Rel D H Ω σ n π v_l v_r := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ => .zero rfl
  | succ n ih =>
      intro ρ
      induction (ZStep.wf henv).apply ρ with
      | intro ρ _ ihz =>
          intro π v_r v_l hreach hloc' hr hl
          obtain ⟨v_r', v_l', hr', hl', hlc, hshape⟩ := hloc ρ π hreach hloc'
          cases LLBC.EnvRead.deterministic hr' hr
          cases HeapRead.deterministic hl' hl
          cases v_r with
          | lit lv => exact .literal rfl hshape rfl hlc
          | fnPtr f τs => exact .fnPtr rfl hshape rfl hlc
          | tuple vs =>
              obtain ⟨vs_l, hvl, hlen⟩ := hshape
              subst hvl
              refine .tuple rfl rfl rfl hlen (fun i hi => ?_) hlc
              have hi' : i < vs.length := hlen ▸ hi
              have hf : HasField (.tuple vs) i := .inl ⟨vs, rfl, hi'⟩
              have hrd : LLBC.Read (.tuple vs) [.field i] vs[i] :=
                .fieldTuple rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)
              exact ihz _ (.field hr hf rfl) _ _ _ (.child hreach hr hrd (by simp) rfl)
                (.field hloc' hr hf rfl rfl) (hr.append hrd) (hl.fieldTuple hi)
          | adt T c τs vs =>
              obtain ⟨vs_l, hvl, hlen⟩ := hshape
              subst hvl
              refine .adt rfl rfl rfl hlen (fun i hi => ?_) hlc
              have hi' : i < vs.length := hlen ▸ hi
              have hf : HasField (.adt T c τs vs) i := .inr ⟨T, c, τs, vs, rfl, hi'⟩
              have hrd : LLBC.Read (.adt T c τs vs) [.field i] vs[i] :=
                .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)
              exact ihz _ (.field hr hf rfl) _ _ _ (.child hreach hr hrd (by simp) rfl)
                (.field hloc' hr hf rfl rfl) (hr.append hrd) (hl.fieldAdt hi)
          | bot τ => exact .bottom rfl rfl hshape hlc
          | shrLoan ℓ w =>
              have ht : TransparentLoan (.shrLoan ℓ w) := .inl ⟨ℓ, w, rfl⟩
              have hrd : LLBC.Read (.shrLoan ℓ w) [.loan] w := .shrLoan rfl rfl (.base rfl rfl)
              exact .shrLoan rfl rfl hshape (ihz _ (.loan hr ht rfl) _ _ _
                (.child hreach hr hrd (by simp) rfl) (.transparentLoan hloc' hr ht rfl)
                (hr.append hrd) hl) hlc
          | resLoan ℓ w τ =>
              have ht : TransparentLoan (.resLoan ℓ w τ) := .inr (.inl ⟨ℓ, w, τ, rfl⟩)
              have hrd : LLBC.Read (.resLoan ℓ w τ) [.loan] w := .resLoan rfl rfl (.base rfl rfl)
              exact .resLoan rfl rfl hshape (ihz _ (.loan hr ht rfl) _ _ _
                (.child hreach hr hrd (by simp) rfl) (.transparentLoan hloc' hr ht rfl)
                (hr.append hrd) hl) hlc
          | cyclicResLoan ℓ τ w =>
              have ht : TransparentLoan (.cyclicResLoan ℓ τ w) := .inr (.inr ⟨ℓ, τ, w, rfl⟩)
              have hrd : LLBC.Read (.cyclicResLoan ℓ τ w) [.loan] w :=
                .cyclicResLoan rfl rfl (.base rfl rfl)
              exact .cyclicResLoan rfl rfl hshape (ihz _ (.loan hr ht rfl) _ _ _
                (.child hreach hr hrd (by simp) rfl) (.transparentLoan hloc' hr ht rfl)
                (hr.append hrd) hl) hlc
          | mutLoan ℓ τ =>
              obtain ⟨hσ, ρ_b, w, hb⟩ := hshape
              exact .mutLoan rfl rfl hσ hb (ihz _ (.mutLoan hr hb rfl) _ _ _
                (.mutLoan hreach hr hb rfl) (.mutBorrow hb hσ rfl)
                (hb.append (.mutBorrow rfl rfl (.base rfl rfl))) hl) hlc
          | cyclicMutLoan ℓ τ =>
              obtain ⟨hσ, ρ_b, τ_b, w, hb⟩ := hshape
              exact .cyclicMutLoan rfl rfl hσ hb (ih _ _ _ _ (.cyclicMutLoan hreach hr hb rfl)
                (.cyclicMutBorrow hb hσ rfl)
                (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hl) hlc
          | cyclicMutBorrow ℓ τ w => exact .cyclicMutBorrow rfl rfl hshape hlc
          | mutBorrow ℓ w =>
              obtain ⟨π', τ, v', hvl, hσ, hread⟩ := hshape
              have hrd : LLBC.Read (.mutBorrow ℓ w) [.deref] w := .mutBorrow rfl rfl (.base rfl rfl)
              exact .mutBorrow rfl hvl rfl hσ hread (ih _ _ _ _
                (.child hreach hr hrd (by simp) rfl) (.mutBorrow hr hσ rfl) (hr.append hrd)
                hread) hlc
          | box b w =>
              obtain ⟨id_block, τ, v', hvl, hσ, hread⟩ := hshape
              have hrd : LLBC.Read (.box b w) [.deref] w := .derefBox rfl rfl (.base rfl rfl)
              exact .box rfl hvl rfl hσ hread (ih _ _ _ _
                (.child hreach hr hrd (by simp) rfl) (.box hr hσ rfl rfl) (hr.append hrd)
                hread) hlc
          | shrBorrow ℓ τ_r =>
              obtain ⟨π', τ, hvl, hσ, htgt⟩ := hshape
              refine .shrBorrow rfl hvl rfl hσ (fun ρ_l w hsl => ?_) hlc
              obtain ⟨v', hread, hcomp⟩ := htgt ρ_l w hsl
              exact .intro hread hcomp (ih _ _ _ _ (.shrBorrow hreach hr hsl rfl)
                (.transparentLoan (.loan hsl rfl hσ) hsl (.inl ⟨ℓ, w, rfl⟩) rfl)
                (hsl.append (.shrLoan rfl rfl (.base rfl rfl))) hread)
          | resBorrow ℓ τ_r =>
              obtain ⟨π', τ, v', hvl, hσ, hread, hcomp, ρ_l, w, τ_f, hrl⟩ := hshape
              exact .resBorrow rfl hvl rfl hσ hrl hread hcomp (ih _ _ _ _
                (.resBorrow hreach hr hrl rfl)
                (.transparentLoan (.loan hrl rfl hσ) hrl (.inr (.inl ⟨ℓ, w, τ_f, rfl⟩)) rfl)
                (hrl.append (.resLoan rfl rfl (.base rfl rfl))) hread) hlc
          | cyclicResBorrow ℓ τ_r =>
              obtain ⟨π', τ, v', hvl, hσ, hread, hcomp, ρ_l, τ_f, w, hrl⟩ := hshape
              exact .cyclicResBorrow rfl hvl rfl hσ hrl hread hcomp (ih _ _ _ _
                (.cyclicResBorrow hreach hr hrl rfl)
                (.transparentLoan (.loan hrl rfl hσ) hrl (.inr (.inr ⟨ℓ, τ_f, w, rfl⟩)) rfl)
                (hrl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hread) hlc

/-! ## Aligned environments -/

/-- The binding structure required by `EnvRel`: frames match frames, named
    bindings match named bindings of the same name, and anonymous LLBC
    bindings are skipped. -/
inductive Aligned : Env → List LLBC.EnvElem → Prop where
  | nil : ∀ {Ω_l : Env} {es : List LLBC.EnvElem}, Ω_l = [] → es = [] → Aligned Ω_l es
  | frame : ∀ {Ω_l Ω'_l : Env} {es es' : List LLBC.EnvElem},
      Aligned Ω_l es → Ω'_l = .frame :: Ω_l → es' = .frame :: es → Aligned Ω'_l es'
  | binder : ∀ {Ω_l Ω'_l : Env} {es es' : List LLBC.EnvElem} {x : String}
      {id_block : BlockId} {v : LLBC.Value},
      Aligned Ω_l es → Ω'_l = .binding x id_block :: Ω_l →
      es' = .binding (.named x) v :: es → Aligned Ω'_l es'
  | anon : ∀ {Ω_l : Env} {es es' : List LLBC.EnvElem} {v : LLBC.Value},
      Aligned Ω_l es → es' = .binding .anon v :: es → Aligned Ω_l es'

theorem EnvRel.aligned {n : Nat} {Ω_l : Env} {Ω_r : LLBC.Env}
    (h : EnvRel D H Ω σ (n + 1) Ω_l Ω_r) : Aligned Ω_l Ω_r.elems := by
  generalize hm : n + 1 = m at h
  induction h generalizing n with
  | envZero hz => omega
  | empty _ hl hr =>
      subst hl hr
      exact .nil rfl rfl
  | frame _ hl hr _ ih =>
      subst hl hr
      exact .frame (ih rfl) rfl rfl
  | binder _ hl hr _ _ _ ih =>
      subst hl hr
      exact .binder (ih rfl) rfl rfl
  | anon _ hr _ ih =>
      subst hr
      exact .anon (ih rfl) rfl

theorem EnvRel.ofAligned {Ω_l : Env} {es : List LLBC.EnvElem} (h : Aligned Ω_l es)
    (hroot : ∀ x id_block i, MatchedBinder x id_block Ω_l es i →
      ∃ v_r v_l, es[i]? = some (.binding (.named x) v_r) ∧
        HeapRead H ⟨id_block, []⟩ v_l ∧ ∀ n, Rel D H Ω σ n ⟨id_block, []⟩ v_l v_r) :
    ∀ n, EnvRel D H Ω σ n Ω_l ⟨es⟩ := by
  induction h with
  | nil hl he =>
      subst hl he
      intro n
      cases n with
      | zero => exact .envZero rfl
      | succ n => exact .empty rfl rfl rfl
  | @frame Ω_l Ω'_l es es' _ hl he ih =>
      subst hl he
      have ih' := ih fun x id_block i hm => by
        obtain ⟨v_r, v_l, hget, hread, hrel⟩ := hroot x id_block (i + 1) (.frame rfl rfl hm rfl)
        exact ⟨v_r, v_l, by simpa using hget, hread, hrel⟩
      intro n
      cases n with
      | zero => exact .envZero rfl
      | succ n => exact .frame rfl rfl rfl (ih' (n + 1))
  | @binder Ω_l Ω'_l es es' x id_block v _ hl he ih =>
      subst hl he
      have ih' := ih fun y id' i hm => by
        obtain ⟨v_r, v_l, hget, hread, hrel⟩ := hroot y id' (i + 1) (.binder rfl rfl hm rfl)
        exact ⟨v_r, v_l, by simpa using hget, hread, hrel⟩
      obtain ⟨v_r, v_l, hget, hread, hrel⟩ := hroot x id_block 0 (.here rfl rfl rfl)
      simp only [List.getElem?_cons_zero, Option.some.injEq, LLBC.EnvElem.binding.injEq,
        true_and] at hget
      subst hget
      intro n
      cases n with
      | zero => exact .envZero rfl
      | succ n => exact .binder rfl rfl rfl hread (hrel (n + 1)) (ih' (n + 1))
  | @anon Ω_l es es' v _ he ih =>
      subst he
      have ih' := ih fun y id' i hm => by
        obtain ⟨v_r, v_l, hget, hread, hrel⟩ := hroot y id' (i + 1) (.anon rfl hm rfl)
        exact ⟨v_r, v_l, by simpa using hget, hread, hrel⟩
      intro n
      cases n with
      | zero => exact .envZero rfl
      | succ n => exact .anon rfl rfl (ih' (n + 1))

/-- `∀ n, EnvRel` from the local conditions at every reached location. -/
theorem EnvRel.ofLocal {Ω_l : Env} (henv : EnvInv D Ω) (hal : Aligned Ω_l Ω.elems)
    (hloc : ∀ ρ π, Reach Ω ρ → Loc Ω_l Ω σ ρ π →
      ∃ v_r v_l, LLBC.EnvRead Ω ρ v_r ∧ HeapRead H π v_l ∧ LocalOK D H Ω σ π v_l v_r) :
    ∀ n, EnvRel D H Ω σ n Ω_l Ω := by
  have h := EnvRel.ofAligned (H := H) (Ω := Ω) (σ := σ) hal fun x id_block i hm => by
    obtain ⟨v, hget⟩ := hm.get
    have hreach : Reach Ω ⟨i, []⟩ := .root hget rfl
    have hl : Loc Ω_l Ω σ ⟨i, []⟩ ⟨id_block, []⟩ := .binder hm rfl rfl
    obtain ⟨v_r, v_l, hr, hh, _⟩ := hloc _ _ hreach hl
    cases envRead_root hget hr
    exact ⟨_, v_l, hget, hh, fun n => Rel.ofLocal henv hloc n _ _ _ _ hreach hl hr hh⟩
  exact h

/-! ## Local conditions of a related state -/

theorem Rel.localOK {n : Nat} {π : Path} {v_l : Value} {v_r : LLBC.Value}
    (h : Rel D H Ω σ (n + 1) π v_l v_r) : LocalOK D H Ω σ π v_l v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | literal _ hl hr hc =>
      subst hr
      exact ⟨hc, hl⟩
  | fnPtr _ hl hr hc =>
      subst hr
      exact ⟨hc, hl⟩
  | tuple _ hl hr hlen _ hc =>
      subst hr
      exact ⟨hc, _, hl, hlen⟩
  | adt _ hl hr hlen _ hc =>
      subst hr
      exact ⟨hc, _, hl, hlen⟩
  | bottom _ hr hcomp hc =>
      subst hr
      exact ⟨hc, hcomp⟩
  | shrLoan _ hr hσ _ hc =>
      subst hr
      exact ⟨hc, hσ⟩
  | mutLoan _ hr hσ hb _ hc =>
      subst hr
      exact ⟨hc, hσ, _, _, hb⟩
  | mutBorrow _ hl hr hσ hread _ hc =>
      subst hr
      exact ⟨hc, _, _, _, hl, hσ, hread⟩
  | shrBorrow _ hl hr hσ htgt hc =>
      subst hr
      refine ⟨hc, _, _, hl, hσ, fun ρ_l w hsl => ?_⟩
      obtain ⟨v', hread, hcomp, _⟩ := (htgt ρ_l w hsl).elim
      exact ⟨v', hread, hcomp⟩
  | resLoan _ hr hσ _ hc =>
      subst hr
      exact ⟨hc, hσ⟩
  | resBorrow _ hl hr hσ hloan hread hcomp _ hc =>
      subst hr
      exact ⟨hc, _, _, _, hl, hσ, hread, hcomp, _, _, _, hloan⟩
  | cyclicMutLoan _ hr hσ hb _ hc =>
      subst hr
      exact ⟨hc, hσ, _, _, _, hb⟩
  | cyclicMutBorrow _ hr hcomp hc =>
      subst hr
      exact ⟨hc, hcomp⟩
  | cyclicResLoan _ hr hσ _ hc =>
      subst hr
      exact ⟨hc, hσ⟩
  | cyclicResBorrow _ hl hr hσ hloan hread hcomp _ hc =>
      subst hr
      exact ⟨hc, _, _, _, hl, hσ, hread, hcomp, _, _, _, hloan⟩
  | box _ hl hr hσ hread _ hc =>
      subst hr
      exact ⟨hc, _, _, _, hl, hσ, hread⟩

theorem Rel.resBorrow_full {n : Nat} {π : Path} {v_l : Value} {ℓ : LLBC.LoanId}
    {τ_r : BC.Value} (h : Rel D H Ω σ (n + 1) π v_l (.resBorrow ℓ τ_r)) :
    ∃ π' τ_l τ_f v_t v_r ρ_l, v_l = .ptr π' τ_l ∧ σ.loan ℓ = some π' ∧
      LLBC.EnvRead Ω ρ_l (.resLoan ℓ v_r τ_f) ∧ HeapRead H π' v_t ∧
      v_t.Compatible D τ_r ∧ Rel D H Ω σ n π' v_t v_r := by
  cases h with
  | zero hm => exact absurd hm (Nat.succ_ne_zero n)
  | resBorrow hm hl hr hσ hloan hread hcompat hrel _ =>
      cases hr
      cases Nat.succ.inj hm
      exact ⟨_, _, _, _, _, _, hl, hσ, hloan, hread, hcompat, hrel⟩
  | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr
  | mutLoan _ hr | mutBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | box _ _ hr | cyclicResBorrow _ _ hr
  | shrBorrow _ _ hr =>
      cases hr

theorem EnvRel.matched_rel' {m : Nat} {Ω_l : Env} {Ω_r : LLBC.Env}
    (h : EnvRel D H Ω σ m Ω_l Ω_r) (hpos : 0 < m) {x : String} {id_block : BlockId} {i : Nat}
    (hm : MatchedBinder x id_block Ω_l Ω_r.elems i) :
    ∃ v_r v_l, Ω_r.elems[i]? = some (.binding (.named x) v_r) ∧
      HeapRead H ⟨id_block, []⟩ v_l ∧ Rel D H Ω σ m ⟨id_block, []⟩ v_l v_r := by
  induction h generalizing i with
  | envZero hz => omega
  | empty _ hl hr =>
      subst hl hr
      cases hm with
      | here _ h2 => cases h2
      | frame _ h2 => cases h2
      | binder _ h2 => cases h2
      | anon h2 => cases h2
  | frame hm₀ hl hr _ ih =>
      subst hl hr hm₀
      cases hm with
      | here h1 => cases h1
      | frame h1 h2 hm' hi =>
          cases h1
          cases h2
          subst hi
          obtain ⟨v_r, v_l, hget, hread, hrel⟩ := ih (Nat.succ_pos _) hm'
          exact ⟨v_r, v_l, by simpa [LLBC.Env.pushFrame] using hget, hread, hrel⟩
      | binder h1 => cases h1
      | anon h2 => cases h2
  | binder hm₀ hl hr hread hrel _ ih =>
      subst hl hr hm₀
      cases hm with
      | here h1 h2 hi =>
          cases h1
          cases h2
          subst hi
          exact ⟨_, _, rfl, hread, hrel⟩
      | frame h1 => cases h1
      | binder h1 h2 hm' hi =>
          cases h1
          cases h2
          subst hi
          obtain ⟨v_r, v_l, hget, hread', hrel'⟩ := ih (Nat.succ_pos _) hm'
          exact ⟨v_r, v_l, by simpa [LLBC.Env.cons] using hget, hread', hrel'⟩
      | anon h2 => cases h2
  | anon hm₀ hr _ ih =>
      subst hr hm₀
      cases hm with
      | here _ h2 => cases h2
      | frame _ h2 => cases h2
      | binder _ h2 => cases h2
      | anon h2 hm' hi =>
          cases h2
          subst hi
          obtain ⟨v_r, v_l, hget, hread, hrel⟩ := ih (Nat.succ_pos _) hm'
          exact ⟨v_r, v_l, by simpa [LLBC.Env.cons] using hget, hread, hrel⟩

theorem EnvRel.matched_rel {n : Nat} {Ω_l : Env} {Ω_r : LLBC.Env}
    (h : EnvRel D H Ω σ (n + 1) Ω_l Ω_r) {x : String} {id_block : BlockId} {i : Nat}
    (hm : MatchedBinder x id_block Ω_l Ω_r.elems i) :
    ∃ v_r v_l, Ω_r.elems[i]? = some (.binding (.named x) v_r) ∧
      HeapRead H ⟨id_block, []⟩ v_l ∧ Rel D H Ω σ (n + 1) ⟨id_block, []⟩ v_l v_r :=
  h.matched_rel' (Nat.succ_pos n) hm

theorem Aligned.matched {Ω_l : Env} {es : List LLBC.EnvElem} (h : Aligned Ω_l es)
    {i : Nat} {x : String} {v : LLBC.Value} (hget : es[i]? = some (.binding (.named x) v)) :
    ∃ id_block, MatchedBinder x id_block Ω_l es i := by
  induction h generalizing i with
  | nil _ he =>
      subst he
      cases hget
  | frame _ hl he ih =>
      subst hl he
      cases i with
      | zero => cases hget
      | succ i =>
          obtain ⟨id_block, hm⟩ := ih (by simpa using hget)
          exact ⟨id_block, .frame rfl rfl hm rfl⟩
  | binder _ hl he ih =>
      subst hl he
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, LLBC.EnvElem.binding.injEq,
            BC.Binder.named.injEq] at hget
          obtain ⟨rfl, -⟩ := hget
          exact ⟨_, .here rfl rfl rfl⟩
      | succ i =>
          obtain ⟨id_block, hm⟩ := ih (by simpa using hget)
          exact ⟨id_block, .binder rfl rfl hm rfl⟩
  | anon _ he ih =>
      subst he
      cases i with
      | zero => simp at hget
      | succ i =>
          obtain ⟨id_block, hm⟩ := ih (by simpa using hget)
          exact ⟨id_block, .anon rfl hm rfl⟩

/-- Every reached location of a related state has a PL location at which its
    value is related at every depth. -/
theorem Reach.relLoc {Ω_l : Env} (henv : EnvInv D Ω) (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω)
    {ρ : LLBC.Path} (h : Reach Ω ρ) :
    ∃ π v_r v_l, Loc Ω_l Ω σ ρ π ∧ LLBC.EnvRead Ω ρ v_r ∧ HeapRead H π v_l ∧
      ∀ n, Rel D H Ω σ n π v_l v_r := by
  induction h with
  | @root ρ i x v hget hρ =>
      subst hρ
      obtain ⟨id_block, hm⟩ := (hrel 1).aligned.matched hget
      obtain ⟨v_r, v_l, hget', hread, _⟩ := (hrel 1).matched_rel hm
      rw [hget] at hget'
      cases hget'
      refine ⟨_, v, v_l, .binder hm rfl rfl,
        .base (by simp [LLBC.Env.lookup, hget]) (.base rfl rfl), hread, fun n => ?_⟩
      cases n with
      | zero => exact .zero rfl
      | succ n =>
          obtain ⟨v_r', v_l', hget'', hread', hrel'⟩ := (hrel (n + 1)).matched_rel hm
          rw [hget] at hget''
          cases hget''
          cases HeapRead.deterministic hread hread'
          exact hrel'
  | @child ρ ρ' v w e _ hread hstep he hρ ih =>
      subst hρ
      obtain ⟨π, v_r, v_l, hloc, hr, hh, hall⟩ := ih
      cases LLBC.EnvRead.deterministic hr hread
      have hchild : LLBC.EnvRead Ω (ρ ++ [e]) w := hread.append hstep
      cases hstep with
      | base hP => cases hP
      | derefBox hv hP hQ =>
          subst hv
          cases hP
          cases read_nil_inv hQ
          obtain ⟨id_block, τ, v_t, hvl, hσ, hheap, _⟩ := (hall 1).box_inv
          refine ⟨_, _, v_t, .box hread hσ rfl rfl, hchild, hheap, fun n => ?_⟩
          obtain ⟨id', τ', v_t', hvl', _, hheap', hrel'⟩ := (hall (n + 1)).box_inv
          rw [hvl] at hvl'
          cases hvl'
          cases HeapRead.deterministic hheap hheap'
          exact hrel'
      | mutBorrow hv hP hQ =>
          subst hv
          cases hP
          cases read_nil_inv hQ
          obtain ⟨π', τ, v_t, hvl, hσ, hheap, _⟩ := (hall 1).mutBorrow_inv
          refine ⟨_, _, v_t, .mutBorrow hread hσ rfl, hchild, hheap, fun n => ?_⟩
          obtain ⟨π'', τ', v_t', hvl', _, hheap', hrel'⟩ := (hall (n + 1)).mutBorrow_inv
          rw [hvl] at hvl'
          cases hvl'
          cases HeapRead.deterministic hheap hheap'
          exact hrel'
      | shrLoan hv hP hQ =>
          subst hv
          cases hP
          cases read_nil_inv hQ
          refine ⟨π, _, v_l, .transparentLoan hloc hread (.inl ⟨_, _, rfl⟩) rfl, hchild, hh,
            fun n => ?_⟩
          cases n with
          | zero => exact .zero rfl
          | succ n => exact (hall (n + 1)).shrLoan_inv.2
      | cyclicMutBorrow _ hP =>
          cases hP
          exact absurd rfl he
      | resLoan hv hP hQ =>
          subst hv
          cases hP
          cases read_nil_inv hQ
          refine ⟨π, _, v_l, .transparentLoan hloc hread (.inr (.inl ⟨_, _, _, rfl⟩)) rfl,
            hchild, hh, fun n => ?_⟩
          cases n with
          | zero => exact .zero rfl
          | succ n => exact (hall (n + 1)).resLoan_inv.2
      | cyclicResLoan hv hP hQ =>
          subst hv
          cases hP
          cases read_nil_inv hQ
          refine ⟨π, _, v_l, .transparentLoan hloc hread (.inr (.inr ⟨_, _, _, rfl⟩)) rfl,
            hchild, hh, fun n => ?_⟩
          cases n with
          | zero => exact .zero rfl
          | succ n => exact (hall (n + 1)).cyclicResLoan_inv.2
      | @fieldTuple _ _ v_f vs f _ _ hv hf hP hQ =>
          subst hv
          cases hP
          cases read_nil_inv hQ
          obtain ⟨vs_l, hvl, hlen, _⟩ := (hall 1).tuple_inv
          subst hvl
          obtain ⟨hfl, hvf⟩ := List.getElem?_eq_some_iff.mp hf
          have hfl' : f < vs_l.length := hlen ▸ hfl
          refine ⟨_, _, vs_l[f], .field hloc hread (.inl ⟨vs, rfl, hfl⟩) rfl rfl, hchild,
            hh.fieldTuple hfl', fun n => ?_⟩
          cases n with
          | zero => exact .zero rfl
          | succ n =>
              obtain ⟨vs_l', hvl', _, hrel'⟩ := (hall (n + 1)).tuple_inv
              cases hvl'
              have := hrel' f hfl'
              rw [hvf] at this
              exact this
      | @fieldAdt _ _ v_f T c τs vs f _ _ hv hf hP hQ =>
          subst hv
          cases hP
          cases read_nil_inv hQ
          obtain ⟨vs_l, hvl, hlen, _⟩ := (hall 1).adt_inv
          subst hvl
          obtain ⟨hfl, hvf⟩ := List.getElem?_eq_some_iff.mp hf
          have hfl' : f < vs_l.length := hlen ▸ hfl
          refine ⟨_, _, vs_l[f], .field hloc hread (.inr ⟨T, c, τs, vs, rfl, hfl⟩) rfl rfl,
            hchild, hh.fieldAdt hfl', fun n => ?_⟩
          cases n with
          | zero => exact .zero rfl
          | succ n =>
              obtain ⟨vs_l', hvl', _, hrel'⟩ := (hall (n + 1)).adt_inv
              cases hvl'
              have := hrel' f hfl'
              rw [hvf] at this
              exact this
  | mutLoan _ hread hb hρ ih =>
      subst hρ
      obtain ⟨π, v_r, v_l, hloc, hr, hh, hall⟩ := ih
      cases LLBC.EnvRead.deterministic hr hread
      obtain ⟨hσ, -⟩ := (hall 1).mutLoan_inv
      refine ⟨π, _, v_l, .mutBorrow hb hσ rfl, hb.append (.mutBorrow rfl rfl (.base rfl rfl)),
        hh, fun n => ?_⟩
      cases n with
      | zero => exact .zero rfl
      | succ n =>
          obtain ⟨_, ρ_b', v_r', hb', hrel'⟩ := (hall (n + 1)).mutLoan_inv
          cases henv.exclusiveUnique _ _ _ _ _ hb hb' rfl rfl
          cases LLBC.EnvRead.deterministic hb hb'
          exact hrel'
  | cyclicMutLoan _ hread hb hρ ih =>
      subst hρ
      obtain ⟨π, v_r, v_l, hloc, hr, hh, hall⟩ := ih
      cases LLBC.EnvRead.deterministic hr hread
      obtain ⟨_, _, _, hσ, -⟩ := (hall 1).cyclicMutLoan_inv
      refine ⟨π, _, v_l, .cyclicMutBorrow hb hσ rfl,
        hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)), hh, fun n => ?_⟩
      obtain ⟨ρ_b', _, v_r', _, hb', hrel'⟩ := (hall (n + 1)).cyclicMutLoan_inv
      cases henv.exclusiveUnique _ _ _ _ _ hb hb' rfl rfl
      cases LLBC.EnvRead.deterministic hb hb'
      exact hrel'
  | shrBorrow _ hread hl hρ ih =>
      subst hρ
      obtain ⟨π, v_r, v_l, hloc, hr, hh, hall⟩ := ih
      cases LLBC.EnvRead.deterministic hr hread
      obtain ⟨π', τ_l, hvl, hσ, htgt⟩ := (hall 1).shrBorrow_inv
      obtain ⟨v_t, hheap, _, _⟩ := (htgt _ _ hl).elim
      refine ⟨π', _, v_t, .transparentLoan (.loan hl rfl hσ) hl (.inl ⟨_, _, rfl⟩) rfl,
        hl.append (.shrLoan rfl rfl (.base rfl rfl)), hheap, fun n => ?_⟩
      obtain ⟨π'', τ_l', hvl', _, htgt'⟩ := (hall (n + 1)).shrBorrow_inv
      rw [hvl] at hvl'
      cases hvl'
      obtain ⟨v_t', hheap', _, hrel'⟩ := (htgt' _ _ hl).elim
      cases HeapRead.deterministic hheap hheap'
      exact hrel'
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      obtain ⟨π, v_r, v_l, hloc, hr, hh, hall⟩ := ih
      cases LLBC.EnvRead.deterministic hr hread
      obtain ⟨π', τ_l, τ_f, v_t, v_r', ρ_l, hvl, hσ, hl', hheap, _, _⟩ := (hall 1).resBorrow_full
      refine ⟨π', _, v_t, .transparentLoan (.loan hl rfl hσ) hl (.inr (.inl ⟨_, _, _, rfl⟩)) rfl,
        hl.append (.resLoan rfl rfl (.base rfl rfl)), hheap, fun n => ?_⟩
      obtain ⟨π'', τ_l', τ_f', v_t', v_r'', ρ_l', hvl', _, hl'', hheap', _, hrel'⟩ :=
        (hall (n + 1)).resBorrow_full
      rw [hvl] at hvl'
      cases hvl'
      cases HeapRead.deterministic hheap hheap'
      cases henv.loanUnique _ _ _ _ _ hl hl'' rfl rfl
      cases LLBC.EnvRead.deterministic hl hl''
      exact hrel'
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      obtain ⟨π, v_r, v_l, hloc, hr, hh, hall⟩ := ih
      cases LLBC.EnvRead.deterministic hr hread
      obtain ⟨π', τ_l, τ_f, v_t, v_r', ρ_l, hvl, hσ, hl', hheap, _, _⟩ :=
        (hall 1).cyclicResBorrow_inv
      refine ⟨π', _, v_t,
        .transparentLoan (.loan hl rfl hσ) hl (.inr (.inr ⟨_, _, _, rfl⟩)) rfl,
        hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)), hheap, fun n => ?_⟩
      obtain ⟨π'', τ_l', τ_f', v_t', v_r'', ρ_l', hvl', _, hl'', hheap', _, hrel'⟩ :=
        (hall (n + 1)).cyclicResBorrow_inv
      rw [hvl] at hvl'
      cases hvl'
      cases HeapRead.deterministic hheap hheap'
      cases henv.loanUnique _ _ _ _ _ hl hl'' rfl rfl
      cases LLBC.EnvRead.deterministic hl hl''
      exact hrel'

/-- The local conditions, and the relation at every depth, at every reached
    location of a related state. -/
theorem Reach.localOK {Ω_l : Env} (henv : EnvInv D Ω) (hsep : Separated Ω_l Ω σ)
    (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω) {ρ : LLBC.Path} {π : Path} (h : Reach Ω ρ)
    (hloc : Loc Ω_l Ω σ ρ π) :
    ∃ v_r v_l, LLBC.EnvRead Ω ρ v_r ∧ HeapRead H π v_l ∧ LocalOK D H Ω σ π v_l v_r ∧
      ∀ n, Rel D H Ω σ n π v_l v_r := by
  obtain ⟨π', v_r, v_l, hloc', hr, hh, hall⟩ := h.relLoc henv hrel
  cases hsep.locUnique _ _ _ hloc hloc'
  exact ⟨v_r, v_l, hr, hh, (hall 1).localOK, hall⟩

/-! ## Transporting local conditions -/

theorem Reach.read {ρ : LLBC.Path} (h : Reach Ω ρ) : ∃ v, LLBC.EnvRead Ω ρ v := by
  induction h with
  | @root ρ i x v hget hρ =>
      subst hρ
      exact ⟨v, .base (by simp [LLBC.Env.lookup, hget]) (.base rfl rfl)⟩
  | child _ hread hstep _ hρ =>
      subst hρ
      exact ⟨_, hread.append hstep⟩
  | mutLoan _ _ hb hρ =>
      subst hρ
      exact ⟨_, hb.append (.mutBorrow rfl rfl (.base rfl rfl))⟩
  | cyclicMutLoan _ _ hb hρ =>
      subst hρ
      exact ⟨_, hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))⟩
  | shrBorrow _ _ hl hρ =>
      subst hρ
      exact ⟨_, hl.append (.shrLoan rfl rfl (.base rfl rfl))⟩
  | resBorrow _ _ hl hρ =>
      subst hρ
      exact ⟨_, hl.append (.resLoan rfl rfl (.base rfl rfl))⟩
  | cyclicResBorrow _ _ hl hρ =>
      subst hρ
      exact ⟨_, hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))⟩

theorem Aligned.ofSkel {N J : LLBC.Value → LLBC.Value → Prop} {Ω_l : Env}
    {es es' : List LLBC.EnvElem} (h : Aligned Ω_l es) (hF : List.Forall₂ (ElemSkel N J) es es') :
    Aligned Ω_l es' := by
  induction h generalizing es' with
  | nil hl he =>
      subst hl he
      cases hF
      exact .nil rfl rfl
  | frame _ hl he ih =>
      subst hl he
      cases hF with
      | cons he' hF' =>
          cases he' with
          | frame _ h2 => exact .frame (ih hF') rfl (by rw [h2])
          | binding h1 => cases h1
  | binder _ hl he ih =>
      subst hl he
      cases hF with
      | cons he' hF' =>
          cases he' with
          | frame h1 => cases h1
          | binding h1 h2 =>
              cases h1
              exact .binder (ih hF') rfl (by rw [h2])
  | anon _ he ih =>
      subst he
      cases hF with
      | cons he' hF' =>
          cases he' with
          | frame h1 => cases h1
          | binding h1 h2 =>
              cases h1
              exact .anon (ih hF') (by rw [h2])

section SkelRootBwd

variable {R : LLBC.Value → LLBC.Value → Prop} {u₀ : LLBC.Value}

theorem SkelRoot.eq_of_leaf {u : LLBC.Value} (h : SkelRoot R u₀ u) (hc : children u = [])
    (ht : ∀ vs, u ≠ .tuple vs) (ha : ∀ T c τs vs, u ≠ .adt T c τs vs) : u₀ = u := by
  cases h with
  | refl hv => exact hv.symm
  | tuple _ hv' => exact absurd hv' (ht _)
  | adt _ hv' => exact absurd hv' (ha _ _ _ _)
  | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' =>
      subst hv'
      simp [children] at hc

theorem SkelRoot.shrLoan_bwd {ℓ : LLBC.LoanId} {w' : LLBC.Value}
    (h : SkelRoot R u₀ (.shrLoan ℓ w')) : ∃ w, u₀ = .shrLoan ℓ w := by
  cases h with
  | refl hv => exact ⟨w', hv.symm⟩
  | shrLoan hv hv' =>
      cases hv'
      exact ⟨_, hv⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | resLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' =>
      cases hv'

theorem SkelRoot.resLoan_bwd {ℓ : LLBC.LoanId} {w' : LLBC.Value} {τ : BC.Value}
    (h : SkelRoot R u₀ (.resLoan ℓ w' τ)) : ∃ w, u₀ = .resLoan ℓ w τ := by
  cases h with
  | refl hv => exact ⟨w', hv.symm⟩
  | resLoan hv hv' =>
      cases hv'
      exact ⟨_, hv⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' =>
      cases hv'

theorem SkelRoot.cyclicResLoan_bwd {ℓ : LLBC.LoanId} {w' : LLBC.Value} {τ : BC.Value}
    (h : SkelRoot R u₀ (.cyclicResLoan ℓ τ w')) : ∃ w, u₀ = .cyclicResLoan ℓ τ w := by
  cases h with
  | refl hv => exact ⟨w', hv.symm⟩
  | cyclicResLoan hv hv' =>
      cases hv'
      exact ⟨_, hv⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | resLoan _ hv' | box _ hv' =>
      cases hv'

theorem SkelRoot.mutBorrow_bwd {ℓ : LLBC.LoanId} {w' : LLBC.Value}
    (h : SkelRoot R u₀ (.mutBorrow ℓ w')) : ∃ w, u₀ = .mutBorrow ℓ w := by
  cases h with
  | refl hv => exact ⟨w', hv.symm⟩
  | mutBorrow hv hv' =>
      cases hv'
      exact ⟨_, hv⟩
  | tuple _ hv' | adt _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' =>
      cases hv'

theorem SkelRoot.cyclicMutBorrow_bwd {ℓ : LLBC.LoanId} {w' : LLBC.Value} {τ : BC.Value}
    (h : SkelRoot R u₀ (.cyclicMutBorrow ℓ τ w')) : ∃ w, u₀ = .cyclicMutBorrow ℓ τ w := by
  cases h with
  | refl hv => exact ⟨w', hv.symm⟩
  | cyclicMutBorrow hv hv' =>
      cases hv'
      exact ⟨_, hv⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' =>
      cases hv'

theorem SkelRoot.read_bwd {u w' : LLBC.Value} {e : LLBC.PathElem} (hR : ∀ v, R v v)
    (h : SkelRoot R u₀ u) (hr : LLBC.Read u [e] w') : ∃ w, LLBC.Read u₀ [e] w := by
  obtain ⟨⟨hlen, _⟩, hcp⟩ := h.childRel hR
  obtain ⟨j, hj, hcj, _⟩ := read_cons_inv hr
  have hj' : j < (children u₀).length := hlen ▸ hj
  exact ⟨_, read_cons hj' ((hcp j).symm.trans hcj) (.base rfl rfl)⟩

end SkelRootBwd

/-- Local conditions survive a root-preserving change of the LLBC value, an
    extension of σ, and a change of the environment that keeps the partners
    of exclusive loans and borrows and does not create shared loans. -/
theorem LocalOK.transport {Ω' : LLBC.Env} {σ' : IdSubst} {R : LLBC.Value → LLBC.Value → Prop}
    {π : Path} {v_l : Value} {u₀ u : LLBC.Value}
    (hok : LocalOK D H Ω σ π v_l u₀) (hroot : SkelRoot R u₀ u) (hlay : LayRel D u₀ u)
    (hσ : ∀ ℓ p, σ.loan ℓ = some p → σ'.loan ℓ = some p)
    (hσb : ∀ b i, σ.box b = some i → σ'.box b = some i)
    (hMB : ∀ ℓ τ ρ_b w, u₀ = .mutLoan ℓ τ → LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) →
      ∃ ρ_b' w', LLBC.EnvRead Ω' ρ_b' (.mutBorrow ℓ w'))
    (hCMB : ∀ ℓ τ ρ_b τ_b w, u₀ = .cyclicMutLoan ℓ τ →
      LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      ∃ ρ_b' τ_b' w', LLBC.EnvRead Ω' ρ_b' (.cyclicMutBorrow ℓ τ_b' w'))
    (hRL : ∀ ℓ τ ρ_l w τ_f, u₀ = .resBorrow ℓ τ → LLBC.EnvRead Ω ρ_l (.resLoan ℓ w τ_f) →
      ∃ ρ_l' w' τ_f', LLBC.EnvRead Ω' ρ_l' (.resLoan ℓ w' τ_f'))
    (hCRL : ∀ ℓ τ ρ_l τ_f w, u₀ = .cyclicResBorrow ℓ τ →
      LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f w) →
      ∃ ρ_l' τ_f' w', LLBC.EnvRead Ω' ρ_l' (.cyclicResLoan ℓ τ_f' w'))
    (hSL : ∀ ℓ τ ρ_l w, u₀ = .shrBorrow ℓ τ → LLBC.EnvRead Ω' ρ_l (.shrLoan ℓ w) →
      ∃ ρ w₀, LLBC.EnvRead Ω ρ (.shrLoan ℓ w₀)) :
    LocalOK D H Ω' σ' π v_l u := by
  obtain ⟨hlc, hshape⟩ := hok
  refine ⟨hlc.layRel hlay, ?_⟩
  cases hroot with
  | refl hv =>
      subst hv
      cases u with
      | lit | bot | cyclicMutBorrow | fnPtr => exact hshape
      | tuple vs => exact hshape
      | adt => exact hshape
      | shrLoan ℓ w => exact hσ _ _ hshape
      | resLoan ℓ w τ => exact hσ _ _ hshape
      | cyclicResLoan ℓ τ w => exact hσ _ _ hshape
      | mutLoan ℓ τ =>
          obtain ⟨hs, ρ_b, w, hb⟩ := hshape
          exact ⟨hσ _ _ hs, hMB ℓ τ ρ_b w rfl hb⟩
      | cyclicMutLoan ℓ τ =>
          obtain ⟨hs, ρ_b, τ_b, w, hb⟩ := hshape
          exact ⟨hσ _ _ hs, hCMB ℓ τ ρ_b τ_b w rfl hb⟩
      | mutBorrow ℓ w =>
          obtain ⟨π', τ, v', hvl, hs, hread⟩ := hshape
          exact ⟨π', τ, v', hvl, hσ _ _ hs, hread⟩
      | box b w =>
          obtain ⟨i, τ, v', hvl, hs, hread⟩ := hshape
          exact ⟨i, τ, v', hvl, hσb _ _ hs, hread⟩
      | shrBorrow ℓ τ_r =>
          obtain ⟨π', τ, hvl, hs, htgt⟩ := hshape
          refine ⟨π', τ, hvl, hσ _ _ hs, fun ρ_l w hsl => ?_⟩
          obtain ⟨ρ, w₀, hsl₀⟩ := hSL ℓ τ_r ρ_l w rfl hsl
          exact htgt ρ w₀ hsl₀
      | resBorrow ℓ τ_r =>
          obtain ⟨π', τ, v', hvl, hs, hread, hcomp, ρ_l, w, τ_f, hrl⟩ := hshape
          obtain ⟨ρ_l', w', τ_f', hrl'⟩ := hRL ℓ τ_r ρ_l w τ_f rfl hrl
          exact ⟨π', τ, v', hvl, hσ _ _ hs, hread, hcomp, ρ_l', w', τ_f', hrl'⟩
      | cyclicResBorrow ℓ τ_r =>
          obtain ⟨π', τ, v', hvl, hs, hread, hcomp, ρ_l, τ_f, w, hrl⟩ := hshape
          obtain ⟨ρ_l', τ_f', w', hrl'⟩ := hCRL ℓ τ_r ρ_l τ_f w rfl hrl
          exact ⟨π', τ, v', hvl, hσ _ _ hs, hread, hcomp, ρ_l', τ_f', w', hrl'⟩
  | tuple hv hv' hlen =>
      subst hv hv'
      obtain ⟨vs_l, hvl, hlen'⟩ := hshape
      exact ⟨vs_l, hvl, hlen'.trans hlen⟩
  | adt hv hv' hlen =>
      subst hv hv'
      obtain ⟨vs_l, hvl, hlen'⟩ := hshape
      exact ⟨vs_l, hvl, hlen'.trans hlen⟩
  | mutBorrow hv hv' =>
      subst hv hv'
      obtain ⟨π', τ, v', hvl, hs, hread⟩ := hshape
      exact ⟨π', τ, v', hvl, hσ _ _ hs, hread⟩
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact hshape
  | shrLoan hv hv' =>
      subst hv hv'
      exact hσ _ _ hshape
  | resLoan hv hv' =>
      subst hv hv'
      exact hσ _ _ hshape
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact hσ _ _ hshape
  | box hv hv' =>
      subst hv hv'
      obtain ⟨i, τ, v', hvl, hs, hread⟩ := hshape
      exact ⟨i, τ, v', hvl, hσb _ _ hs, hread⟩

section AgreeBwd

variable {J : LLBC.Value → LLBC.Value → Prop} {w w' : LLBC.Value}

theorem Agree.read_bwd {x' : LLBC.Value} {e : LLBC.PathElem} (hag : Agree D NoNode J w w')
    (hr : LLBC.Read w' [e] x') : ∃ x, LLBC.Read w [e] x := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · exact hroot.read_bwd (fun _ => .refl rfl) hr
  · exact (hN : False).elim
  · subst hbot
    obtain ⟨i, hi, _⟩ := read_cons_inv hr
    simp [children] at hi

theorem Agree.eq_of_leaf (hag : Agree D NoNode J w w') (hc : children w' = [])
    (ht : ∀ vs, w' ≠ .tuple vs) (ha : ∀ T c τs vs, w' ≠ .adt T c τs vs)
    (hb : ∀ τ, w' ≠ .bot τ) : w = w' := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · exact hroot.eq_of_leaf hc ht ha
  · exact (hN : False).elim
  · exact absurd hbot (hb τ)

theorem Agree.resLoan_bwd {ℓ : LLBC.LoanId} {x' : LLBC.Value} {τ : BC.Value}
    (hag : Agree D NoNode J w (.resLoan ℓ x' τ)) : ∃ x, w = .resLoan ℓ x τ := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · exact hroot.resLoan_bwd
  · exact (hN : False).elim
  · cases hbot

theorem Agree.cyclicResLoan_bwd {ℓ : LLBC.LoanId} {x' : LLBC.Value} {τ : BC.Value}
    (hag : Agree D NoNode J w (.cyclicResLoan ℓ τ x')) : ∃ x, w = .cyclicResLoan ℓ τ x := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · exact hroot.cyclicResLoan_bwd
  · exact (hN : False).elim
  · cases hbot

end AgreeBwd

theorem EnvSkel.get_bwd {N J : LLBC.Value → LLBC.Value → Prop} {es es' : List LLBC.EnvElem}
    (h : List.Forall₂ (ElemSkel N J) es es') {i : Nat} {b : LLBC.Binder} {v' : LLBC.Value}
    (hget : es'[i]? = some (.binding b v')) : ∃ v, es[i]? = some (.binding b v) := by
  induction h generalizing i with
  | nil => cases hget
  | cons he _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget ⊢
          cases he with
          | frame _ h2 =>
              subst h2
              cases hget
          | binding h1 h2 =>
              subst h1 h2
              cases hget
              exact ⟨_, rfl⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget ⊢
          exact ih hget

end BorrowCheck.PL.Sim

end
