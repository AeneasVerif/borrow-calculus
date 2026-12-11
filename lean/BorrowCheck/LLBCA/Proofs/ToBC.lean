module

public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Pointwise functional conversion determines the complete converted list. -/
theorem Values.toBC_map_eq {vs : List Value} {τs : List BC.Ty}
    (hlen : vs.length = τs.length)
    (h : ∀ i (hi : i < vs.length), vs[i].toBC = τs[i]) :
    vs.map Value.toBC = τs := by
  apply List.ext_getElem (by simpa only [List.length_map] using hlen)
  intro i hi hi'
  rw [List.getElem_map]
  exact h i (by simpa only [List.length_map] using hi)

/-- Case analysis of a total functional equality. Every function equation is
    covered, including folded values with no lifetime list and constructors with
    a present lifetime list. The folded case uses `[]` for an absent list.
    Untagged, hidden-tagged, and visible-tagged literals retain their exact metadata.
    Recursive images are equalities, not derivations of a separate conversion relation. -/
theorem Value.toBC_cases {v : Value} {τ : BC.Ty} (h : v.toBC = τ) {P : Prop}
    (litUntagged : ∀ {lv}, v = .lit none lv → τ = .lit lv.toBC → P)
    (litHidden : ∀ {s lv},
      v = .lit (some (s, false)) lv → τ = .lit lv.toBC → P)
    (litVisible : ∀ {s lv},
      v = .lit (some (s, true)) lv → τ = .symbolic s lv.toBC → P)
    (var : ∀ {name inner}, v = .var name inner → τ = .var name → P)
    (tuple : ∀ {vs : List Value} {τs : List BC.Ty},
      v = .tuple vs → τ = .tuple τs → (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), vs[i].toBC = τs[i]) → P)
    (mutLoanVisible : ∀ {ℓ α₀ α τ_f τs},
      v = .mutLoan true ℓ α₀ α τ_f τs →
      τ = .mutLoan α (latestFuture τ_f τs) → P)
    (mutLoanHidden : ∀ {ℓ α₀ α τ_f τs},
      v = .mutLoan false ℓ α₀ α τ_f τs → τ = latestFuture τ_f τs → P)
    (mutBorrow : ∀ {ℓ α₀ α τ_p_0 τ_p inner τ_c},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p inner → inner.toBC = τ_c →
      τ = .mutBorrow α τ_p τ_c → P)
    (adt : ∀ {T index αs? τs vs ηs ζ φ},
      v = .adt T index false αs? τs vs ηs ζ φ → τ = .adt T ((αs?.map Prod.fst).getD []) τs → P)
    (cons : ∀ {T index αs? τs vs ηs ζ φ} {fields : List BC.Ty},
      v = .adt T index true αs? τs vs ηs ζ φ → (hlen : vs.length = fields.length) →
      (∀ i (hi : i < vs.length), vs[i].toBC = fields[i]) →
      τ = .cons T index τs fields → P)
    (variants : ∀ {T index τs vs V},
      v = .variants T index τs vs V →
      τ = .variants T τs (V.set index (some (vs.map Value.toBC))) → P)
    (deadMutBorrow : ∀ {α τ_p_0 τ_p τ_c_0 τ_c v?},
      v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? → τ = .mutBorrow α τ_p τ_c → P)
    (virtualMutLoan : ∀ {α₀ α inner τ_f τs},
      v = .virtualMutLoan α₀ α inner τ_f τs →
      τ = .mutLoan (some α) (latestFuture τ_f τs) → P)
    (cyclicMutLoanVisible : ∀ {ℓ Α_c α τ_f τs},
      v = .cyclicMutLoan true ℓ Α_c α τ_f τs →
      τ = .mutLoan α (latestFuture τ_f τs) → P)
    (cyclicMutLoanHidden : ∀ {ℓ Α_c α τ_f τs},
      v = .cyclicMutLoan false ℓ Α_c α τ_f τs → τ = latestFuture τ_f τs → P)
    (cyclicMutBorrow : ∀ {ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner → τ = .mutBorrow α τ_p τ_c → P)
    (pinnedMutBorrow : ∀ {ℓ α₀ β τ_p_0 τ_p τ_c inner},
      v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c inner → τ = .mutBorrow β τ_p τ_c → P)
    (fakeMutLoan : ∀ {α inner τ_inner},
      v = .fakeMutLoan α inner → inner.toBC = τ_inner → τ = .mutLoan α τ_inner → P)
    (shrLoanVisible : ∀ {ℓ α inner τ_inner},
      v = .shrLoan true ℓ α inner → inner.toBC = τ_inner → τ = .shrLoan α τ_inner → P)
    (shrLoanHidden : ∀ {ℓ α inner τ_inner},
      v = .shrLoan false ℓ α inner → inner.toBC = τ_inner → τ = τ_inner → P)
    (shrBorrow : ∀ {ℓ α₀ τ₀ α τ_inner},
      v = .shrBorrow ℓ α₀ τ₀ α τ_inner → τ = .shrBorrow α τ_inner → P)
    (deadShrBorrow : ∀ {α τ₀ τ_inner v?},
      v = .deadShrBorrow α τ₀ τ_inner v? → τ = .shrBorrow α τ_inner → P)
    (resLoanReserved : ∀ {ℓ α₀ α τ_p inner vis β₀ β τ_f τs},
      v = .resLoan true ℓ α₀ α τ_p inner vis β₀ β τ_f τs →
      τ = .resLoan α τ_p inner.toBC β (latestFuture τ_f τs) → P)
    (resLoanVisible : ∀ {ℓ α₀ α τ_p inner β₀ β τ_f τs},
      v = .resLoan false ℓ α₀ α τ_p inner true β₀ β τ_f τs →
      τ = .mutLoan β (latestFuture τ_f τs) → P)
    (resLoanHidden : ∀ {ℓ α₀ α τ_p inner β₀ β τ_f τs},
      v = .resLoan false ℓ α₀ α τ_p inner false β₀ β τ_f τs →
      τ = latestFuture τ_f τs → P)
    (resBorrowReserved : ∀ {ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f},
      v = .resBorrow true ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      τ = .resBorrow (some α) (latestFuture τ_p τs) β τ_f → P)
    (resBorrowMutable : ∀ {ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f},
      v = .resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      τ = .mutBorrow β τ_f (latestFuture τ_p τs) → P)
    (activatedResLoan : ∀ {α τ_p τ_c β τ_f inner},
      v = .activatedResLoan α τ_p τ_c β τ_f inner →
      τ = .resLoan α τ_p τ_c β τ_f → P)
    (activatedResBorrow : ∀ {α τ_p β τ_f inner},
      v = .activatedResBorrow α τ_p β τ_f inner →
      τ = .resBorrow α τ_p β τ_f → P)
    (cyclicResLoanVisible : ∀ {ℓ Α_c β₀ β τ_f τs inner},
      v = .cyclicResLoan true ℓ Α_c β₀ β τ_f τs inner →
      τ = .mutLoan (some β) (latestFuture τ_f τs) → P)
    (cyclicResLoanHidden : ∀ {ℓ Α_c β₀ β τ_f τs inner},
      v = .cyclicResLoan false ℓ Α_c β₀ β τ_f τs inner →
      τ = latestFuture τ_f τs → P)
    (cyclicResBorrow : ∀ {ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      τ = .mutBorrow β τ_f (latestFuture τ_p τs) → P)
    (box : ∀ {inner τ_inner},
      v = .box inner → inner.toBC = τ_inner → τ = .box τ_inner → P)
    (bot : ∀ {inner τ_inner},
      v = .bot inner τ_inner → τ = .bot τ_inner → P)
    (fnPtr : ∀ {f τs τ_fn τ_fn_0},
      v = .fnPtr f τs τ_fn τ_fn_0 → τ = τ_fn → P)
    (ifThenElseTrue : ∀ {s inner τ_inner τ_i_0 τ_other},
      v = .ifThenElse s true inner τ_i_0 τ_other → inner.toBC = τ_inner →
      τ = .ifThenElse s τ_inner τ_other → P)
    (ifThenElseFalse : ∀ {s inner τ_inner τ_i_0 τ_other},
      v = .ifThenElse s false inner τ_i_0 τ_other → inner.toBC = τ_inner →
      τ = .ifThenElse s τ_other τ_inner → P) :
    P := by
  cases v with
  | lit s? lv =>
      cases s? with
      | none => exact litUntagged rfl (by simpa only [Value.toBC] using h.symm)
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false => exact litHidden rfl (by simpa only [Value.toBC] using h.symm)
          | true => exact litVisible rfl (by simpa only [Value.toBC] using h.symm)
  | var name inner => exact var rfl (by simpa only [Value.toBC] using h.symm)
  | tuple vs =>
      apply tuple (τs := vs.map Value.toBC) rfl
        (by simpa only [Value.toBC] using h.symm) (by simp)
      intro i hi
      exact (List.getElem_map Value.toBC).symm
  | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | false => exact mutLoanHidden rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact mutLoanVisible rfl (by simpa only [Value.toBC] using h.symm)
  | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
      exact mutBorrow rfl rfl (by simpa only [Value.toBC] using h.symm)
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
      exact deadMutBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      cases vis with
      | false => exact cyclicMutLoanHidden rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact cyclicMutLoanVisible rfl (by simpa only [Value.toBC] using h.symm)
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
      exact cyclicMutBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
      exact pinnedMutBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | virtualMutLoan α₀ α inner τ_f τs =>
      exact virtualMutLoan rfl (by simpa only [Value.toBC] using h.symm)
  | fakeMutLoan α inner =>
      exact fakeMutLoan rfl rfl (by simpa only [Value.toBC] using h.symm)
  | shrLoan vis ℓ α inner =>
      cases vis with
      | false => exact shrLoanHidden rfl rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact shrLoanVisible rfl rfl (by simpa only [Value.toBC] using h.symm)
  | shrBorrow ℓ α₀ τ₀ α τ_inner =>
      exact shrBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | deadShrBorrow α τ₀ τ_inner v? =>
      exact deadShrBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
      cases res with
      | false =>
          cases vis with
          | false => exact resLoanHidden rfl (by simpa only [Value.toBC] using h.symm)
          | true => exact resLoanVisible rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact resLoanReserved rfl (by simpa only [Value.toBC] using h.symm)
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      cases res with
      | false => exact resBorrowMutable rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact resBorrowReserved rfl (by simpa only [Value.toBC] using h.symm)
  | activatedResLoan α τ_p τ_c β τ_f inner =>
      exact activatedResLoan rfl (by simpa only [Value.toBC] using h.symm)
  | activatedResBorrow α τ_p β τ_f inner =>
      exact activatedResBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs inner =>
      cases vis with
      | false => exact cyclicResLoanHidden rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact cyclicResLoanVisible rfl (by simpa only [Value.toBC] using h.symm)
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      exact cyclicResBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | box inner =>
      exact box rfl rfl (by simpa only [Value.toBC] using h.symm)
  | adt T index flag αs? τs vs ηs ζ φ =>
      cases flag with
      | false =>
          cases αs? with
          | none =>
              exact adt rfl (by
                simpa only [Value.toBC, Option.getD, Option.map_none, List.bind_eq_flatMap,
                  List.flatMap_nil] using h.symm)
          | some h' =>
              obtain ⟨αs, θ₀⟩ := h'
              exact adt rfl (by simpa only [Value.toBC, Option.getD, Option.map] using h.symm)
      | true =>
          apply cons (fields := vs.map Value.toBC) rfl (by simp)
            (fun i hi => (List.getElem_map Value.toBC).symm)
          simpa only [Value.toBC] using h.symm
  | variants T index τs vs V =>
      exact variants rfl (by simpa only [Value.toBC] using h.symm)
  | bot inner τ_inner =>
      exact bot rfl (by simpa only [Value.toBC] using h.symm)
  | fnPtr f τs τ_fn τ_fn_0 =>
      exact fnPtr rfl (by simpa only [Value.toBC] using h.symm)
  | ifThenElse s b inner τ_i_0 τ_other =>
      cases b with
      | false =>
          exact ifThenElseFalse rfl rfl (by simpa [Value.toBC] using h.symm)
      | true =>
          exact ifThenElseTrue rfl rfl (by simpa [Value.toBC] using h.symm)

/-- Every element of a value list is structurally smaller than the list itself. -/
theorem Values.getElem_sizeOf_lt (vs : List Value) (i : Nat)
    (hi : i < vs.length) : sizeOf vs[i] < 1 + sizeOf vs := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero =>
          simp
          omega
      | succ i =>
          simp only [List.getElem_cons_succ]
          have hi' : i < vs.length := by simpa using hi
          have hlt := ih i hi'
          simp only [List.cons.sizeOf_spec]
          omega

/-- Every tuple component is structurally smaller than the tuple. -/
theorem Value.getElem_size_lt (vs : List Value) (i : Nat)
    (hi : i < vs.length) :
    sizeOf vs[i] < sizeOf (Value.tuple vs) := by
  simpa only [Value.tuple.sizeOf_spec] using Values.getElem_sizeOf_lt vs i hi

private theorem latestFuture_sizeOf_le (τ_f : BC.Ty)
    (τs : List BC.Ty) :
    sizeOf (latestFuture τ_f τs) ≤ sizeOf τ_f + sizeOf τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture, List.cons.sizeOf_spec]
      have h := ih τ
      omega

/-- Pointwise size bounds on two lists lift to a size bound on the lists. -/
private theorem sizeOf_le_list : ∀ (vs : List Value) (τs : List BC.Ty),
    (hlen : vs.length = τs.length) →
    (∀ i (hi : i < vs.length), sizeOf τs[i] ≤ 2 * sizeOf vs[i]) →
    sizeOf τs ≤ 2 * sizeOf vs := by
  intro vs
  induction vs with
  | nil =>
      intro τs hlen hpoint
      cases τs with
      | nil => simp
      | cons τ τs => simp at hlen
  | cons v vs ihTail =>
      intro τs hlen hpoint
      cases τs with
      | nil => simp at hlen
      | cons τ τs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.cons.sizeOf_spec]
          have hhead := hpoint 0 (by simp)
          change sizeOf τ ≤ 2 * sizeOf v at hhead
          have htail := ihTail τs hlen (fun i hi => by
            have hp := hpoint (Nat.succ i) (by simp; omega)
            change sizeOf τs[i] ≤ 2 * sizeOf vs[i] at hp
            exact hp)
          omega

private theorem Literal.toBC_sizeOf_le (lv : Literal) :
    sizeOf lv.toBC ≤ sizeOf lv := by
  cases lv with
  | mk transparent lit =>
      cases transparent with
      | false =>
          cases lit with
          | bool b => simp [Literal.toBC, Literal.mk.sizeOf_spec, BC.Literal.Val.ty]
          | int τ_int n =>
              simp [Literal.toBC, Literal.mk.sizeOf_spec, BC.Literal.Val.ty]
              omega
      | true =>
          simp [Literal.toBC, Literal.mk.sizeOf_spec, BC.Literal.Ty.val.sizeOf_spec]

private theorem sizeOf_ofOpt_le (a : Option Lifetime) :
    sizeOf (BC.LftVar.ofOpt a) ≤ sizeOf a + 1 := by
  cases a with
  | none => exact Nat.le_succ _
  | some α =>
      simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec,
        BC.LftVar.free.sizeOf_spec]
      omega

private theorem sizeOf_lift_le (a : Option Lifetime) :
    sizeOf (do let x ← a; pure (BC.LftVar.free x) : Option BC.LftVar) ≤
      2 * sizeOf a := by
  cases a with
  | none => decide
  | some α =>
      simp
      omega

private theorem lifetime_sizeOf_pos (α : Lifetime) : 1 ≤ sizeOf α := by
  cases α
  simp

private theorem sizeOf_ofOpt_some (α : Lifetime) :
    sizeOf (BC.LftVar.ofOpt (some α)) = sizeOf α + 2 := by
  simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.sizeOf_spec,
    BC.LftVar.free.sizeOf_spec]
  omega

private theorem sizeOf_ofOpts_le (αs : List (Option Lifetime)) :
    sizeOf (do let a ← αs; pure (BC.LftVar.ofOpt a) : List (Option BC.LftVar)) ≤
      2 * sizeOf αs := by
  induction αs with
  | nil => simp
  | cons a αs ih =>
      have ha := sizeOf_ofOpt_le a
      have hpos : 1 ≤ sizeOf a := by
        cases a with
        | none => simp
        | some α => simp
      simp only [List.bind_eq_flatMap, List.flatMap_cons, List.pure_def,
        List.singleton_append, List.cons.sizeOf_spec] at ih ⊢
      omega

private theorem sizeOf_set_le {α : Type} [SizeOf α] (l : List α) (n : Nat) (x : α) :
    sizeOf (l.set n x) ≤ sizeOf l + sizeOf x := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
      cases n with
      | zero =>
          simp only [List.set_cons_zero, List.cons.sizeOf_spec]
          omega
      | succ n =>
          have := ih n
          simp only [List.set_cons_succ, List.cons.sizeOf_spec]
          omega

mutual
/-- Structural size bound for total conversion. -/
theorem Value.toBC_sizeOf_le (v : Value) : sizeOf v.toBC ≤ 2 * sizeOf v := by
  cases v with
  | lit s? lv =>
      have h := Literal.toBC_sizeOf_le lv
      cases s? with
      | none =>
          simp only [Value.toBC, Value.lit.sizeOf_spec, BC.Ty.lit.sizeOf_spec]
          omega
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false =>
              simp only [Value.toBC, Value.lit.sizeOf_spec, BC.Ty.lit.sizeOf_spec]
              omega
          | true =>
              simp only [Value.toBC, Value.lit.sizeOf_spec, BC.Ty.symbolic.sizeOf_spec,
                Option.some.sizeOf_spec, Prod.mk.sizeOf_spec]
              omega
  | var name inner =>
      simp only [Value.toBC, Value.var.sizeOf_spec, BC.Ty.var.sizeOf_spec]
      omega
  | tuple vs =>
      have h := Values.toBC_sizeOf_le vs
      simp only [Value.toBC, Value.tuple.sizeOf_spec, BC.Ty.tuple.sizeOf_spec]
      omega
  | mutLoan vis ℓ α₀ α τ_f τs =>
      have h := latestFuture_sizeOf_le τ_f τs
      cases vis with
      | false =>
          simp only [Value.toBC, Value.mutLoan.sizeOf_spec]
          omega
      | true =>
          have hα := lifetime_sizeOf_pos α
          simp only [Value.toBC, Value.mutLoan.sizeOf_spec,
            BC.Ty.mutLoan.sizeOf_spec, sizeOf_ofOpt_some]
          omega
  | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
      have h := Value.toBC_sizeOf_le inner
      have hα := sizeOf_lift_le α
      simp only [Value.toBC, Value.mutBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec]
      omega
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      have hα := sizeOf_lift_le α
      simp only [Value.toBC, Value.deadMutBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec]
      omega
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have h := latestFuture_sizeOf_le τ_f τs
      cases vis with
      | false =>
          simp only [Value.toBC, Value.cyclicMutLoan.sizeOf_spec]
          omega
      | true =>
          have hα := sizeOf_lift_le α
          simp only [Value.toBC, Value.cyclicMutLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec]
          omega
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
      have hα := sizeOf_lift_le α
      simp only [Value.toBC, Value.cyclicMutBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec]
      omega
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
      have hβ := sizeOf_lift_le β_c
      simp only [Value.toBC, Value.pinnedMutBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec]
      omega
  | virtualMutLoan α₀ α inner τ_f τs =>
      have h := latestFuture_sizeOf_le τ_f τs
      have hα := lifetime_sizeOf_pos α
      simp only [Value.toBC, Value.virtualMutLoan.sizeOf_spec,
        BC.Ty.mutLoan.sizeOf_spec, Option.some.sizeOf_spec, BC.LftVar.free.sizeOf_spec]
      omega
  | fakeMutLoan α inner =>
      have h := Value.toBC_sizeOf_le inner
      have hα := sizeOf_lift_le α
      simp only [Value.toBC, Value.fakeMutLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec]
      omega
  | shrLoan vis ℓ α inner =>
      have h := Value.toBC_sizeOf_le inner
      cases vis with
      | false =>
          simp only [Value.toBC, Value.shrLoan.sizeOf_spec]
          omega
      | true =>
          have hα := sizeOf_lift_le α
          simp only [Value.toBC, Value.shrLoan.sizeOf_spec, BC.Ty.shrLoan.sizeOf_spec]
          omega
  | shrBorrow ℓ α₀ τ₀ α τ =>
      have hα := sizeOf_lift_le α
      simp only [Value.toBC, Value.shrBorrow.sizeOf_spec, BC.Ty.shrBorrow.sizeOf_spec]
      omega
  | deadShrBorrow α τ₀ τ =>
      have hα := sizeOf_lift_le α
      simp only [Value.toBC, Value.deadShrBorrow.sizeOf_spec, BC.Ty.shrBorrow.sizeOf_spec]
      omega
  | resLoan res ℓ α₀ α τ_p inner vis β₀ β τ_f τs =>
      have hf := latestFuture_sizeOf_le τ_f τs
      have hc := Value.toBC_sizeOf_le inner
      cases res with
      | false =>
          cases vis with
          | false =>
              simp only [Value.toBC, Value.resLoan.sizeOf_spec]
              omega
          | true =>
              have hβ := sizeOf_lift_le β
              simp only [Value.toBC, Value.resLoan.sizeOf_spec,
                BC.Ty.mutLoan.sizeOf_spec]
              omega
      | true =>
          have hα := sizeOf_lift_le α
          have hβ := sizeOf_lift_le β
          simp only [Value.toBC, Value.resLoan.sizeOf_spec,
            BC.Ty.resLoan.sizeOf_spec]
          omega
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      have hp := latestFuture_sizeOf_le τ_p τs
      cases res with
      | false =>
          have hβ := sizeOf_lift_le β
          simp only [Value.toBC, Value.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec]
          omega
      | true =>
          have hα := lifetime_sizeOf_pos α
          have hβ := sizeOf_lift_le β
          simp only [Value.toBC, Value.resBorrow.sizeOf_spec,
            BC.Ty.resBorrow.sizeOf_spec, Option.some.sizeOf_spec,
            BC.LftVar.free.sizeOf_spec]
          omega
  | activatedResLoan α τ_p τ_c β τ_f inner =>
      have hα := sizeOf_lift_le α
      have hβ := sizeOf_lift_le β
      simp only [Value.toBC, Value.activatedResLoan.sizeOf_spec,
        BC.Ty.resLoan.sizeOf_spec]
      omega
  | activatedResBorrow α τ_p β τ_f inner =>
      have hα := sizeOf_lift_le α
      have hβ := sizeOf_lift_le β
      simp only [Value.toBC, Value.activatedResBorrow.sizeOf_spec,
        BC.Ty.resBorrow.sizeOf_spec]
      omega
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs inner =>
      have hf := latestFuture_sizeOf_le τ_f τs
      cases vis with
      | false =>
          simp only [Value.toBC, Value.cyclicResLoan.sizeOf_spec]
          omega
      | true =>
          have hβ := lifetime_sizeOf_pos β
          simp only [Value.toBC, Value.cyclicResLoan.sizeOf_spec,
            BC.Ty.mutLoan.sizeOf_spec, Option.some.sizeOf_spec,
            BC.LftVar.free.sizeOf_spec]
          omega
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      have hp := latestFuture_sizeOf_le τ_p τs
      have hβ := sizeOf_lift_le β
      simp only [Value.toBC, Value.cyclicResBorrow.sizeOf_spec,
        BC.Ty.mutBorrow.sizeOf_spec]
      omega
  | box inner =>
      have h := Value.toBC_sizeOf_le inner
      simp only [Value.toBC, Value.box.sizeOf_spec, BC.Ty.box.sizeOf_spec]
      omega
  | adt T n cons αs? τs vs =>
      cases cons with
      | false =>
          cases αs? with
          | none =>
              simp only [Value.toBC, Value.adt.sizeOf_spec, BC.Ty.adt.sizeOf_spec,
                List.nil.sizeOf_spec]
              omega
          | some h =>
              obtain ⟨αs, θ₀⟩ := h
              have hαs := sizeOf_ofOpts_le αs
              simp only [Value.toBC, Value.adt.sizeOf_spec, BC.Ty.adt.sizeOf_spec,
                Option.some.sizeOf_spec, Prod.mk.sizeOf_spec]
              omega
      | true =>
          have h := Values.toBC_sizeOf_le vs
          simp only [Value.toBC, Value.adt.sizeOf_spec, BC.Ty.cons.sizeOf_spec]
          omega
  | variants T n τs vs V =>
      have h := Values.toBC_sizeOf_le vs
      have hs := sizeOf_set_le V n (some (vs.map Value.toBC))
      simp only [Option.some.sizeOf_spec] at hs
      simp only [Value.toBC, Value.variants.sizeOf_spec, BC.Ty.variants.sizeOf_spec]
      omega
  | bot inner τ =>
      simp only [Value.toBC, Value.bot.sizeOf_spec, BC.Ty.bot.sizeOf_spec]
      omega
  | fnPtr f τs τ_fn =>
      simp only [Value.toBC, Value.fnPtr.sizeOf_spec]
      omega
  | ifThenElse s b inner τ_i_0 τ_other =>
      have h := Value.toBC_sizeOf_le inner
      cases b with
      | false =>
          simp [Value.toBC, Value.ifThenElse.sizeOf_spec, BC.Ty.ifThenElse.sizeOf_spec]
          omega
      | true =>
          simp [Value.toBC, Value.ifThenElse.sizeOf_spec, BC.Ty.ifThenElse.sizeOf_spec]
          omega
termination_by sizeOf v

theorem Values.toBC_sizeOf_le (vs : List Value) :
    sizeOf (vs.map Value.toBC) ≤ 2 * sizeOf vs := by
  cases vs with
  | nil => simp
  | cons v vs =>
      have hv := Value.toBC_sizeOf_le v
      have hvs := Values.toBC_sizeOf_le vs
      simp only [List.map_cons, List.cons.sizeOf_spec]
      omega
termination_by sizeOf vs
end

/-- Exact functional conversion satisfies the same structural size bound. -/
private theorem ToBC.sizeOf_le {v : Value} {τ : BC.Ty}
    (h : v.toBC = τ) : sizeOf τ ≤ 2 * sizeOf v := by
  rw [← h]
  exact v.toBC_sizeOf_le

@[simp] theorem Env.toBC_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).toBC = Ω.toBC := by
  rfl

@[simp] theorem Env.toBC_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).toBC = Ω.toBC := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Env.consAnonList_cons, Env.toBC_consAnon, ih]

@[simp] theorem bindingsToBC_consAnon (b : Binder) (v : Value)
    (rest : List (Binder × Value)) (hb : b = .anon) :
    bindingsToBC ((b, v) :: rest) = bindingsToBC rest := by
  simp [bindingsToBC, hb]

@[simp] theorem bindingsToBC_consNamed (b : Binder) (x : String) (v : Value)
    (rest : List (Binder × Value)) (hb : b = .named x) :
    bindingsToBC ((b, v) :: rest) = (x, v.toBC) :: bindingsToBC rest := by
  simp [bindingsToBC, hb]

/-- `sharedCore` of an ADT value without hidden lifetimes nor fold anchor: the structural
    clause. -/
@[simp] theorem Value.sharedCore_adt_nil (D : BC.DeclCtx) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (φ : Bool) :
    (Value.adt T n cons αs? τs υs [] none φ).sharedCore D =
      .cons T n τs (υs.map (Value.sharedCore D)) := by
  rw [Value.sharedCore]
  case x_1 => intros; simp_all
  case x_2 => intros; simp_all

/-- `sharedCore` of a constructor application: the structural clause. -/
@[simp] theorem Value.sharedCore_adt_true (D : BC.DeclCtx) (T : String) (n : Nat)
    (αs? : Option AdtHeader) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n true αs? τs υs ηs ζ φ).sharedCore D =
      .cons T n τs (υs.map (Value.sharedCore D)) := by
  rw [Value.sharedCore]
  case x_1 => intros; simp_all
  case x_2 => intros; simp_all

/-- `sharedCore` of a folded value with no lifetime list: the structural clause. -/
@[simp] theorem Value.sharedCore_adt_none (D : BC.DeclCtx) (T : String) (n : Nat)
    (cons : Bool) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n cons none τs υs ηs ζ φ).sharedCore D =
      .cons T n τs (υs.map (Value.sharedCore D)) := by
  rw [Value.sharedCore]
  case x_1 => intros; simp_all
  case x_2 => intros; simp_all

/-- `sharedCore` of a folded value with hidden lifetimes stays folded. -/
@[simp] theorem Value.sharedCore_adt_hidden (D : BC.DeclCtx) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (υs : List Value)
    (θ₀ : BC.Ty) (η : Lifetime) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n false (some (αs, θ₀)) τs υs (η :: ηs) ζ φ).sharedCore D = θ₀ := by
  rw [Value.sharedCore]

/-- `sharedCore` of a folded value with a fold anchor stays folded. -/
@[simp] theorem Value.sharedCore_adt_anchor (D : BC.DeclCtx) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (υs : List Value)
    (θ₀ : BC.Ty) (ζ : Lifetime) (φ : Bool) :
    (Value.adt T n false (some (αs, θ₀)) τs υs [] (some ζ) φ).sharedCore D = θ₀ := by
  rw [Value.sharedCore]

end BorrowCheck.LLBCA

end
