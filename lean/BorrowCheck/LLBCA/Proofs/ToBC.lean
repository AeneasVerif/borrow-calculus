module

public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Pointwise functional conversion determines the complete converted list. -/
theorem Values.toBC_map_eq {vs : List Value} {τs : List BC.Value}
    (hlen : vs.length = τs.length)
    (h : ∀ i (hi : i < vs.length), vs[i].toBC = τs[i]) :
    vs.map Value.toBC = τs := by
  apply List.ext_getElem (by simpa only [List.length_map] using hlen)
  intro i hi hi'
  rw [List.getElem_map]
  exact h i (by simpa only [List.length_map] using hi)

/-- Both flags yield a folded type when no constructor index is stored. -/
@[simp] theorem Value.toBC_adt_none (T : String) (flag : Bool)
    (αs : List (Option Lifetime)) (τs : List BC.Value) (vs : List Value) :
    (Value.adt T none flag αs τs vs).toBC = .adt T αs τs := by
  cases flag with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC]

/-- Case analysis of a total functional equality. Every function equation is
    covered, including constructor flags with no index. Recursive images are
    equalities, not derivations of a separate conversion relation. -/
theorem Value.toBC_cases {v : Value} {τ : BC.Value} (h : v.toBC = τ) {P : Prop}
    (lit : ∀ {lv}, v = .lit lv → τ = lv.toType → P)
    (var : ∀ {name inner}, v = .var name inner → τ = .var name → P)
    (tuple : ∀ {vs : List Value} {τs : List BC.Value},
      v = .tuple vs → τ = .tuple τs → (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length), vs[i].toBC = τs[i]) → P)
    (mutLoanVisible : ∀ {ℓ α₀ α τ_f τs},
      v = .mutLoan true ℓ α₀ α τ_f τs →
      τ = .mutLoan α (latestFuture τ_f τs) → P)
    (mutLoanHidden : ∀ {ℓ α₀ α τ_f τs},
      v = .mutLoan false ℓ α₀ α τ_f τs → τ = latestFuture τ_f τs → P)
    (mutBorrow : ∀ {ℓ α₀ α τ_p inner τ_c},
      v = .mutBorrow ℓ α₀ α τ_p inner → inner.toBC = τ_c →
      τ = .mutBorrow α τ_p τ_c → P)
    (adt : ∀ {T index αs τs vs},
      v = .adt T index false αs τs vs → τ = .adt T αs τs → P)
    (cons : ∀ {T index αs τs vs} {fields : List BC.Value},
      v = .adt T (some index) true αs τs vs → (hlen : vs.length = fields.length) →
      (∀ i (hi : i < vs.length), vs[i].toBC = fields[i]) →
      τ = .cons T index αs τs fields → P)
    (deadMutBorrow : ∀ {α τ_p τ_c inner},
      v = .deadMutBorrow α τ_p τ_c inner → τ = .mutBorrow α τ_p τ_c → P)
    (virtualMutLoan : ∀ {α₀ α inner τ_f τs},
      v = .virtualMutLoan α₀ α inner τ_f τs →
      τ = .mutLoan (some α) (latestFuture τ_f τs) → P)
    (cyclicMutLoanVisible : ∀ {ℓ α τ_f τs},
      v = .cyclicMutLoan true ℓ α τ_f τs →
      τ = .mutLoan α (latestFuture τ_f τs) → P)
    (cyclicMutLoanHidden : ∀ {ℓ α τ_f τs},
      v = .cyclicMutLoan false ℓ α τ_f τs → τ = latestFuture τ_f τs → P)
    (cyclicMutBorrow : ∀ {ℓ α τ_p τ_c inner},
      v = .cyclicMutBorrow ℓ α τ_p τ_c inner → τ = .mutBorrow α τ_p τ_c → P)
    (fakeMutLoan : ∀ {α inner τ_inner},
      v = .fakeMutLoan α inner → inner.toBC = τ_inner → τ = .mutLoan α τ_inner → P)
    (shrLoanVisible : ∀ {ℓ α inner τ_inner},
      v = .shrLoan true ℓ α inner → inner.toBC = τ_inner → τ = .shrLoan α τ_inner → P)
    (shrLoanHidden : ∀ {ℓ α inner τ_inner},
      v = .shrLoan false ℓ α inner → inner.toBC = τ_inner → τ = τ_inner → P)
    (shrBorrow : ∀ {ℓ Q α₀ τ₀ α τ_inner},
      v = .shrBorrow ℓ Q α₀ τ₀ α τ_inner → τ = .shrBorrow α τ_inner → P)
    (deadShrBorrow : ∀ {α τ_inner inner},
      v = .deadShrBorrow α τ_inner inner → τ = .shrBorrow α τ_inner → P)
    (box : ∀ {inner τ_inner},
      v = .box inner → inner.toBC = τ_inner → τ = .box τ_inner → P)
    (bot : ∀ {inner τ_inner},
      v = .bot inner τ_inner → τ = .bot τ_inner → P)
    (unindexed : ∀ {T αs τs vs},
      v = .adt T none true αs τs vs → τ = .adt T αs τs → P) :
    P := by
  cases v with
  | lit lv => exact lit rfl (by simpa only [Value.toBC] using h.symm)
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
  | mutBorrow ℓ α₀ α τ_p inner =>
      exact mutBorrow rfl rfl (by simpa only [Value.toBC] using h.symm)
  | deadMutBorrow α τ_p τ_c inner =>
      exact deadMutBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | cyclicMutLoan vis ℓ α τ_f τs =>
      cases vis with
      | false => exact cyclicMutLoanHidden rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact cyclicMutLoanVisible rfl (by simpa only [Value.toBC] using h.symm)
  | cyclicMutBorrow ℓ α τ_p τ_c inner =>
      exact cyclicMutBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | virtualMutLoan α₀ α inner τ_f τs =>
      exact virtualMutLoan rfl (by simpa only [Value.toBC] using h.symm)
  | fakeMutLoan α inner =>
      exact fakeMutLoan rfl rfl (by simpa only [Value.toBC] using h.symm)
  | shrLoan vis ℓ α inner =>
      cases vis with
      | false => exact shrLoanHidden rfl rfl (by simpa only [Value.toBC] using h.symm)
      | true => exact shrLoanVisible rfl rfl (by simpa only [Value.toBC] using h.symm)
  | shrBorrow ℓ Q α₀ τ₀ α τ_inner =>
      exact shrBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | deadShrBorrow α τ_inner inner =>
      exact deadShrBorrow rfl (by simpa only [Value.toBC] using h.symm)
  | box inner =>
      exact box rfl rfl (by simpa only [Value.toBC] using h.symm)
  | adt T index flag αs τs vs =>
      cases flag with
      | false => exact adt rfl (by simpa only [Value.toBC] using h.symm)
      | true =>
          cases index with
          | none => exact unindexed rfl (by simpa only [Value.toBC] using h.symm)
          | some index =>
              apply cons (fields := vs.map Value.toBC) rfl (by simp)
                (fun i hi => (List.getElem_map Value.toBC).symm)
              simpa only [Value.toBC] using h.symm
  | bot inner τ_inner =>
      exact bot rfl (by simpa only [Value.toBC] using h.symm)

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

mutual
/-- Constructor-index shape information implied by well-formedness.
    This constrains only children inspected by conversion; the total function
    itself does not require this predicate or imply it from an equality. -/
def Value.ConsIndexed : Value → Prop
  | .lit _ => True
  | .var _ _ => True
  | .tuple vs => Values.ConsIndexed vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ v => v.ConsIndexed
  | .deadMutBorrow .. => True
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow .. => True
  | .virtualMutLoan .. => True
  | .fakeMutLoan _ v => v.ConsIndexed
  | .shrLoan _ _ _ v => v.ConsIndexed
  | .shrBorrow .. => True
  | .deadShrBorrow .. => True
  | .box v => v.ConsIndexed
  | .adt _ n? cons _ _ vs =>
      cons = true → n?.isSome ∧ Values.ConsIndexed vs
  | .bot .. => True

def Values.ConsIndexed : List Value → Prop
  | [] => True
  | v :: vs => v.ConsIndexed ∧ Values.ConsIndexed vs
end

mutual
/-- A transitive strengthening of `Value.ConsIndexed`: it descends into the fields of
    an ADT whatever the `cons` flag, whereas `Value.ConsIndexed` only constrains them
    when the value is seen as a constructor application.

    `Value.ConsIndexed` alone is not preserved by ordinary subtyping: `Subtype-Adt`
    may fold a constructor application (`cons = true`, `cons' = false`) and a later
    step may unfold it again, and the intermediate value carries no information about
    its fields. This predicate closes that gap and, unlike `Value.WellFormed`, is
    strong enough to be pushed through `Subtype-Trans`. -/
def Value.ConsIndexedDeep : Value → Prop
  | .lit _ => True
  | .var _ _ => True
  | .tuple vs => Values.ConsIndexedDeep vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ v => v.ConsIndexedDeep
  | .deadMutBorrow .. => True
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ v => v.ConsIndexedDeep
  /- Unlike `Value.ConsIndexed`, this descends into the payload of a virtual
     mutable loan: its dead-left subtype chain may expose the payload. -/
  | .virtualMutLoan _ _ v _ _ => v.ConsIndexedDeep
  | .fakeMutLoan _ v => v.ConsIndexedDeep
  | .shrLoan _ _ _ v => v.ConsIndexedDeep
  | .shrBorrow .. => True
  | .deadShrBorrow .. => True
  | .box v => v.ConsIndexedDeep
  | .adt _ n? cons _ _ vs =>
      (cons = true → n?.isSome) ∧ Values.ConsIndexedDeep vs
  | .bot .. => True

def Values.ConsIndexedDeep : List Value → Prop
  | [] => True
  | v :: vs => v.ConsIndexedDeep ∧ Values.ConsIndexedDeep vs
end

mutual
theorem Value.ConsIndexedDeep.toConsIndexed :
    ∀ (v : Value), v.ConsIndexedDeep → v.ConsIndexed
  | .lit _, _ => trivial
  | .var _ _, _ => trivial
  | .tuple vs, h => Values.ConsIndexedDeep.toConsIndexed vs h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ v, h => Value.ConsIndexedDeep.toConsIndexed v h
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow .., _ => trivial
  | .virtualMutLoan .., _ => trivial
  | .fakeMutLoan _ v, h => Value.ConsIndexedDeep.toConsIndexed v h
  | .shrLoan _ _ _ v, h => Value.ConsIndexedDeep.toConsIndexed v h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .box v, h => Value.ConsIndexedDeep.toConsIndexed v h
  | .adt _ _ _ _ _ vs, h =>
      fun hc => ⟨h.1 hc, Values.ConsIndexedDeep.toConsIndexed vs h.2⟩
  | .bot .., _ => trivial

private theorem Values.ConsIndexedDeep.toConsIndexed :
    ∀ (vs : List Value), Values.ConsIndexedDeep vs → Values.ConsIndexed vs
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.ConsIndexedDeep.toConsIndexed v h.1,
        Values.ConsIndexedDeep.toConsIndexed vs h.2⟩
end

theorem Values.ConsIndexedDeep.get {vs : List Value}
    (h : Values.ConsIndexedDeep vs) (i : Nat) (hi : i < vs.length) :
    vs[i].ConsIndexedDeep := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.ConsIndexedDeep.of_get : ∀ (vs : List Value),
    (∀ i (hi : i < vs.length), vs[i].ConsIndexedDeep) → Values.ConsIndexedDeep vs
  | [], _ => trivial
  | v :: vs, h =>
      ⟨h 0 (by simp),
        Values.ConsIndexedDeep.of_get vs
          (fun i hi => h (i + 1) (by simpa using hi))⟩

theorem Values.ConsIndexed.get {vs : List Value}
    (h : Values.ConsIndexed vs) (i : Nat) (hi : i < vs.length) :
    vs[i].ConsIndexed := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.ConsIndexed.of_get : ∀ (vs : List Value),
    (∀ i (hi : i < vs.length), vs[i].ConsIndexed) → Values.ConsIndexed vs := by
  intro vs
  induction vs with
  | nil => intro _; trivial
  | cons v vs ihTail =>
      intro hpoint
      exact ⟨hpoint 0 (by simp),
        ihTail (fun i hi => hpoint (i + 1) (by simp; omega))⟩

private theorem latestFuture_sizeOf_le (τ_f : BC.Value)
    (τs : List BC.Value) :
    sizeOf (latestFuture τ_f τs) ≤ sizeOf τ_f + sizeOf τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture, List.cons.sizeOf_spec]
      have h := ih τ
      omega

/-- Pointwise size bounds on two lists lift to a size bound on the lists. -/
private theorem sizeOf_le_list : ∀ (vs : List Value) (τs : List BC.Value),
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

mutual
/-- Structural size bound for total conversion, including unindexed constructors. -/
theorem Value.toBC_sizeOf_le (v : Value) : sizeOf v.toBC ≤ 2 * sizeOf v := by
  cases v with
  | lit lv =>
      cases lv with
      | bool b =>
          simp [Value.toBC, Value.lit.sizeOf_spec, BC.Value.lit.sizeOf_spec,
            BC.Literal.Val.toType, BC.Literal.Val.ty]
      | u32 n =>
          simp [Value.toBC, Value.lit.sizeOf_spec, BC.Value.lit.sizeOf_spec,
            BC.Literal.Val.toType, BC.Literal.Val.ty]
          omega
      | i32 n =>
          simp [Value.toBC, Value.lit.sizeOf_spec, BC.Value.lit.sizeOf_spec,
            BC.Literal.Val.toType, BC.Literal.Val.ty]
          omega
  | var name inner =>
      simp only [Value.toBC, Value.var.sizeOf_spec, BC.Value.var.sizeOf_spec]
      omega
  | tuple vs =>
      have h := Values.toBC_sizeOf_le vs
      simp only [Value.toBC, Value.tuple.sizeOf_spec, BC.Value.tuple.sizeOf_spec]
      omega
  | mutLoan vis ℓ α₀ α τ_f τs =>
      have h := latestFuture_sizeOf_le τ_f τs
      cases vis with
      | false =>
          simp only [Value.toBC, Value.mutLoan.sizeOf_spec]
          omega
      | true =>
          simp only [Value.toBC, Value.mutLoan.sizeOf_spec,
            BC.Value.mutLoan.sizeOf_spec, Option.some.sizeOf_spec]
          omega
  | mutBorrow ℓ α₀ α τ_p inner =>
      have h := Value.toBC_sizeOf_le inner
      simp only [Value.toBC, Value.mutBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec]
      omega
  | deadMutBorrow α τ_p τ_c inner =>
      simp only [Value.toBC, Value.deadMutBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec]
      omega
  | cyclicMutLoan vis ℓ α τ_f τs =>
      have h := latestFuture_sizeOf_le τ_f τs
      cases vis with
      | false =>
          simp only [Value.toBC, Value.cyclicMutLoan.sizeOf_spec]
          omega
      | true =>
          simp only [Value.toBC, Value.cyclicMutLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec]
          omega
  | cyclicMutBorrow ℓ α τ_p τ_c inner =>
      simp only [Value.toBC, Value.cyclicMutBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec]
      omega
  | virtualMutLoan α₀ α inner τ_f τs =>
      have h := latestFuture_sizeOf_le τ_f τs
      simp only [Value.toBC, Value.virtualMutLoan.sizeOf_spec,
        BC.Value.mutLoan.sizeOf_spec, Option.some.sizeOf_spec]
      omega
  | fakeMutLoan α inner =>
      have h := Value.toBC_sizeOf_le inner
      simp only [Value.toBC, Value.fakeMutLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec]
      omega
  | shrLoan vis ℓ α inner =>
      have h := Value.toBC_sizeOf_le inner
      cases vis with
      | false =>
          simp only [Value.toBC, Value.shrLoan.sizeOf_spec]
          omega
      | true =>
          simp only [Value.toBC, Value.shrLoan.sizeOf_spec, BC.Value.shrLoan.sizeOf_spec]
          omega
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      simp only [Value.toBC, Value.shrBorrow.sizeOf_spec, BC.Value.shrBorrow.sizeOf_spec]
      omega
  | deadShrBorrow α τ inner =>
      simp only [Value.toBC, Value.deadShrBorrow.sizeOf_spec, BC.Value.shrBorrow.sizeOf_spec]
      omega
  | box inner =>
      have h := Value.toBC_sizeOf_le inner
      simp only [Value.toBC, Value.box.sizeOf_spec, BC.Value.box.sizeOf_spec]
      omega
  | adt T n cons αs τs vs =>
      cases cons with
      | false =>
          simp only [Value.toBC, Value.adt.sizeOf_spec, BC.Value.adt.sizeOf_spec]
          omega
      | true =>
          cases n with
          | none =>
              simp only [Value.toBC, Value.adt.sizeOf_spec, BC.Value.adt.sizeOf_spec]
              omega
          | some n =>
              have h := Values.toBC_sizeOf_le vs
              simp only [Value.toBC, Value.adt.sizeOf_spec, BC.Value.cons.sizeOf_spec,
                Option.some.sizeOf_spec]
              omega
  | bot inner τ =>
      simp only [Value.toBC, Value.bot.sizeOf_spec, BC.Value.bot.sizeOf_spec]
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
private theorem ToBC.sizeOf_le {v : Value} {τ : BC.Value}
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

end BorrowCheck.LLBCA

end
