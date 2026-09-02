module

public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

namespace BorrowCheck.LLBCA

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
/-- Exactly the domain of the `ToBC` conversion judgement: it mirrors the
    recursion of `ToBC` and rules out the only shape that has no conversion
    rule.

    `ToBc-Cons` (doc/Proofs/llbca.typ) only applies to `Adt T n true …`, and
    `ToBc-Adt` only to `Adt T n? false …`; so the degenerate shape
    `Adt T ∅ true …` has no conversion to BC. Sub-values that `ToBC` never
    descends into (the payload of a variable, of a dead borrow, of a virtual
    mutable loan, or of a bottom) are unconstrained. The predicate is implied by
    `Value.WellFormed` (see `Value.WellFormed.consIndexed`) and, conversely,
    holds of every convertible value (see `ToBC.consIndexed`). -/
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
  -- unlike `Value.ConsIndexed` this descends into the payload of a virtual mutable
  -- loan: `Subtype-VirtualMutableLoan-Dead-Left` replaces the whole value by the last
  -- element of a chain that starts at the payload, so the payload's invariant is what
  -- carries over to the target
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

theorem ToBC.total {v : Value} (hv : v.ConsIndexed) : ToBC v v.toBC := by
  have key : ∀ n, ∀ v : Value, v.ConsIndexed → sizeOf v < n → ToBC v v.toBC := by
    intro n
    induction n with
    | zero =>
        intro v _ hsize
        omega
    | succ n ih =>
        intro v hv hsize
        cases v with
        | lit lv =>
            exact ToBC.lit rfl (by simp only [Value.toBC])
        | var name v =>
            exact ToBC.var rfl (by simp only [Value.toBC])
        | tuple vs =>
            exact ToBC.tuple (τs := vs.map Value.toBC)
              rfl (by simp only [Value.toBC]) (by simp)
              (fun i hi => by
                simpa only [List.getElem_map] using
                  ih vs[i] (hv.get i hi) (by
                    have hcomponent := Value.getElem_size_lt vs i hi
                    omega))
        | mutLoan vis ℓ α₀ α τ_f τ_seq =>
            /- ToBc-MutLoan-Visible and ToBc-MutLoan-Hidden produce different BC
               images, so the visibility flag has to be split on. -/
            cases vis with
            | false =>
                exact ToBC.mutLoanHidden rfl (by simp only [Value.toBC])
            | true =>
                exact ToBC.mutLoanVisible rfl (by simp only [Value.toBC])
        | mutBorrow ℓ α₀ α τ_p v_c =>
            exact ToBC.mutBorrow rfl
              (ih v_c hv (by simp_all; omega))
              (by simp only [Value.toBC])
        | deadMutBorrow α τ_p τ_c v_inner =>
            exact ToBC.deadMutBorrow rfl (by simp only [Value.toBC])
        | cyclicMutLoan vis ℓ α τ_f τ_seq =>
            /- As for an ordinary mutable loan, the visible and hidden rules
               produce different BC images. -/
            cases vis with
            | false =>
                exact ToBC.cyclicMutLoanHidden rfl (by simp only [Value.toBC])
            | true =>
                exact ToBC.cyclicMutLoanVisible rfl (by simp only [Value.toBC])
        | cyclicMutBorrow ℓ τ_p τ_c v_c =>
            exact ToBC.cyclicMutBorrow rfl (by simp only [Value.toBC])
        | virtualMutLoan α_s α v τ_s τ_f =>
            exact ToBC.virtualMutLoan rfl (by simp only [Value.toBC])
        | fakeMutLoan α v =>
            exact ToBC.fakeMutLoan rfl
              (ih v hv (by simp_all; omega))
              (by simp only [Value.toBC])
        | shrLoan vis ℓ α v =>
            /- As for a mutable loan, ToBc-SharedLoan-Visible and
               ToBc-SharedLoan-Hidden produce different BC images: the hidden
               loan disappears entirely. -/
            cases vis with
            | false =>
                exact ToBC.shrLoanHidden rfl
                  (ih v hv (by simp_all; omega))
                  (by simp only [Value.toBC])
            | true =>
                exact ToBC.shrLoanVisible rfl
                  (ih v hv (by simp_all; omega))
                  (by simp only [Value.toBC])
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            exact ToBC.shrBorrow rfl (by simp only [Value.toBC])
        | deadShrBorrow α τ v_inner =>
            exact ToBC.deadShrBorrow rfl (by simp only [Value.toBC])
        | box v =>
            exact ToBC.box rfl
              (ih v hv (by simp_all; omega))
              (by simp only [Value.toBC])
        | adt T n? cons αs τs vs =>
            match hn : n?, hc : cons with
            | some n, true =>
                refine ToBC.cons (μs := vs.map Value.toBC) rfl (by simp)
                  (fun k hk => by
                    simpa only [List.getElem_map] using
                      ih vs[k] ((hv rfl).2.get k hk) (by
                        have hfield := Values.getElem_sizeOf_lt vs k hk
                        simp only [Value.adt.sizeOf_spec] at hsize
                        omega))
                  (by simp only [Value.toBC])
            | none, false =>
                exact ToBC.adt rfl (by simp only [Value.toBC])
            | some n, false =>
                exact ToBC.adt rfl (by simp only [Value.toBC])
            | none, true =>
                -- Excluded by `Value.ConsIndexed`: `ToBc-Cons` needs a
                -- constructor index and `ToBc-Adt` needs `cons = false`, so
                -- `Adt T ∅ true …` has no conversion to BC.
                exact absurd (hv rfl).1 (by simp)
        | bot v τ =>
            exact ToBC.bot rfl (by simp only [Value.toBC])
  exact key (sizeOf v + 1) v hv (Nat.lt_succ_self _)

/-- The relational conversion agrees with `Value.toBC`. -/
theorem ToBC.toBC_eq {v : Value} {τ : BC.Value} (h : ToBC v τ) : v.toBC = τ := by
  induction h with
  | lit hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | var hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | tuple hv hτ hlen _ ih =>
      subst hv
      subst hτ
      simp only [Value.toBC, BC.Value.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  | mutLoanVisible hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | mutLoanHidden hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | mutBorrow hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | deadMutBorrow hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | cyclicMutLoanVisible hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | cyclicMutLoanHidden hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | cyclicMutBorrow hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | virtualMutLoan hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | fakeMutLoan hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | shrLoanVisible hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | shrLoanHidden hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | shrBorrow hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | deadShrBorrow hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm
  | box hv _ hτ ih => subst hv; subst hτ; simp only [Value.toBC, ih]
  | adt hv hτ =>
      subst hv
      subst hτ
      simp only [Value.toBC]
  | cons hv hlen _ hτ ih =>
      subst hv
      subst hτ
      simp only [Value.toBC, BC.Value.cons.injEq, true_and]
      apply List.ext_getElem
      · simpa using hlen
      · intro k hk hk'
        simpa only [List.getElem_map] using ih k (by simpa using hk)
  | bot hv hτ => subst hv; simpa only [Value.toBC] using hτ.symm

theorem Values.ConsIndexed.of_get : ∀ (vs : List Value),
    (∀ i (hi : i < vs.length), vs[i].ConsIndexed) → Values.ConsIndexed vs := by
  intro vs
  induction vs with
  | nil => intro _; trivial
  | cons v vs ihTail =>
      intro hpoint
      exact ⟨hpoint 0 (by simp),
        ihTail (fun i hi => hpoint (i + 1) (by simp; omega))⟩

/-- Every convertible value lies in the domain of the conversion. -/
theorem ToBC.consIndexed {v : Value} {τ : BC.Value} (h : ToBC v τ) :
    v.ConsIndexed := by
  induction h with
  | lit hv _ => subst hv; trivial
  | var hv _ => subst hv; trivial
  | tuple hv _ hlen _ ih =>
      subst hv
      exact Values.ConsIndexed.of_get _ (fun i hi => ih i hi)
  | mutLoanVisible hv _ => subst hv; trivial
  | mutLoanHidden hv _ => subst hv; trivial
  | mutBorrow hv _ _ ih => subst hv; exact ih
  | adt hv _ => subst hv; exact fun hc => by simp at hc
  | cons hv hlen _ _ ih =>
      subst hv
      exact fun _ => ⟨rfl, Values.ConsIndexed.of_get _ (fun k hk => ih k hk)⟩
  | deadMutBorrow hv _ => subst hv; trivial
  | cyclicMutLoanVisible hv _ => subst hv; trivial
  | cyclicMutLoanHidden hv _ => subst hv; trivial
  | cyclicMutBorrow hv _ => subst hv; trivial
  | virtualMutLoan hv _ => subst hv; trivial
  | fakeMutLoan hv _ _ ih => subst hv; exact ih
  | shrLoanVisible hv _ _ ih => subst hv; exact ih
  | shrLoanHidden hv _ _ ih => subst hv; exact ih
  | shrBorrow hv _ => subst hv; trivial
  | deadShrBorrow hv _ => subst hv; trivial
  | box hv _ _ ih => subst hv; exact ih
  | bot hv _ => subst hv; trivial

private theorem toBC_iff {v : Value} {τ : BC.Value} (hv : v.ConsIndexed) :
    ToBC v τ ↔ v.toBC = τ :=
  ⟨ToBC.toBC_eq, fun h => h ▸ ToBC.total hv⟩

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

/-- Exact BC conversion does not increase structural size. -/
private theorem ToBC.sizeOf_le {v : Value} {τ : BC.Value}
    (h : ToBC v τ) : sizeOf τ ≤ 2 * sizeOf v := by
  induction h with
  | lit hv hτ =>
      subst hv
      subst hτ
      rename_i lv
      cases lv with
      | bool b =>
          simp [Value.lit.sizeOf_spec, BC.Value.lit.sizeOf_spec,
            BC.Literal.Val.toType, BC.Literal.Val.ty]
      | u32 n =>
          simp [Value.lit.sizeOf_spec, BC.Value.lit.sizeOf_spec,
            BC.Literal.Val.toType, BC.Literal.Val.ty]
          omega
      | i32 n =>
          simp [Value.lit.sizeOf_spec, BC.Value.lit.sizeOf_spec,
            BC.Literal.Val.toType, BC.Literal.Val.ty]
          omega
  | var hv hτ =>
      subst hv
      subst hτ
      simp [Value.var.sizeOf_spec, BC.Value.var.sizeOf_spec]
      omega
  | tuple hv hτ hlen _ ih =>
      subst hv
      subst hτ
      rename_i source target hconv
      have hlists := sizeOf_le_list source target hlen ih
      simp only [Value.tuple.sizeOf_spec, BC.Value.tuple.sizeOf_spec]
      omega
  | mutLoanVisible hv hτ =>
      subst hv
      subst hτ
      rename_i ℓ α₀ α τ_f τ_seq
      simp only [Value.mutLoan.sizeOf_spec,
        BC.Value.mutLoan.sizeOf_spec, Option.some.sizeOf_spec]
      have hlatest := latestFuture_sizeOf_le τ_f τ_seq
      omega
  | mutLoanHidden hv hτ =>
      subst hv
      subst hτ
      rename_i ℓ α₀ α τ_f τ_seq
      simp only [Value.mutLoan.sizeOf_spec]
      have hlatest := latestFuture_sizeOf_le τ_f τ_seq
      omega
  | mutBorrow hv _ hτ ih =>
      subst hv
      subst hτ
      simp only [Value.mutBorrow.sizeOf_spec,
        BC.Value.mutBorrow.sizeOf_spec]
      omega
  | deadMutBorrow hv hτ =>
      subst hv
      subst hτ
      simp [Value.deadMutBorrow.sizeOf_spec,
        BC.Value.mutBorrow.sizeOf_spec]
      omega
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      rename_i α₀ α v_inner τ_f τ_seq
      simp only [Value.virtualMutLoan.sizeOf_spec,
        BC.Value.mutLoan.sizeOf_spec, Option.some.sizeOf_spec]
      have hlatest := latestFuture_sizeOf_le τ_f τ_seq
      omega
  | cyclicMutLoanVisible hv hτ =>
      subst hv
      subst hτ
      rename_i ℓ α τ_f τ_seq
      simp only [Value.cyclicMutLoan.sizeOf_spec,
        BC.Value.mutLoan.sizeOf_spec]
      have hlatest := latestFuture_sizeOf_le τ_f τ_seq
      omega
  | cyclicMutLoanHidden hv hτ =>
      subst hv
      subst hτ
      rename_i ℓ α τ_f τ_seq
      simp only [Value.cyclicMutLoan.sizeOf_spec]
      have hlatest := latestFuture_sizeOf_le τ_f τ_seq
      omega
  | cyclicMutBorrow hv hτ =>
      subst hv
      subst hτ
      simp [Value.cyclicMutBorrow.sizeOf_spec,
        BC.Value.mutBorrow.sizeOf_spec]
      omega
  | fakeMutLoan hv _ hτ ih =>
      subst hv
      subst hτ
      simp only [Value.fakeMutLoan.sizeOf_spec,
        BC.Value.mutLoan.sizeOf_spec]
      omega
  | shrLoanVisible hv _ hτ ih =>
      subst hv
      subst hτ
      simp only [Value.shrLoan.sizeOf_spec,
        BC.Value.shrLoan.sizeOf_spec]
      omega
  | shrLoanHidden hv _ hτ ih =>
      subst hv
      subst hτ
      simp only [Value.shrLoan.sizeOf_spec]
      omega
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      simp only [Value.shrBorrow.sizeOf_spec,
        BC.Value.shrBorrow.sizeOf_spec]
      omega
  | deadShrBorrow hv hτ =>
      subst hv
      subst hτ
      simp [Value.deadShrBorrow.sizeOf_spec,
        BC.Value.shrBorrow.sizeOf_spec]
      omega
  | box hv _ hτ ih =>
      subst hv
      subst hτ
      simp only [Value.box.sizeOf_spec, BC.Value.box.sizeOf_spec]
      omega
  | adt hv hτ =>
      subst hv
      subst hτ
      simp only [Value.adt.sizeOf_spec, BC.Value.adt.sizeOf_spec]
      omega
  | cons hv hlen _ hτ ih =>
      subst hv
      subst hτ
      rename_i source target hconv
      have hlists := sizeOf_le_list source target hlen ih
      simp only [Value.adt.sizeOf_spec, BC.Value.cons.sizeOf_spec,
        Option.some.sizeOf_spec]
      omega
  | bot hv hτ =>
      subst hv
      subst hτ
      simp [Value.bot.sizeOf_spec, BC.Value.bot.sizeOf_spec]
      omega

@[simp] theorem Env.toBC_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).toBC = Ω.toBC := by
  rfl

@[simp] theorem Env.toBC_consAnonList (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).toBC = Ω.toBC := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Env.consAnonList_cons, Env.toBC_consAnon, ih]

@[simp] theorem bindingsToBC_consAnon (b : TypedBinder) (v : Value)
    (rest : List (TypedBinder × Value)) (hb : b.binder = .anon) :
    bindingsToBC ((b, v) :: rest) = bindingsToBC rest := by
  simp [bindingsToBC, hb]

@[simp] theorem bindingsToBC_consNamed (b : TypedBinder) (x : String) (v : Value)
    (rest : List (TypedBinder × Value)) (hb : b.binder = .named x) :
    bindingsToBC ((b, v) :: rest) = (x, v.toBC) :: bindingsToBC rest := by
  simp [bindingsToBC, hb]

end BorrowCheck.LLBCA

end
