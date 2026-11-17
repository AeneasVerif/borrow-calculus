module

public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight

/-!
# Congruence images of value paths in types (rounds m80I, m86I)

`reports/bc3-wI-m80.md` (ACT-TU), `reports/bc3-wI-m86.md` (round R2). Proof-only.

* `Value.CongAt_m80I` (moved here from `Call/Frame/ExitActTU.lean` in round m86I; round m94A: the
  transparent `-Right` layers of the type, the visible / invisible shared-loan steps): the
  congruence image of a value path in a type, following the value and the type together, with no
  reference to lifetimes and no step below a `⊥` type; `Value.CongAt_m80I.exact`: in the value's
  own view the image is the view of the node read there (round m94A);
* `Env.ActWrapCrossImg_m80I` (restated in round m86I): the clause an activated WRAP records about
  the mutable borrows it crosses — some node between each crossed borrow's dereference and the
  wrapped node (both included) is at a congruence `⊥` of the stored type. It is a conjunct of
  `Env.ExitWrapStepAct` (guarded by "outer frame");
* `Value.congAt_of_subtypeTF_m86I`: a trans-free subtyping `toBC v ≤ τ` and a structural path of
  `v` whose image is a structural path of `τ`, with no crossed mutable borrow related only by
  Subtype-MutableBorrow-Dead-Right, give the congruence image;
* producers of the clause: no crossing (`Env.ActWrapCrossImg_m80I.fml_of_noCross_m86I`), and a
  congruence `⊥` below every crossing (`Env.ActWrapCrossImg_m80I.fml_of_prefix_m86I`).

No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m80I; loan steps and shared-loan fixes in round m94A): **the congruence
    image of the path `P` of the value `v` in the type `τ` is `u`**. Every step follows a value node
    and the type constructor a congruence rule of the subtyping compares it with: a box, a mutable
    borrow at its current type, a tuple, a constructor value at a constructor type or at its ADT
    type (declared field types), a fake mutable loan at a mutable-loan type, a visible shared loan
    at a shared-loan type, a live reservation at the current type of a reserved-loan type, a
    conditional value at a conditional type. An invisible shared loan is transparent (its view is
    its content's view: the type is not consumed). Round m94A (`reports/bc3-wC-m85.md` (e)): the
    transparent `-Right` layers of the type are passed without consuming a path element
    (Subtype-MutableLoan-Right / -RightForget, -SharedLoan-Right, -ReservedLoan-Right into the
    mutable-loan type of the future type, -ReservedBorrow-Right into the mutable-borrow type it
    reverses), each guarded by "the value's own view is not such a node", so that the image in the
    value's own view is exact (`Value.CongAt_m80I.exact`). Lifetimes are not read. -/
inductive Value.CongAt_m80I (D : BC.DeclCtx) : Value → BC.Ty → PathElems → BC.Ty → Prop
  | nil {v : Value} {τ : BC.Ty} : Value.CongAt_m80I D v τ [] τ
  | box {w : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.CongAt_m80I D w τ P u → Value.CongAt_m80I D (.box w) (.box τ) (.deref :: P) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {β : Option BC.LftVar} {τ_p τ_c u : BC.Ty} {P : PathElems} :
      Value.CongAt_m80I D w τ_c P u →
      Value.CongAt_m80I D (.mutBorrow ℓ α₀ α τp0 τp w) (.mutBorrow β τ_p τ_c) (.deref :: P) u
  | tuple {ws : List Value} {τs : List BC.Ty} {i : Nat} {w : Value} {τ u : BC.Ty}
      {P : PathElems} :
      ws[i]? = some w → τs[i]? = some τ → Value.CongAt_m80I D w τ P u →
      Value.CongAt_m80I D (.tuple ws) (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τs υs : List BC.Ty} {k : Nat} {w : Value} {υ u : BC.Ty} {P : PathElems} :
      vs[k]? = some w → υs[k]? = some υ → Value.CongAt_m80I D w υ P u →
      Value.CongAt_m80I D (.adt T n true h τs' vs ηs ζ φ) (.cons T n τs υs) (.field k :: P) u
  | adt {T : String} {n : Nat} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
      {αsT : List (Option Lifetime)} {τsT : List BC.Ty} {k : Nat} {w : Value}
      {τ u : BC.Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → vs[k]? = some w →
      (T_d.fieldTypesExists n αsT τsT [])[k]? = some τ →
      Value.CongAt_m80I D w τ P u →
      Value.CongAt_m80I D (.adt T n true h τs' vs ηs ζ φ)
        (.adt T (αsT.map BC.LftVar.ofOpt) τsT) (.field k :: P) u
  | fakeMutLoan {γ : Option Lifetime} {w : Value} {β : Option BC.LftVar} {τ u : BC.Ty}
      {P : PathElems} :
      Value.CongAt_m80I D w τ P u →
      Value.CongAt_m80I D (.fakeMutLoan γ w) (.mutLoan β τ) (.loan :: P) u
  | shrLoan {ℓ : LoanId} {a : Option Lifetime} {w : Value} {β : Option BC.LftVar}
      {τ u : BC.Ty} {P : PathElems} :
      Value.CongAt_m80I D w τ P u →
      Value.CongAt_m80I D (.shrLoan true ℓ a w) (.shrLoan β τ) (.loan :: P) u
  | shrLoanInvis {ℓ : LoanId} {a : Option Lifetime} {w : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.CongAt_m80I D w τ P u →
      Value.CongAt_m80I D (.shrLoan false ℓ a w) τ (.loan :: P) u
  | resLoan {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
      {α' : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β' : Option BC.LftVar} {τ_f u : BC.Ty}
      {P : PathElems} :
      Value.CongAt_m80I D w τ_c P u →
      Value.CongAt_m80I D (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs)
        (.resLoan α' τ_p τ_c β' τ_f) (.loan :: P) u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ₀ τ₁ u : BC.Ty} {P : PathElems} :
      Value.CongAt_m80I D w (if b then τ₀ else τ₁) P u →
      Value.CongAt_m80I D (.ifThenElse s b w τ_i_0 τ') (.ifThenElse s τ₀ τ₁)
        (.ifThenElse :: P) u
  | tyMutLoan {w : Value} {ρ : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      (∀ ρ' τ', w.toBC ≠ .mutLoan ρ' τ') → Value.CongAt_m80I D w τ P u →
      Value.CongAt_m80I D w (.mutLoan ρ τ) P u
  | tyShrLoan {w : Value} {ρ : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      (∀ ρ' τ', w.toBC ≠ .shrLoan ρ' τ') → Value.CongAt_m80I D w τ P u →
      Value.CongAt_m80I D w (.shrLoan ρ τ) P u
  | tyResLoan {w : Value} {α β : Option BC.LftVar} {τ_p τ_c τ_f u : BC.Ty} {P : PathElems} :
      (∀ α' τ_p' τ_c' β' τ_f', w.toBC ≠ .resLoan α' τ_p' τ_c' β' τ_f') →
      Value.CongAt_m80I D w (.mutLoan β τ_f) P u →
      Value.CongAt_m80I D w (.resLoan α τ_p τ_c β τ_f) P u
  | tyResBorrow {w : Value} {α β : Option BC.LftVar} {τ_p τ_f u : BC.Ty} {P : PathElems} :
      (∀ α' τ_p' β' τ_f', w.toBC ≠ .resBorrow α' τ_p' β' τ_f') →
      Value.CongAt_m80I D w (.mutBorrow β τ_f τ_p) P u →
      Value.CongAt_m80I D w (.resBorrow α τ_p β τ_f) P u

/-- **Exact landing** (round m94A, port of m85C's `CongAtL.exact`): when the type is the BC view
    of the value itself, the congruence image of a path is the BC view of the node read there (the
    guards of the transparent type steps make them impossible in the value's own view; an invisible
    shared loan is transparent). So a `⊥` of the type is the view of the node: a `⊥` value, or a
    leaf whose view is a `⊥`, never a node holding a mutable borrow off `⊥` through visible
    nodes. -/
theorem Value.CongAt_m80I.exact {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.CongAt_m80I D v τ P u) : v.toBC = τ → ∃ n, Read v P n ∧ n.toBC = u := by
  induction h with
  | nil => exact fun he => ⟨_, .base rfl rfl, he⟩
  | box _ ih =>
      intro he
      simp only [Value.toBC, BC.Ty.box.injEq] at he
      obtain ⟨n, hr, hu⟩ := ih he
      exact ⟨n, Read.cons_iff.mpr ⟨_, rfl, hr⟩, hu⟩
  | mutBorrow _ ih =>
      intro he
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, -, hc⟩ := he
      obtain ⟨n, hr, hu⟩ := ih hc
      exact ⟨n, Read.cons_iff.mpr ⟨_, rfl, hr⟩, hu⟩
  | @tuple ws τs i w τ u P hw hτ _ ih =>
      intro he
      simp only [Value.toBC, BC.Ty.tuple.injEq] at he
      have hwτ : w.toBC = τ := by
        have := congrArg (fun l => l[i]?) he
        simp only [List.getElem?_map, hw, hτ, Option.map_some, Option.some.injEq] at this
        exact this
      obtain ⟨n, hr, hu⟩ := ih hwτ
      exact ⟨n, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hw], hr⟩, hu⟩
  | @cons T n h τs' vs ηs ζ φ τs υs k w υ u P hw hυ _ ih =>
      intro he
      simp only [Value.toBC, BC.Ty.cons.injEq] at he
      have hwτ : w.toBC = υ := by
        obtain ⟨-, -, -, hf⟩ := he
        have := congrArg (fun l => l[k]?) hf
        simp only [List.getElem?_map, hw, hυ, Option.map_some, Option.some.injEq] at this
        exact this
      obtain ⟨n', hr, hu⟩ := ih hwτ
      exact ⟨n', Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hw], hr⟩, hu⟩
  | adt _ _ _ _ _ =>
      intro he
      simp [Value.toBC] at he
  | fakeMutLoan _ ih =>
      intro he
      simp only [Value.toBC, BC.Ty.mutLoan.injEq] at he
      obtain ⟨n, hr, hu⟩ := ih he.2
      exact ⟨n, Read.cons_iff.mpr ⟨_, rfl, hr⟩, hu⟩
  | shrLoan _ ih =>
      intro he
      simp only [Value.toBC, BC.Ty.shrLoan.injEq] at he
      obtain ⟨n, hr, hu⟩ := ih he.2
      exact ⟨n, Read.cons_iff.mpr ⟨_, rfl, hr⟩, hu⟩
  | shrLoanInvis _ ih =>
      intro he
      simp only [Value.toBC] at he
      obtain ⟨n, hr, hu⟩ := ih he
      exact ⟨n, Read.cons_iff.mpr ⟨_, rfl, hr⟩, hu⟩
  | resLoan _ ih =>
      intro he
      simp only [Value.toBC, BC.Ty.resLoan.injEq] at he
      obtain ⟨-, -, hc, -⟩ := he
      obtain ⟨n, hr, hu⟩ := ih hc
      exact ⟨n, Read.cons_iff.mpr ⟨_, rfl, hr⟩, hu⟩
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P _ ih =>
      intro he
      have hw : w.toBC = if b then τ₀ else τ₁ := by
        cases b with
        | true =>
            simp only [Value.toBC, if_true, BC.Ty.ifThenElse.injEq] at he
            obtain ⟨-, h₁, -⟩ := he
            simpa using h₁
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.ifThenElse.injEq] at he
            obtain ⟨-, -, h₂⟩ := he
            simpa using h₂
      obtain ⟨n, hr, hu⟩ := ih hw
      exact ⟨n, Read.cons_iff.mpr ⟨_, rfl, hr⟩, hu⟩
  | tyMutLoan hne _ _ => exact fun he => absurd he (hne _ _)
  | tyShrLoan hne _ _ => exact fun he => absurd he (hne _ _)
  | tyResLoan hne _ _ => exact fun he => absurd he (hne _ _ _ _ _)
  | tyResBorrow hne _ _ => exact fun he => absurd he (hne _ _ _ _)

/-- **Congruence images compose** along a path split at a node read by the first part. -/
theorem Value.CongAt_m80I.append_m86I {v y : Value} {τ Y X : BC.Ty} {P₁ P₂ : PathElems}
    (h₁ : Value.CongAt_m80I D v τ P₁ Y) (hr : Read v P₁ y) (h₂ : Value.CongAt_m80I D y Y P₂ X) :
    Value.CongAt_m80I D v τ (P₁ ++ P₂) X := by
  induction h₁ generalizing y with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact h₂
  | box _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .box (ih hcr h₂)
  | mutBorrow _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .mutBorrow (ih hcr h₂)
  | tuple hw hτ _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hw] at hc
      cases hc
      exact .tuple hw hτ (ih hcr h₂)
  | cons hw hυ _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hw] at hc
      cases hc
      exact .cons hw hυ (ih hcr h₂)
  | adt hT hw hτ _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hw] at hc
      cases hc
      exact .adt hT hw hτ (ih hcr h₂)
  | fakeMutLoan _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .fakeMutLoan (ih hcr h₂)
  | shrLoan _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoan (ih hcr h₂)
  | shrLoanInvis _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoanInvis (ih hcr h₂)
  | resLoan _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .resLoan (ih hcr h₂)
  | ite _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .ite (ih hcr h₂)
  | tyMutLoan hne _ ih => exact .tyMutLoan hne (ih hr h₂)
  | tyShrLoan hne _ ih => exact .tyShrLoan hne (ih hr h₂)
  | tyResLoan hne _ ih => exact .tyResLoan hne (ih hr h₂)
  | tyResBorrow hne _ ih => exact .tyResBorrow hne (ih hr h₂)

/-- Proof-only (round m80I, restated in round m86I): **the clause an activated WRAP crossing a
    mutable borrow records**: for every mutable borrow of the content `c` crossed by the wrapped
    path `P` (at `P₁`, `P = P₁ ++ deref :: P₂`), some node between the borrow's dereference and
    the wrapped node (both included; `P₂ = P₃ ++ P₄`) is at a congruence `⊥` of the stored type
    `τ_s`. Round m86I: m80I's version asked the image of the whole `P` to be a `⊥`, which the
    congruence WRAP of `Env.ArlCongrWrapShape` (crate VE: the `⊥` above the wrapped node) cannot
    give, since a congruence image has no step below a `⊥`. -/
def Env.ActWrapCrossImg_m80I (D : BC.DeclCtx) (c : Value) (τ_s : BC.Ty) (P : PathElems) :
    Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = P₁ ++ .deref :: P₂ → Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ∃ (P₃ P₄ : PathElems) (A : BC.Ty), P₂ = P₃ ++ P₄ ∧
      Value.CongAt_m80I D c τ_s (P₁ ++ .deref :: P₃) (.bot A)

/-- **The clause with no mutable borrow crossed** (vacuous), below a fake loan. -/
theorem Env.ActWrapCrossImg_m80I.fml_of_noCross_m86I {γ : Option Lifetime} {v : Value}
    {R : PathElems} {τ_s : BC.Ty}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.ActWrapCrossImg_m80I D (.fakeMutLoan γ v) τ_s (.loan :: R) := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      exact absurd hr₁ (hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ α τ_p_0 τ_p w)

/-- **The clause from a congruence `⊥` below every crossing**, below a fake loan: the value path
    `R_N` (a prefix of `R`) has the congruence image `⊥ A` in `τ_f`, and no mutable borrow is read
    at `R_N` or below it on `R` (strictly above the wrapped node). -/
theorem Env.ActWrapCrossImg_m80I.fml_of_prefix_m86I {γ : Option Lifetime} {v : Value}
    {R R_N R_r : PathElems} {β : Option BC.LftVar} {τ_f A : BC.Ty}
    (hRN : R = R_N ++ R_r) (hcg : Value.CongAt_m80I D v τ_f R_N (.bot A))
    (hbelow : ∀ (c' R₂ : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R_r = c' ++ .deref :: R₂ →
      ¬ Read v (R_N ++ c') (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.ActWrapCrossImg_m80I D (.fakeMutLoan γ v) (.mutLoan β τ_f) (.loan :: R) := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      subst hRN
      rcases List.append_eq_append_iff.mp hR with ⟨a', h₁, h₂⟩ | ⟨c', hN, hT⟩
      · exact absurd (h₁ ▸ hr₁) (hbelow a' P₂ ℓ α₀ α τ_p_0 τ_p w h₂)
      · cases c' with
        | nil =>
            simp only [List.append_nil] at hN
            subst hN
            simp only [List.nil_append] at hT
            exact absurd (by rw [List.append_nil]; exact hr₁)
              (hbelow [] P₂ ℓ α₀ α τ_p_0 τ_p w (by rw [← hT]; rfl))
        | cons x c'' =>
            simp only [List.cons_append, List.cons.injEq] at hT
            obtain ⟨rfl, hT⟩ := hT
            refine ⟨c'', R_r, A, hT, ?_⟩
            rw [List.cons_append, ← hN]
            exact .fakeMutLoan hcg

/-- A prefix of a structural path is structural. -/
theorem Value.StructAlong.prefix_m86I :
    ∀ {P Q : PathElems} {v : Value}, v.StructAlong (P ++ Q) → v.StructAlong P
  | [], _, _, _ => trivial
  | e :: P, Q, v, hs => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              exact ⟨c, hc, Value.StructAlong.prefix_m86I hs'⟩
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref => exact Value.StructAlong.prefix_m86I (v := d) hs
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref => exact Value.StructAlong.prefix_m86I (v := d) hs
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hs'⟩ := hs
                  exact ⟨c, hc, Value.StructAlong.prefix_m86I hs'⟩
              | _ => exact (show False from hs).elim
          | false => simp [Value.StructAlong] at hs
      | _ => simp [Value.StructAlong] at hs

/-- The BC image of a path splits with the path. -/
theorem PathElems.toBCS_eq_append_m86I :
    ∀ {R : PathElems} {A B : BC.PathElems}, PathElems.toBCS R = A ++ B →
      ∃ R_a R_b, R = R_a ++ R_b ∧ PathElems.toBCS R_a = A ∧ PathElems.toBCS R_b = B := by
  intro R A
  induction A generalizing R with
  | nil => exact fun h => ⟨[], R, rfl, rfl, h⟩
  | cons a A ih =>
      intro B h
      cases R with
      | nil => simp [PathElems.toBCS] at h
      | cons e R =>
          have h' : PathElems.toBCS (e :: R) = PathElems.toBCS [e] ++ PathElems.toBCS R := by
            cases e with
            | field i => rfl
            | var | deref | loan | cycle | bot | ifThenElse => rfl
          have hlen : (PathElems.toBCS [e]).length = 1 := by
            cases e with
            | field i => rfl
            | var | deref | loan | cycle | bot | ifThenElse => rfl
          rw [h'] at h
          obtain ⟨x, hx⟩ : ∃ x, PathElems.toBCS [e] = [x] := by
            cases e with
            | field i => exact ⟨_, rfl⟩
            | var | deref | loan | cycle | bot | ifThenElse => exact ⟨_, rfl⟩
          rw [hx, List.cons_append, List.cons_append, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨R_a, R_b, rfl, ha, hb⟩ := ih h
          refine ⟨e :: R_a, R_b, rfl, ?_, hb⟩
          have h'' : PathElems.toBCS (e :: R_a) = PathElems.toBCS [e] ++ PathElems.toBCS R_a := by
            cases e with
            | field i => rfl
            | var | deref | loan | cycle | bot | ifThenElse => rfl
          rw [h'', hx, ha]
          rfl

/-- **A trans-free subtyping along a structural path gives the congruence image** (round m86I):
    if `toBC v ≤ τ` (trans-free, at any index), `R` is a structural path of `v` whose BC image is a
    structural path of `τ` reaching `X`, and no mutable borrow crossed by the image is related only
    by Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`), then `X` is the congruence
    image of `R` in `τ`. At each step the two heads are structural, so the subtyping is a
    congruence (Subtype-Refl, -Box, -Tuple, -Cons, -MutableBorrow, or Dead-Right whose congruence
    premises hold). -/
theorem Value.congAt_of_subtypeTF_m86I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (R : PathElems) {v : Value} {Α : BC.LftSet} {τ X : BC.Ty}, v.StructAlong R →
      BC.SubtypeTF D Δ Γ Α v.toBC τ → BC.Ty.StructAt τ (PathElems.toBCS R) X →
      ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α v.toBC τ (PathElems.toBCS R) →
      Value.CongAt_m80I D v τ R X
  | [], _, _, _, _, _, _, hst, _ => by
      cases hst
      exact .nil
  | e :: R, v, Α, τ, X, hs, h, hst, hdr => by
      cases v with
      | box d =>
          cases e with
          | deref =>
              have hs' : d.StructAlong R := hs
              simp only [PathElems.toBCS, Value.toBC] at hst hdr h
              cases hst with
              | box hst' =>
                  rename_i τ₀
                  have hlift : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α d.toBC τ₀
                      (PathElems.toBCS R) := by
                    rintro ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hd⟩
                    exact hdr ⟨.deref :: Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp [hQ],
                      .box hσ₁, .box hτ₁, by simpa only [BC.Ty.alphaS] using hd⟩
                  have hsub : BC.SubtypeTF D Δ Γ Α d.toBC τ₀ := by
                    cases h with
                    | refl he =>
                        cases he
                        exact .refl rfl
                    | box h0 h1 hc =>
                        cases h0
                        cases h1
                        exact hc
                    | mutBorrowDeadRight h1 => cases h1
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  exact .box (Value.congAt_of_subtypeTF_m86I R hs' hsub hst' hlift)
              | mutBorrow hst' =>
                  exfalso
                  cases h with
                  | refl he => cases he
                  | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [BC.Ty.shape])
                  | _ =>
                      subst_vars
                      simp only [reduceCtorEq] at *
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ a τp0 τp w =>
          cases e with
          | deref =>
              have hs' : w.StructAlong R := hs
              simp only [PathElems.toBCS, Value.toBC] at hst hdr h
              cases hst with
              | box hst' =>
                  exfalso
                  cases h with
                  | refl he => cases he
                  | _ =>
                      subst_vars
                      simp only [reduceCtorEq] at *
              | mutBorrow hst' =>
                  rename_i β τ'_p τ'_c
                  have hα : ∀ Q', BC.Ty.alphaS Γ Α (.mutBorrow (a : Option BC.LftVar) τp w.toBC)
                      (.deref :: Q') = BC.Ty.alphaS Γ (BC.LftSet.filterLe Γ a Α) w.toBC Q' :=
                    fun Q' => by
                      simp only [BC.Ty.alphaS, BC.LftVar.monadLift_eq_ofOpt,
                        BC.LftVar.toFree?_ofOpt]
                  have hlift : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ (BC.LftSet.filterLe Γ a Α)
                      w.toBC τ'_c (PathElems.toBCS R) := by
                    rintro ⟨Q₁, Q₂, α, β₁, τ_p, τ_c, τ'_p₁, τ'_c₁, hQ, hσ₁, hτ₁, hd⟩
                    exact hdr ⟨.deref :: Q₁, Q₂, α, β₁, τ_p, τ_c, τ'_p₁, τ'_c₁, by simp [hQ],
                      .mutBorrow hσ₁, .mutBorrow hτ₁, (hα Q₁) ▸ hd⟩
                  have hsub : BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ a Α) w.toBC τ'_c := by
                    cases h with
                    | refl he =>
                        simp only [BC.Ty.mutBorrow.injEq] at he
                        obtain ⟨-, -, rfl⟩ := he
                        exact .refl rfl
                    | mutBorrow h0 h1 _ _ hc _ =>
                        simp only [BC.Ty.mutBorrow.injEq] at h0 h1
                        obtain ⟨e0, rfl, rfl⟩ := h0
                        obtain ⟨-, rfl, rfl⟩ := h1
                        have e0' := congrArg BC.LftVar.toFree? e0
                        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0'
                        subst e0'
                        exact hc
                    | @mutBorrowDeadRight _ _ _ _ β₂ τ'_p₂ τ'_c₂ h1 hd _ _ _ =>
                        simp only [BC.Ty.mutBorrow.injEq] at h1
                        obtain ⟨hβ₂, hp₂, hc₂⟩ := h1
                        subst hβ₂ hp₂ hc₂
                        by_cases hcg : BC.LftGe Γ a β₂ ∧ BC.SubtypeTF D Δ Γ ∅ τ'_p τp ∧
                            BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ a Α) w.toBC τ'_c ∧
                            τ'_p.WellFormed D Δ
                        · exact hcg.2.2.1
                        · exfalso
                          refine hdr ⟨[], PathElems.toBCS R, a, β₂, τp, w.toBC, τ'_p, τ'_c, rfl,
                            ?_, .nil, ?_⟩
                          · simp only [BC.LftVar.monadLift_eq_ofOpt]
                            exact .nil
                          · exact (⟨hd, hcg⟩ : BC.SubtypeTF.OnlyDeadRight D Δ Γ Α a β₂ τp w.toBC
                              τ'_p τ'_c)
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  exact .mutBorrow (Value.congAt_of_subtypeTF_m86I R hs' hsub hst' hlift)
          | _ => exact (show False from hs).elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [PathElems.toBCS, Value.toBC] at hst hdr h
              have hcget : (vs.map Value.toBC)[i]? = some c.toBC := by
                rw [List.getElem?_map, hc]
                rfl
              cases hst with
              | tuple hget' hst' =>
                  rename_i τs' τ₀
                  have hlift : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α c.toBC τ₀
                      (PathElems.toBCS R) := by
                    rintro ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hd⟩
                    exact hdr ⟨.field i :: Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp [hQ],
                      .tuple hcget hσ₁, .tuple hget' hτ₁, by simpa only [BC.Ty.alphaS, hcget]
                        using hd⟩
                  have hsub : BC.SubtypeTF D Δ Γ Α c.toBC τ₀ := by
                    cases h with
                    | refl he =>
                        cases he
                        rw [hcget] at hget'
                        cases hget'
                        exact .refl rfl
                    | tuple h0 h1 hlen hall =>
                        cases h0
                        cases h1
                        have hi : i < (vs.map Value.toBC).length :=
                          (List.getElem?_eq_some_iff.mp hcget).1
                        have e₀ : (vs.map Value.toBC)[i] = c.toBC :=
                          (List.getElem?_eq_some_iff.mp hcget).2
                        have e₁ : τs'[i]'(hlen ▸ hi) = τ₀ :=
                          (List.getElem?_eq_some_iff.mp hget').2
                        have h₁ := hall i hi
                        rw [e₀, e₁] at h₁
                        exact h₁
                    | mutBorrowDeadRight h1 => cases h1
                    | _ =>
                        subst_vars
                        simp only [reduceCtorEq] at *
                  exact .tuple hc hget' (Value.congAt_of_subtypeTF_m86I R hs' hsub hst' hlift)
              | cons hget' hst' =>
                  exfalso
                  cases h with
                  | refl he => cases he
                  | mutBorrowDeadRight h1 => cases h1
                  | _ =>
                      subst_vars
                      simp only [reduceCtorEq] at *
          | _ => exact (show False from hs).elim
      | adt T n cons h' τs₀ vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field k =>
                  obtain ⟨c, hc, hs'⟩ := hs
                  simp only [PathElems.toBCS, Value.toBC] at hst hdr h
                  have hcget : (vs.map Value.toBC)[k]? = some c.toBC := by
                    rw [List.getElem?_map, hc]
                    rfl
                  cases hst with
                  | tuple hget' hst' =>
                      exfalso
                      cases h with
                      | refl he => cases he
                      | mutBorrowDeadRight h1 => cases h1
                      | _ =>
                          subst_vars
                          simp only [reduceCtorEq] at *
                  | cons hget' hst' =>
                      rename_i T' n' τs' υs' υ₀
                      have hlift : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α c.toBC υ₀
                          (PathElems.toBCS R) := by
                        rintro ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hd⟩
                        exact hdr ⟨.field k :: Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp [hQ],
                          .cons hcget hσ₁, .cons hget' hτ₁, by simpa only [BC.Ty.alphaS, hcget]
                            using hd⟩
                      obtain ⟨rfl, rfl, hsub⟩ : T' = T ∧ n' = n ∧
                          BC.SubtypeTF D Δ Γ Α c.toBC υ₀ := by
                        cases h with
                        | refl he =>
                            simp only [BC.Ty.cons.injEq] at he
                            obtain ⟨rfl, rfl, -, rfl⟩ := he
                            rw [hcget] at hget'
                            cases hget'
                            exact ⟨rfl, rfl, .refl rfl⟩
                        | cons h0 h1 _ _ hlen hall _ =>
                            simp only [BC.Ty.cons.injEq] at h0 h1
                            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
                            obtain ⟨rfl, rfl, -, rfl⟩ := h1
                            have hi : k < (vs.map Value.toBC).length :=
                              (List.getElem?_eq_some_iff.mp hcget).1
                            have e₀ : (vs.map Value.toBC)[k] = c.toBC :=
                              (List.getElem?_eq_some_iff.mp hcget).2
                            have e₁ : υs'[k]'(hlen ▸ hi) = υ₀ :=
                              (List.getElem?_eq_some_iff.mp hget').2
                            have h₁ := hall k hi
                            rw [e₀, e₁] at h₁
                            exact ⟨rfl, rfl, h₁⟩
                        | mutBorrowDeadRight h1 => cases h1
                        | _ =>
                            subst_vars
                            simp only [reduceCtorEq] at *
                      exact .cons hc hget' (Value.congAt_of_subtypeTF_m86I R hs' hsub hst' hlift)
              | _ => exact (show False from hs).elim
          | false => simp [Value.StructAlong] at hs
      | _ => simp [Value.StructAlong] at hs

/-- The BC image of a path is taken element-wise (round m86I copy of
    `PathElems.toBCS_append_ck`, which is not importable here). -/
theorem PathElems.toBCS_append_m86I :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m86I P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m86I P R]

/-- A structural path of a value is read. -/
theorem Value.StructAlong.read_m86I :
    ∀ {P : PathElems} {v : Value}, v.StructAlong P → ∃ y, Read v P y
  | [], v, _ => ⟨v, .base rfl rfl⟩
  | e :: P, v, hs => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              obtain ⟨y, hy⟩ := Value.StructAlong.read_m86I hs'
              exact ⟨y, Read.cons_iff.mpr ⟨c, by simp [Value.childAt, hc], hy⟩⟩
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref =>
              obtain ⟨y, hy⟩ := Value.StructAlong.read_m86I (v := d) hs
              exact ⟨y, Read.cons_iff.mpr ⟨d, rfl, hy⟩⟩
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              obtain ⟨y, hy⟩ := Value.StructAlong.read_m86I (v := d) hs
              exact ⟨y, Read.cons_iff.mpr ⟨d, rfl, hy⟩⟩
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hs'⟩ := hs
                  obtain ⟨y, hy⟩ := Value.StructAlong.read_m86I hs'
                  exact ⟨y, Read.cons_iff.mpr ⟨c, by simp [Value.childAt, hc], hy⟩⟩
              | _ => exact (show False from hs).elim
          | false => simp [Value.StructAlong] at hs
      | _ => simp [Value.StructAlong] at hs

/-- **The clause when no mutable borrow is crossed, BC form** (`hmin` of the topmost crossed
    borrow `E`: no mutable-borrow type of `toBC v` at a prefix of `R`'s image followed by a
    `deref`), below a fake loan. -/
theorem Env.ActWrapCrossImg_m80I.fml_of_noCrossBC_m86I {γ : Option Lifetime} {v : Value}
    {R : PathElems} {τ_s : BC.Ty} (hR : v.StructAlong R)
    (hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False) :
    Env.ActWrapCrossImg_m80I D (.fakeMutLoan γ v) τ_s (.loan :: R) := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR₁⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      subst hR₁
      have hst := Read.structAt_toBC hr₁ (Value.StructAlong.prefix_m86I hR)
      simp only [Value.toBC] at hst
      exact (hmin _ (PathElems.toBCS P₂) _ _ _
        (by rw [PathElems.toBCS_append_m86I]; rfl) hst).elim

/-- **The clause at the congruence WRAP of `Env.ArlCongrWrapShape`, `⊥` disjunct** (round m86I):
    `τ_f` has `⊥ A` at the image `P₁` of a prefix of `R`, no mutable borrow of `toBC v` is crossed
    at or below `P₁` on `R`'s image, and `toBC v ≤ τ_f` trans-free with no Dead-Right-only
    crossing above `P₁`: every borrow crossed by `R` is above `P₁`, where the congruence image is
    `⊥ A` (`Value.congAt_of_subtypeTF_m86I`). -/
theorem Env.ActWrapCrossImg_m80I.fml_of_congrBot_m86I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {γ : Option Lifetime} {v : Value} {R : PathElems} {τ_f A : BC.Ty}
    {P₁ P₂ : BC.PathElems} {β : Option BC.LftVar} (hR : v.StructAlong R)
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hτ₁ : BC.Ty.StructAt τ_f P₁ (.bot A))
    (hnm₂ : ∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) → False)
    (hsub : BC.SubtypeTF D Δ Γ Α v.toBC τ_f)
    (hndr : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α v.toBC τ_f P₁) :
    Env.ActWrapCrossImg_m80I D (.fakeMutLoan γ v) (.mutLoan β τ_f) (.loan :: R) := by
  obtain ⟨R_N, R_r, rfl, hN, hr⟩ := PathElems.toBCS_eq_append_m86I hP
  have hsN : v.StructAlong R_N := Value.StructAlong.prefix_m86I hR
  have hcg : Value.CongAt_m80I D v τ_f R_N (.bot A) :=
    Value.congAt_of_subtypeTF_m86I R_N hsN hsub (hN ▸ hτ₁) (hN ▸ hndr)
  refine Env.ActWrapCrossImg_m80I.fml_of_prefix_m86I rfl hcg ?_
  intro c' R₂ ℓ' β₀ β' σ_0 σ u hRr hrd
  subst hRr
  have hs' : v.StructAlong (R_N ++ c') :=
    Value.StructAlong.prefix_m86I (Q := .deref :: R₂) (by rw [List.append_assoc]; exact hR)
  have hst := Read.structAt_toBC hrd hs'
  simp only [Value.toBC] at hst
  rw [PathElems.toBCS_append_m86I, hN] at hst
  refine hnm₂ (PathElems.toBCS c') (PathElems.toBCS R₂) _ _ _ ?_ hst
  rw [← hr, PathElems.toBCS_append_m86I]
  rfl

/-! ### Round m96C / m100A: images of crossed borrows, visibility of crossed anchors -/

/-- A congruence image along a path gives one along every prefix. -/
theorem Value.CongAt_m80I.prefix_m96C {v : Value} {τ X : BC.Ty} {P : PathElems}
    (h : Value.CongAt_m80I D v τ P X) :
    ∀ (P₁ P₂ : PathElems), P = P₁ ++ P₂ → ∃ Y, Value.CongAt_m80I D v τ P₁ Y := by
  induction h with
  | nil =>
      intro P₁ P₂ hP
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hP.symm
      exact ⟨_, .nil⟩
  | box _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .box hY⟩
  | mutBorrow _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .mutBorrow hY⟩
  | tuple hw hτ _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .tuple hw hτ hY⟩
  | cons hw hυ _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .cons hw hυ hY⟩
  | adt hT hw hτ _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .adt hT hw hτ hY⟩
  | fakeMutLoan _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .fakeMutLoan hY⟩
  | shrLoan _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .shrLoan hY⟩
  | shrLoanInvis _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .shrLoanInvis hY⟩
  | resLoan _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .resLoan hY⟩
  | ite _ ih =>
      intro P₁ P₂ hP
      cases P₁ with
      | nil => exact ⟨_, .nil⟩
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
          exact ⟨Y, .ite hY⟩
  | tyMutLoan hg _ ih =>
      intro P₁ P₂ hP
      obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
      exact ⟨Y, .tyMutLoan hg hY⟩
  | tyShrLoan hg _ ih =>
      intro P₁ P₂ hP
      obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
      exact ⟨Y, .tyShrLoan hg hY⟩
  | tyResLoan hg _ ih =>
      intro P₁ P₂ hP
      obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
      exact ⟨Y, .tyResLoan hg hY⟩
  | tyResBorrow hg _ ih =>
      intro P₁ P₂ hP
      obtain ⟨Y, hY⟩ := ih P₁ P₂ hP
      exact ⟨Y, .tyResBorrow hg hY⟩

/-- Proof-only (round m96C): **the clause an activated NORM that crosses a mutable borrow
    records**: the current of every mutable borrow of the content `c` crossed by the normed
    borrow's path `P` has a congruence image in the stored type `τ_s`. (The NORM's re-check is a
    congruence down to the normed borrow, whose own image is a mutable-borrow type; the images of
    the crossed currents are prefixes of it, `Value.CongAt_m80I.prefix_m96C`.) -/
def Env.ActNormCrossImg_m96C (D : BC.DeclCtx) (c : Value) (τ_s : BC.Ty) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = P₁ ++ .deref :: P₂ → Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ∃ X, Value.CongAt_m80I D c τ_s (P₁ ++ [.deref]) X

/-- The clause from a congruence image of the whole path. -/
theorem Env.ActNormCrossImg_m96C.of_congAt_m96C {c : Value} {τ_s X : BC.Ty} {P : PathElems}
    (h : Value.CongAt_m80I D c τ_s P X) : Env.ActNormCrossImg_m96C D c τ_s P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP _
  exact h.prefix_m96C (P₁ ++ [.deref]) P₂ (by rw [hP]; simp)

/-- The clause of the activated WRAP (`Env.ActWrapCrossImg_m80I`) gives the clause of the
    activated NORM. -/
theorem Env.ActWrapCrossImg_m80I.toNormImg_m96C {c : Value} {τ_s : BC.Ty} {P : PathElems}
    (h : Env.ActWrapCrossImg_m80I D c τ_s P) : Env.ActNormCrossImg_m96C D c τ_s P := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr
  obtain ⟨P₃, P₄, A, -, hA⟩ := h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr
  exact hA.prefix_m96C (P₁ ++ [.deref]) P₃ (by simp)

/-- The NORM's image clause holds when the rewritten path is empty. -/
theorem Env.ActNormCrossImg_m96C.of_nil {c : Value} {τ_s : BC.Ty} :
    Env.ActNormCrossImg_m96C D c τ_s [] := by
  intro P₁ P₂ _ _ _ _ _ _ hP
  cases P₁ with
  | nil => cases hP
  | cons _ _ => cases hP

/-- The NORM's image clause when no mutable borrow is crossed below a fake loan. -/
theorem Env.ActNormCrossImg_m96C.of_noCross {γ : Option Lifetime} {v : Value} {τ_s : BC.Ty}
    {R : PathElems}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.ActNormCrossImg_m96C D (.fakeMutLoan γ v) τ_s (.loan :: R) := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      exact absurd hr₁ (hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ α τ_p_0 τ_p w)

/-- Proof-only (round m100A, plan R3a of `reports/bc3-wC-m96.md`): **the clause an activated
    rewrite (WRAP or NORM) records in an outer frame about its anchor**: if a mutable borrow of the
    content `c` is crossed by the rewritten path `P`, the activated anchor is read at a BC-visible
    path `Q` of the binding (`root.VisibleAlong Q`). Every crossing producer of the End-exit walk
    has the visibility (`hvis` in `ExitLive.lean`); ACT-TU⁺ (`Env.TrackedActUnimaged_m96C`, deleted
    in round m133A) read only visible anchors; since round m133A the residue row
    `Env.P3DTransportOpen.crossGapTracked_m131A` takes it as a hypothesis. -/
def Env.CrossVisible_m100A (root : Value) (Q : PathElems) (c : Value) (P : PathElems) : Prop :=
  (∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = P₁ ++ .deref :: P₂ ∧ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) →
    root.VisibleAlong Q

/-- The visibility clause from a visible anchor. -/
theorem Env.CrossVisible_m100A.of_visible {root : Value} {Q : PathElems} {c : Value}
    {P : PathElems} (h : root.VisibleAlong Q) : Env.CrossVisible_m100A root Q c P :=
  fun _ => h

/-- The visibility clause when no mutable borrow is crossed below a fake loan. -/
theorem Env.CrossVisible_m100A.of_noCross {root : Value} {Q : PathElems} {γ : Option Lifetime}
    {v : Value} {R : PathElems}
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) (.loan :: R) := by
  rintro ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, hP, hr⟩
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      exact absurd hr₁ (hnc P₁ (.deref :: P₂) hR (by simp) ℓ α₀ α τ_p_0 τ_p w)

/-- The visibility clause when no mutable borrow type is crossed above the end of a structural
    path below a fake loan (the WRAP of the topmost crossed borrow). -/
theorem Env.CrossVisible_m100A.of_noCrossBC {root : Value} {Q : PathElems} {γ : Option Lifetime}
    {v : Value} {R : PathElems} (hR : v.StructAlong R)
    (hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False) :
    Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) (.loan :: R) := by
  rintro ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, hP, hr⟩
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hR₁⟩ := hP
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      subst hR₁
      have hst := Read.structAt_toBC hr₁ (Value.StructAlong.prefix_m86I hR)
      simp only [Value.toBC] at hst
      exact (hmin _ (PathElems.toBCS P₂) _ _ _
        (by rw [PathElems.toBCS_append_m86I]; rfl) hst).elim

/-- The visibility clause from either: a visible anchor, or no crossing below a fake loan (the
    producers' `hvx`). -/
theorem Env.CrossVisible_m100A.of_or {root : Value} {Q : PathElems} {γ : Option Lifetime}
    {v : Value} {R : PathElems}
    (h : root.VisibleAlong Q ∨ ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) (.loan :: R) := by
  rcases h with h | h
  · exact .of_visible h
  · exact .of_noCross h

/-- The visibility clause holds when the rewritten path is empty (nothing is crossed). -/
theorem Env.CrossVisible_m100A.of_nil {root : Value} {Q : PathElems} {c : Value} :
    Env.CrossVisible_m100A root Q c [] := by
  rintro ⟨P₁, P₂, -, -, -, -, -, -, hP, -⟩
  cases P₁ with
  | nil => cases hP
  | cons _ _ => cases hP

end BorrowCheck.LLBCA

end
