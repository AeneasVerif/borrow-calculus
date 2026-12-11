module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.BotPrefix
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.BC.Proofs.MergeCompat

/-!
# The End-entry cover (K11′ fix 1, K″ D2/D4): the walk part

`Env.endEntryCover` (`reports/bc3-design-k11.md` §K′1, premises of §K″0 D2/D4): at an End's entry,
a current-frame borrow `M` with a hidden, unprotected initial lifetime (or a hidden one and no
view), exposed (`Value.ExposedMB`), is covered by its own promise at every ⊥ of every anchor walk
through it.

Proved here:
- `Value.StructAtD.split_mutBorrow`: an anchor walk through the dereference of `M` is either deep
  below ⊥ above `M` (excluded by exposure), or reaches `M` at a mutable-borrow type
  `&β mut (P | C)` (or a reserved-borrow type) and continues in `M`'s content along the current `C`
  (`Value.WalkReach` records the walk down to `M`, branch choices included);
- `Env.endEntryCover`: from the comparisons `C ≤ P` and `P ≤ τ_p` at the passing type, by
  `botPrefix_of_subtype` twice (m4: up to dead-borrow sites, `Value.BotOrSiteAt`).

The comparisons are the named residue `Env.EndEntryAnchorCle` (A-K11 E2–E4): `C ≤ P` at the dead
header — decl WF (`Forgettable.mutBorrow`, unconditional in `kill β`), the End's `Endable` through
the forget-selected arguments, transitivity through nested folds — and `P ≤ τ_p` by the trans-free
inversion of the anchor's typing of `M`. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: a landing walk from `v` at `τ` down to the node at `R`, reaching it at the type
    `T` (as `Value.StructAtD` with `lt = true`, any endpoint type; a conditional type at any
    value is followed into either branch). -/
inductive Value.WalkReach (D : BC.DeclCtx) : Value → BC.Ty → PathElems → BC.Ty → Prop
  | nil {v : Value} {τ : BC.Ty} : Value.WalkReach D v τ [] τ
  | tyIte {v : Value} {s : SymbolicId} {τ₀ τ₁ u : BC.Ty} {P : PathElems} (b : Bool) :
      Value.WalkReach D v (if b then τ₀ else τ₁) P u →
      Value.WalkReach D v (.ifThenElse s τ₀ τ₁) P u
  | tyMutLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      Value.WalkReach D v τ P u → Value.WalkReach D v (.mutLoan α τ) P u
  | tyShrLoan {v : Value} {α : Option BC.LftVar} {τ u : BC.Ty} {P : PathElems} :
      Value.WalkReach D v τ P u → Value.WalkReach D v (.shrLoan α τ) P u
  | tyResLoan {v : Value} {α : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β : Option BC.LftVar}
      {τ_f u : BC.Ty} {P : PathElems} :
      ¬ v.HoldsLiveRes → Value.WalkReach D v τ_f P u →
      Value.WalkReach D v (.resLoan α τ_p τ_c β τ_f) P u
  | resLoanCur {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
      {α' : Option BC.LftVar} {τ_p τ_c : BC.Ty} {β' : Option BC.LftVar} {τ_f u : BC.Ty}
      {P : PathElems} :
      Value.WalkReach D w τ_c P u →
      Value.WalkReach D (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs)
        (.resLoan α' τ_p τ_c β' τ_f) (.loan :: P) u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ₀ τ₁ u : BC.Ty} {P : PathElems} :
      Value.WalkReach D w (if b then τ₀ else τ₁) P u →
      Value.WalkReach D (.ifThenElse s b w τ_i_0 τ') (.ifThenElse s τ₀ τ₁) (.ifThenElse :: P) u
  | vIte {s : SymbolicId} {b : Bool} {w : Value} {τ_i_0 τ' τ u : BC.Ty} {P : PathElems} :
      Value.WalkReach D w τ P u →
      Value.WalkReach D (.ifThenElse s b w τ_i_0 τ') τ (.ifThenElse :: P) u
  | vLoan {v w : Value} {τ u : BC.Ty} {P : PathElems} :
      v.childAt .loan = some w → ¬ v.IsLiveRes → Value.WalkReach D w τ P u →
      Value.WalkReach D v τ (.loan :: P) u
  | box {w : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.WalkReach D w τ P u → Value.WalkReach D (.box w) (.box τ) (.deref :: P) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {β : Option BC.LftVar} {τ_p τ_c u : BC.Ty} {P : PathElems} :
      Value.WalkReach D w τ_c P u →
      Value.WalkReach D (.mutBorrow ℓ α₀ α τp0 τp w) (.mutBorrow β τ_p τ_c) (.deref :: P) u
  | resBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
      {α' : Option BC.LftVar} {τ_c : BC.Ty} {β : Option BC.LftVar} {τ_f u : BC.Ty}
      {P : PathElems} :
      Value.WalkReach D w τ_c P u →
      Value.WalkReach D (.mutBorrow ℓ α₀ α τp0 τp w) (.resBorrow α' τ_c β τ_f) (.deref :: P) u
  | tuple {ws : List Value} {τs : List BC.Ty} {i : Nat} {w : Value} {τ u : BC.Ty}
      {P : PathElems} :
      ws[i]? = some w → τs[i]? = some τ → Value.WalkReach D w τ P u →
      Value.WalkReach D (.tuple ws) (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τs υs : List BC.Ty} {k : Nat} {w : Value} {υ u : BC.Ty} {P : PathElems} :
      vs[k]? = some w → υs[k]? = some υ → Value.WalkReach D w υ P u →
      Value.WalkReach D (.adt T n c h τs' vs ηs ζ φ) (.cons T n τs υs) (.field k :: P) u
  | adt {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
      {αsT : List (Option Lifetime)} {τsT : List BC.Ty} {k : Nat} {w : Value}
      {τ u : BC.Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → vs[k]? = some w →
      (T_d.fieldTypesExists n αsT τsT (if c then [] else ηs.map some))[k]? = some τ →
      Value.WalkReach D w τ P u →
      Value.WalkReach D (.adt T n c h τs' vs ηs ζ φ)
        (.adt T (αsT.map BC.LftVar.ofOpt) τsT) (.field k :: P) u
  /-- (Merge with sets of variants) a constructed ADT value at a set of variants: the field
      types of its actual constructor `n` in the set. -/
  | variants {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs' : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τs : List BC.Ty} {V : List (Option (List BC.Ty))} {υs : List BC.Ty} {k : Nat}
      {w : Value} {υ u : BC.Ty} {P : PathElems} :
      BC.Variants.lookup V n = some υs → vs[k]? = some w → υs[k]? = some υ →
      Value.WalkReach D w υ P u →
      Value.WalkReach D (.adt T n c h τs' vs ηs ζ φ) (.variants T τs V) (.field k :: P) u
  /-- (Merge with sets of variants) a field of a set-of-variants value, at the type of the field
      of its variant in a structural type. -/
  | vField {T : String} {n : Nat} {τs₀ : List BC.Ty} {vs : List Value}
      {V₀ : List (Option (List BC.Ty))} {τ : BC.Ty} {k : Nat} {w : Value} {υ u : BC.Ty}
      {P : PathElems} :
      vs[k]? = some w → Value.VFieldTy D T n k τ υ → Value.WalkReach D w υ P u →
      Value.WalkReach D (.variants T n τs₀ vs V₀) τ (.field k :: P) u

/-- A mutable borrow has no loan child. -/
private theorem mutBorrow_childAt_loan {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τp0 τp : BC.Ty} {w c : Value}
    (h : (Value.mutBorrow ℓ α₀ α τp0 τp w).childAt .loan = some c) : False := by
  simp [Value.childAt] at h

/-- The result of `Value.StructAtD.split_mutBorrow`: the walk is below ⊥ above `M`, or reaches
    `M` at a borrow type whose current `C` continues to ⊥ in `M`'s content, with promise side
    `P`. -/
def Value.SplitMB (D : BC.DeclCtx) (v : Value) (τ : BC.Ty) (R : PathElems) (w : Value)
    (P₂ : PathElems) : Prop :=
  (∃ (R₁ R₂ : PathElems) (B : BC.Ty), R = R₁ ++ R₂ ∧ Value.StructAtD D true v τ R₁ (.bot B)) ∨
    ∃ (T : BC.Ty) (β : Option BC.LftVar) (P C : BC.Ty), Value.WalkReach D v τ R T ∧
      (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) ∧
      ∃ A', Value.StructAtD D true w C P₂ (.bot A')

/-- **An anchor walk through a mutable borrow's dereference splits at the borrow.** -/
theorem Value.StructAtD.split_mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τp0 τp : BC.Ty} {w : Value} {P₂ : PathElems} {v : Value} {τ : BC.Ty}
    {S : PathElems} {A : BC.Ty} (h : Value.StructAtD D true v τ S (.bot A)) :
    ∀ {R : PathElems}, S = R ++ .deref :: P₂ → Read v R (.mutBorrow ℓ α₀ α τp0 τp w) →
      Value.SplitMB D v τ R w P₂ := by
  generalize hu : BC.Ty.bot A = u at h
  induction h generalizing A with
  | nil =>
      intro R hS _
      simp at hS
  | @tyIte v' s τ₀ τ₁ A₀ A₁ P _ h₀ h₁ ih₀ ih₁ =>
      intro R hS hr
      cases hu
      rcases ih₀ rfl hS hr with ⟨R₁, R₂, B₀, hR₁, hw₀⟩ | ⟨T, β, P', C, hre, hT, hc⟩
      · rcases ih₁ rfl hS hr with ⟨R₁', R₂', B₁, hR₁', hw₁⟩ | ⟨T, β, P', C, hre, hT, hc⟩
        · rcases List.append_eq_append_iff.mp (hR₁.symm.trans hR₁') with
            ⟨a', rfl, -⟩ | ⟨c', rfl, -⟩
          · exact .inl ⟨R₁ ++ a', R₂', B₀, hR₁', .tyIte rfl (hw₀.append_bot a') hw₁⟩
          · exact .inl ⟨R₁' ++ c', R₂, B₀, hR₁, .tyIte rfl hw₀ (hw₁.append_bot c')⟩
        · exact .inr ⟨T, β, P', C, .tyIte false hre, hT, hc⟩
      · exact .inr ⟨T, β, P', C, .tyIte true hre, hT, hc⟩
  | botBelow _ =>
      intro R _ _
      cases hu
      exact .inl ⟨[], R, _, rfl, .nil⟩
  | tyMutLoan _ _ ih =>
      intro R hS hr
      rcases ih hu hS hr with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
      · exact .inl ⟨R₁, R₂, B, hR, .tyMutLoan rfl hw'⟩
      · exact .inr ⟨T, β, P', C, .tyMutLoan hre, hT, hc⟩
  | tyShrLoan _ _ ih =>
      intro R hS hr
      rcases ih hu hS hr with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
      · exact .inl ⟨R₁, R₂, B, hR, .tyShrLoan rfl hw'⟩
      · exact .inr ⟨T, β, P', C, .tyShrLoan hre, hT, hc⟩
  | tyMutLoanE _ ih =>
      intro R hS hr
      rcases ih hu hS hr with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
      · exact .inl ⟨R₁, R₂, B, hR, .tyMutLoanE hw'⟩
      · exact .inr ⟨T, β, P', C, .tyMutLoan hre, hT, hc⟩
  | tyShrLoanE _ ih =>
      intro R hS hr
      rcases ih hu hS hr with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
      · exact .inl ⟨R₁, R₂, B, hR, .tyShrLoanE hw'⟩
      · exact .inr ⟨T, β, P', C, .tyShrLoan hre, hT, hc⟩
  | tyResLoan _ hnh _ ih =>
      intro R hS hr
      rcases ih hu hS hr with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
      · exact .inl ⟨R₁, R₂, B, hR, .tyResLoan rfl hnh hw'⟩
      · exact .inr ⟨T, β, P', C, .tyResLoan hnh hre, hT, hc⟩
  | resLoanCur _ _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
          · exact .inl ⟨.loan :: R₁, R₂, B, by rw [hR]; rfl, .resLoanCur rfl hw'⟩
          · exact .inr ⟨T, β, P', C, .resLoanCur hre, hT, hc⟩
  | ite _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
          · exact .inl ⟨.ifThenElse :: R₁, R₂, B, by rw [hR]; rfl, .ite hw'⟩
          · exact .inr ⟨T, β, P', C, .ite hre, hT, hc⟩
  | vIte _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
          · exact .inl ⟨.ifThenElse :: R₁, R₂, B, by rw [hR]; rfl, .vIte hw'⟩
          · exact .inr ⟨T, β, P', C, .vIte hre, hT, hc⟩
  | vLoan hcl hsp hnl _ ih =>
      intro R hS hr
      cases R with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          exact (mutBorrow_childAt_loan hcl).elim
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          rw [hcl] at hc
          cases hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
          · exact .inl ⟨.loan :: R₁, R₂, B, by rw [hR]; rfl, .vLoan hcl hsp hnl hw'⟩
          · exact .inr ⟨T, β, P', C, .vLoan hcl hnl hre, hT, hc⟩
  | box _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P', C, hre, hT, hc⟩
          · exact .inl ⟨.deref :: R₁, R₂, B, by rw [hR]; rfl, .box hw'⟩
          · exact .inr ⟨T, β, P', C, .box hre, hT, hc⟩
  | @mutBorrow ℓ' α₀' α' τp0' τp' w' β τ_p τ_c u' P hw' ih =>
      intro R hS hr
      cases R with
      | nil =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.mutBorrow.inj (Read.det hr (.base rfl rfl))
          simp only [List.nil_append, List.cons.injEq] at hS
          obtain ⟨-, rfl⟩ := hS
          subst hu
          exact .inr ⟨_, β, τ_p, τ_c, .nil, .inl rfl, A, hw'⟩
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw''⟩ | ⟨T, β', P', C, hre, hT, hc⟩
          · exact .inl ⟨.deref :: R₁, R₂, B, by rw [hR]; rfl, .mutBorrow hw''⟩
          · exact .inr ⟨T, β', P', C, .mutBorrow hre, hT, hc⟩
  | @resBorrow ℓ' α₀' α' τp0' τp' w' α'' τ_c β τ_f u' P _ hw' ih =>
      intro R hS hr
      cases R with
      | nil =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.mutBorrow.inj (Read.det hr (.base rfl rfl))
          simp only [List.nil_append, List.cons.injEq] at hS
          obtain ⟨-, rfl⟩ := hS
          subst hu
          exact .inr ⟨_, β, τ_f, τ_c, .nil, .inr ⟨α'', rfl⟩, A, hw'⟩
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw''⟩ | ⟨T, β', P', C, hre, hT, hc⟩
          · exact .inl ⟨.deref :: R₁, R₂, B, by rw [hR]; rfl, .resBorrow rfl hw''⟩
          · exact .inr ⟨T, β', P', C, .resBorrow hre, hT, hc⟩
  | tuple hwi hτi _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hwi] at hc
          cases hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw''⟩ | ⟨T, β', P', C, hre, hT, hc⟩
          · exact .inl ⟨_ :: R₁, R₂, B, by rw [hR]; rfl, .tuple hwi hτi hw''⟩
          · exact .inr ⟨T, β', P', C, .tuple hwi hτi hre, hT, hc⟩
  | cons hvk hυk _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hvk] at hc
          cases hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw''⟩ | ⟨T, β', P', C, hre, hT, hc⟩
          · exact .inl ⟨_ :: R₁, R₂, B, by rw [hR]; rfl, .cons hvk hυk hw''⟩
          · exact .inr ⟨T, β', P', C, .cons hvk hυk hre, hT, hc⟩
  | adt hd hvk hτk _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hvk] at hc
          cases hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw''⟩ | ⟨T, β', P', C, hre, hT, hc⟩
          · exact .inl ⟨_ :: R₁, R₂, B, by rw [hR]; rfl, .adt hd hvk hτk hw''⟩
          · exact .inr ⟨T, β', P', C, .adt hd hvk hτk hre, hT, hc⟩
  | variants hlt hn hvk hυk _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hvk] at hc
          cases hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw''⟩ | ⟨T, β', P', C, hre, hT, hc⟩
          · exact .inl ⟨_ :: R₁, R₂, B, by rw [hR]; rfl, .variants hlt hn hvk hυk hw''⟩
          · exact .inr ⟨T, β', P', C, .variants hn hvk hυk hre, hT, hc⟩
  | vField hlt hvk hυk _ ih =>
      intro R hS hr
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e R =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, hS⟩ := hS
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hvk] at hc
          cases hc
          rcases ih hu hS hrc with ⟨R₁, R₂, B, hR, hw''⟩ | ⟨T, β', P', C, hre, hT, hc⟩
          · exact .inl ⟨_ :: R₁, R₂, B, by rw [hR]; rfl, .vField hlt hvk hυk hw''⟩
          · exact .inr ⟨T, β', P', C, .vField hvk hυk hre, hT, hc⟩

/-- Proof-only residue (A-K11 E2–E4, `reports/bc3-design-k11.md` §K′1 route of `endEntryCover`):
    at an End's entry (`sim_inv` with no held value, the End's `Endable` in `kill(Γ, Α)`), an
    exposed current-frame borrow `M` with a hidden unprotected initial lifetime (or a hidden one
    and no view), reached by an anchor walk at the borrow type `&β mut (P | C)` (or the reserved
    form), transfers its landing ⊥ from `C` to `P` (`Value.BotTransfer`, r56; implied by `C ≤ P`:
    the header `β` is dead, E4: decl WF `Forgettable.mutBorrow` in `kill β`,
    the End's `Endable` through the forget-selected arguments, transitivity through nested folds)
    and `P ≤ τ_p` (trans-free inversion of the anchor's typing of `M`), both well formed.
    TRUE-argued (A-K11 E2–E4); not proved. -/
def Env.EndEntryAnchorCle (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env},
    Env.SimInvariant D Δ Γ [] Ω₀ → BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω₀.toBC →
    ∀ {i : Nat} {x : String} {root : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Q : PathElems} {v : Value}
      {τ : BC.Ty} {R : PathElems} {T : BC.Ty} {β : Option BC.LftVar} {P C : BC.Ty},
    Ω₀.bindings[i]? = some (.named x, root) → i < Ω₀.curFrame.bindings.length →
    Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨ (α = none ∧ α₀ ∈ Ω₀.hidden)) →
    root.ExposedMB D S → S = Q ++ R → root.TypeAnchor D Q v τ → Value.WalkReach D v τ R T →
    (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) →
    Value.BotTransfer D C P ∧
      (∃ (Γ₂ : BC.LftCtx) (Α₂ : BC.LftSet), BC.SubtypeTF D Δ.toBC Γ₂ Α₂ P τ_p) ∧
      P.WellFormed D Δ.toBC

/-- **The End-entry cover** (`reports/bc3-design-k11.md` §K′1 fix 1, K″ D2/D4): at an End's
    entry, an exposed current-frame borrow with a hidden unprotected initial lifetime (or a hidden
    one and no view) is covered by its promise at the ⊥ of every anchor walk through it, below a
    readable path without live reservation; from the comparisons of `Env.EndEntryAnchorCle`.
    m4 (Dead-Right): the promise reaches a ⊥ or a dead-borrow site (`Value.BotOrSiteAt`) there,
    or the stored promise `P` below it already reaches a dead-borrow site (its transmission
    through `P ≤ τ_p` is not proved). -/
theorem Env.endEntryCover {Δ : TyVarCtx} (hD : D.WellFormed)
    (hcle : Env.EndEntryAnchorCle D Δ) {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hend : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω₀.toBC) {i : Nat} {x : String}
    {root : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {Q : PathElems} {v : Value} {τ : BC.Ty}
    {R P₂ : PathElems} {A : BC.Ty}
    (hget : Ω₀.bindings[i]? = some (.named x, root)) (hi : i < Ω₀.curFrame.bindings.length)
    (hM : Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hsub : α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨ (α = none ∧ α₀ ∈ Ω₀.hidden))
    (hexp : root.ExposedMB D S) (hS : S = Q ++ R) (hA : root.TypeAnchor D Q v τ)
    (hw : Value.StructAtD D true v τ (R ++ .deref :: P₂) (.bot A)) (hok : w.WalkOk P₂) :
    Value.BotOrSiteAt D w τ_p P₂ ∨
      ∃ (P : BC.Ty) (Γ₂ : BC.LftCtx) (Α₂ : BC.LftSet), BC.SubtypeTF D Δ.toBC Γ₂ Α₂ P τ_p ∧
        Value.BotOrSiteAt D w P P₂ := by
  obtain ⟨Q₀, -, hrv, -⟩ := id hA
  have hMv : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    rw [hS] at hM
    obtain ⟨v', hv', hv'M⟩ := Read.split hM
    cases Read.det hrv hv'
    exact hv'M
  rcases hw.split_mutBorrow rfl hMv with ⟨R₁, R₂, B, hR, hw'⟩ | ⟨T, β, P, C, hre, hT, A', hc⟩
  · exact absurd ⟨Q, v, τ, R₁, R₂, B, by rw [hS, hR, List.append_assoc], hA, hw'⟩ hexp.2.1
  · obtain ⟨hbt, ⟨Γ₂, Α₂, h₂⟩, hwP⟩ := hcle hinv hend hget hi hM hsub hexp hS hA hre hT
    have hPc := hbt _ _ _ hc hok
    cases hPc with
    | bot hb => exact .inl (((Value.BotPrefixAt.of_walk hb).subtype hD hok.prefix h₂ hwP).append _)
    | site hs hσ => exact .inr ⟨P, Γ₂, Α₂, h₂, .site hs hσ⟩
    | tyIte hs hr h₀ h₁ => exact .inr ⟨P, Γ₂, Α₂, h₂, .tyIte hs hr h₀ h₁⟩

/-- **Forgettability and well-formedness descend along a walk's types** (the type side of the walk
    through instantiated field types): every type step of `Value.WalkReach` is a `ForgetHead`
    component — a loan's content, a reservation's future or current, a branch, a box's content, a
    borrow's current, a tuple component, a constructor field, and an ADT's field type instantiated
    at the walked existentials (Forgettable-Adt quantifies over every instantiation). -/
theorem Value.WalkReach.forgettable {Δ : BC.TyVarCtx} (hD : D.WellFormed) {v : Value}
    {τ : BC.Ty} {R : PathElems} {T : BC.Ty} (h : Value.WalkReach D v τ R T) :
    ∀ {Θ : BC.LftCtx} {A : BC.LftSet} {i : Bool}, τ.WellFormed D Δ →
      BC.Forgettable D Δ Θ A i τ → T.WellFormed D Δ ∧ ∃ A' i', BC.Forgettable D Δ Θ A' i' T := by
  induction h with
  | nil => exact fun hw hf => ⟨hw, _, _, hf⟩
  | tyIte b _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
      simp only [BC.ForgetHead] at hh
      cases b with
      | true => exact ih hw₀ hh.1
      | false => exact ih hw₁ hh.2
  | @ite s b w τi τ' τ₀ τ₁ u P _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
      simp only [BC.ForgetHead] at hh
      cases b with
      | true => exact ih hw₀ hh.1
      | false => exact ih hw₁ hh.2
  | tyMutLoan _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact ih (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | tyShrLoan _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1
  | tyResLoan _ _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact ih (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hh.2.2.1
  | resLoanCur _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact ih (BC.Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1 hh.1.2
  | vIte _ ih => exact ih
  | vLoan _ _ _ ih => exact ih
  | box _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact ih (BC.Ty.WellFormed.box_iff.mp hw) hh
  | mutBorrow _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact ih (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | resBorrow _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact ih (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1 hh.2
  | tuple _ hτi _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      have hm := List.mem_of_getElem? hτi
      exact ih (BC.Ty.WellFormed.tuple_iff.mp hw _ hm) (hh _ hm)
  | cons _ hυk _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      have hm := List.mem_of_getElem? hυk
      exact ih ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hm) (hh _ hm)
  | @adt T n c _ _ _ ηs _ _ T_d αsT τsT k _ _ _ _ hd _ hτk _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hh
      obtain ⟨hk, hτe⟩ := List.getElem?_eq_some_iff.mp hτk
      have hwk := BC.TypeDecl.fieldTypesExists_wellFormed (n := n)
        (γs := if c then [] else ηs.map some) hD hd hw k hk
      rw [hτe] at hwk
      exact ih hwk (hh T_d hd n _ _ (hτe ▸ List.getElem_mem hk))
  | variants hn _ hυk _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
      exact ih ((BC.Ty.WellFormed.variants_inv hw).2 _ _ hn _ hk)
        (hh _ (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk))
  | @vField T n τs₀ vs V₀ τ k w υ u P _ hty _ ih =>
      intro Θ A i hw hf
      have hh := hf.forgetHead hD hw
      cases hty with
      | variants hn hυk =>
          simp only [BC.ForgetHead] at hh
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
          exact ih ((BC.Ty.WellFormed.variants_inv hw).2 _ _ hn _ hk)
            (hh _ (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk))
      | cons hυk =>
          simp only [BC.ForgetHead] at hh
          have hm := List.mem_of_getElem? hυk
          exact ih ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hm) (hh _ hm)
      | @adt T_d αsT τsT _ hd hτk =>
          simp only [BC.ForgetHead, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
            List.map_id'] at hh
          have hτk' : (T_d.fieldTypesExists n αsT τsT [])[k]? = some υ := by
            rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
              BC.TypeDecl.fieldTypesExists_replicate_none]
            exact hτk
          obtain ⟨hk, hτe⟩ := List.getElem?_eq_some_iff.mp hτk'
          have hwk := BC.TypeDecl.fieldTypesExists_wellFormed (n := n) (γs := []) hD hd hw k hk
          rw [hτe] at hwk
          exact ih hwk (hh T_d hd n _ _ (hτe ▸ List.getElem_mem hk))

/-- **`C ≤ P` at a passing borrow type of a forgettable anchor type** (A-K11 E3: Forgettable-
    MutableBorrow asks `C ≤ P` in `kill β` unconditionally; Forgettable-ReservedBorrow likewise). -/
theorem Value.WalkReach.cle_of_forgettable {Δ : BC.TyVarCtx} (hD : D.WellFormed) {v : Value}
    {τ : BC.Ty} {R : PathElems} {T : BC.Ty} (h : Value.WalkReach D v τ R T)
    {Θ : BC.LftCtx} {A : BC.LftSet} {i : Bool} (hw : τ.WellFormed D Δ)
    (hf : BC.Forgettable D Δ Θ A i τ) {β : Option BC.LftVar} {P C : BC.Ty}
    (hT : T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) :
    Value.BotTransfer D C P := by
  obtain ⟨hwT, A', i', hfT⟩ := h.forgettable hD hw hf
  have hh := hfT.forgetHead hD hwT
  rcases hT with rfl | ⟨α', rfl⟩
  · simp only [BC.ForgetHead] at hh
    obtain ⟨-, hwP, hwC, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwT
    exact .of_subtype hD (BC.Subtype.toTransFree hD hwC hh.1) hwC
  · simp only [BC.ForgetHead] at hh
    obtain ⟨-, hwC, hwP, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwT
    exact .of_subtype hD (BC.Subtype.toTransFree hD hwC hh.1) hwC

/-- Proof-only sub-residue of `Env.EndEntryAnchorCle` (r55), **the walk through an instantiated
    field type**: a walk on a declared field type of `T` instantiated at `(αs, τs, γs)` that passes
    a borrow type `&β mut (P | C)` (or the reserved form) either passes it inside the declared
    structure — where it transfers ⊥ from `C` to `P` (`Value.BotTransfer`, r56: from the declared
    field's `Forgettable(false)`, decl WF, A-K11 E2/E3; not `C ≤ P` itself, which fails for a
    declared `&'a mut (⊥(T) | T)` at a non-forgettable argument) — or enters a forget-selected
    argument `τs[j]` first (E2: the other arguments occur only below ⊥, a shared borrow or a function pointer) and reaches the borrow type
    from there. Reusable for `retargetValue_promise`. Derived (m1, `Value.fieldWalkSplit_of_fws`,
    FieldWalkSplit.lean), unconditionally since m4: a declared `C ≤ P` by
    Subtype-MutableBorrow-Dead-Right (a ⊥ content under `C`, a borrow type `P`) is a dead-borrow
    site of `Value.BotTransfer` (`Value.BotOrSiteAt`). -/
def Value.FieldWalkSplit (D : BC.DeclCtx) (Δ : BC.TyVarCtx) : Prop :=
  D.WellFormed →
  ∀ {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {γs : List (Option Lifetime)} {k : Nat} {τ : BC.Ty} {v : Value}
    {R : PathElems} {T' : BC.Ty} {β : Option BC.LftVar} {P C : BC.Ty},
    D.HasTypeDecl T T_d → τs.length = T_d.typeVars.length → (∀ x ∈ τs, x.WellFormed D Δ) →
    (T_d.fieldTypesExists n αs τs γs)[k]? = some τ → Value.WalkReach D v τ R T' →
    (T' = .mutBorrow β P C ∨ ∃ α', T' = .resBorrow α' C β P) →
    Value.BotTransfer D C P ∨
      ∃ (j : Nat) (σ : BC.Ty) (R₀ R₁ : PathElems) (v₀ : Value), τs[j]? = some σ ∧
        T_d.varIsForget j = true ∧ R = R₀ ++ R₁ ∧ Value.WalkReach D v τ R₀ σ ∧
        Read v R₀ v₀ ∧ Value.WalkReach D v₀ σ R₁ T'

/-- Proof-only: where an `Endable`-covered walk starts, below the anchor at `Q`: a forget-selected
    argument `σ` of the anchoring fold's header, reached by the anchor walk at `R₀`; or the stored
    type of an activated anchor itself (`R₀ = []`). -/
def Value.CleStart (D : BC.DeclCtx) (root : Value) (Q : PathElems) (v : Value) (τ : BC.Ty)
    (R₀ : PathElems) (σ : BC.Ty) : Prop :=
  (∃ (Q₀ : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
      (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool) (T_d : BC.TypeDecl) (j : Nat),
      Q = Q₀ ++ [.field k] ∧ Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
      D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ ∧
      τs[j]? = some σ ∧ T_d.varIsForget j = true ∧ Value.WalkReach D v τ R₀ σ) ∨
    (R₀ = [] ∧ σ = τ ∧ root.ActAnchor Q v τ)

/-- Proof-only sub-residue of `Env.EndEntryAnchorCle` (r55), **`C ≤ P` through the End's
    `Endable`**: at an End's entry, an exposed gated current-frame borrow reached, from a
    `Value.CleStart` (a forget-selected fold argument or an activated anchor's stored type), at a
    borrow type `&β mut (P | C)` transfers ⊥ from `C` to `P` (`Value.BotTransfer`, r56), by `C ≤ P`:
    the header `β` is dead (A-K11 E4: `β ≤ α₀`, hidden and
    killed, or an enclosing fold's existential), and `Endable.mutBorrow` / `Endable.resBorrow` at
    the dead header — reached through `Endable.adt`'s forget-selected arguments, the reserved nodes'
    recursion, and nested folds (`θ ≤ header`) — compares the types. TRUE-argued; not proved. -/
def Env.EndableArgCle (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env},
    Env.SimInvariant D Δ Γ [] Ω₀ → BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω₀.toBC →
    ∀ {i : Nat} {x : String} {root : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Q : PathElems} {v : Value}
      {τ : BC.Ty} {R₀ R₁ : PathElems} {σ : BC.Ty} {v₀ : Value} {T : BC.Ty}
      {β : Option BC.LftVar} {P C : BC.Ty},
    Ω₀.bindings[i]? = some (.named x, root) → i < Ω₀.curFrame.bindings.length →
    Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨ (α = none ∧ α₀ ∈ Ω₀.hidden)) →
    root.ExposedMB D S → S = Q ++ (R₀ ++ R₁) → root.TypeAnchor D Q v τ →
    Value.CleStart D root Q v τ R₀ σ → Read v R₀ v₀ → Value.WalkReach D v₀ σ R₁ T →
    (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) →
    Value.BotTransfer D C P

/-- Proof-only sub-residue of `Env.EndEntryAnchorCle` (r55), **`P ≤ τ_p`**: the anchor's typing
    transported down the walk to `M` (a typing up to loan layers: exposure leaves only
    fake-mutable and shared loans, conditionals, boxes, tuples, borrow currents, constructed and
    folded fields on the path), then the trans-free inversion of Subtype-MutableBorrow (or
    -ReservedBorrow) at the passing type. TRUE-argued; not proved. **Doubtful as stated**
    (`reports/bc3-wC-m235.md` TOP 2): `Value.WalkReach.tyIte` follows EITHER branch of a
    conditional type, and typing justifies `P ≤ τ_p` only for the held branch; the step exists at
    a non-conditional node (e.g. a visible shared loan over a conditional value) and, since (R-a′)
    (round m237A), at the conditional value itself. A hypothesis of the unused
    `Env.endEntryCover` only (no user); do not revive it as stated. -/
def Env.EndEntryAnchorPromise (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env},
    Env.SimInvariant D Δ Γ [] Ω₀ → BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω₀.toBC →
    ∀ {i : Nat} {x : String} {root : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Q : PathElems} {v : Value}
      {τ : BC.Ty} {R : PathElems} {T : BC.Ty} {β : Option BC.LftVar} {P C : BC.Ty},
    Ω₀.bindings[i]? = some (.named x, root) → i < Ω₀.curFrame.bindings.length →
    Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨ (α = none ∧ α₀ ∈ Ω₀.hidden)) →
    root.ExposedMB D S → S = Q ++ R → root.TypeAnchor D Q v τ → Value.WalkReach D v τ R T →
    (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) →
    (∃ (Γ₂ : BC.LftCtx) (Α₂ : BC.LftSet), BC.SubtypeTF D Δ.toBC Γ₂ Α₂ P τ_p) ∧
      P.WellFormed D Δ.toBC

/-- The arity and the well-formedness of the type arguments of a folded value. -/
private theorem Value.WellFormed.foldArgs_eec {Δ : TyVarCtx} {Θ : BC.LftCtx} {Αx : BC.LftSet}
    {ad : Bool} {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
    (hw : (Value.adt T n false hdr τs vs ηs ζ φ).WellFormed D Δ Θ Αx ad)
    (hd : D.HasTypeDecl T T_d) :
    τs.length = T_d.typeVars.length ∧ ∀ x ∈ τs, x.WellFormed D Δ.toBC := by
  simp only [Value.WellFormed] at hw
  obtain ⟨T_d', hT', -, -, hlen, -, -, -, -, -, -, -, hargs⟩ := hw
  cases hd.unique hT'
  exact ⟨hlen, hargs⟩

/-- **`Env.EndEntryAnchorCle` from its three sub-residues** (r55): a fold-field anchor's walk is
    split at the instantiation (`Value.FieldWalkSplit`, declared part); its argument part and the
    activated anchors are `Env.EndableArgCle`; the promise side is `Env.EndEntryAnchorPromise`. -/
theorem Env.endEntryAnchorCle_of {Δ : TyVarCtx} (hF : Value.FieldWalkSplit D Δ.toBC)
    (hE : Env.EndableArgCle D Δ) (hP : Env.EndEntryAnchorPromise D Δ) :
    Env.EndEntryAnchorCle D Δ := by
  intro Γ Alpha Ω₀ hinv hend i x root S ℓ α₀ α τ_p_0 τ_p w Q v τ R T β P C hget hi hM hsub hexp
    hS hA hre hT
  obtain ⟨hpro, hwP⟩ := hP hinv hend hget hi hM hsub hexp hS hA hre hT
  have hcle : Value.BotTransfer D C P := by
    obtain ⟨Q₀, hsp, hrv, hk⟩ := id hA
    rcases hk with ⟨k, T₀, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr0, hd, hf⟩ |
        ⟨α', τ_p', β', τ_f', c', hQ, hr0, hτ⟩ |
        ⟨α', τ_p', τ_c', β', τ_f', c', hQ, hr0, hs', hnl, hτ⟩
    · have hwfE := hinv.core.wellFormedAndLive.toWellFormed
      have hmem : (BC.Binder.named x, root) ∈ (Env.consAnonList [] Ω₀).bindings := by
        simpa using List.mem_of_getElem? hget
      have hfw := (hwfE.bindingsWf _ hmem).read_at hr0 hwfE.declsWf
      obtain ⟨hlen, hargs⟩ := Value.WellFormed.foldArgs_eec hfw hd
      rcases hF hwfE.declsWf hd hlen hargs hf hre hT with hdecl |
          ⟨j, σ, R₀, R₁, v₀, hj, hfc, rfl, hre₀, hrd, hre₁⟩
      · exact hdecl
      · exact hE hinv hend hget hi hM hsub hexp (by rw [hS]) hA
          (.inl ⟨Q₀, k, T₀, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, j, rfl, hr0, hd, hf, hj, hfc,
            hre₀⟩) hrd hre₁ hT
    · exact hE hinv hend hget hi hM hsub hexp (R₀ := []) (by rw [hS]; rfl) hA
        (.inr ⟨rfl, rfl, Q₀, hsp, hrv, .inl ⟨α', τ_p', β', τ_f', c', hQ, hr0, hτ⟩⟩)
        (.base rfl rfl) hre hT
    · exact hE hinv hend hget hi hM hsub hexp (R₀ := []) (by rw [hS]; rfl) hA
        (.inr ⟨rfl, rfl, Q₀, hsp, hrv, .inr ⟨α', τ_p', τ_c', β', τ_f', c', hQ, hr0, hs', hnl,
          hτ⟩⟩) (.base rfl rfl) hre hT
  exact ⟨hcle, hpro, hwP⟩

end BorrowCheck.LLBCA

end
