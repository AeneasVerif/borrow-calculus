import BorrowCheck.BC.Proofs.SubstDead
import BorrowCheck.BC.Proofs.LftVar
import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): the core of 2∅'s finite-depth lemma
(`reports/f9-option2.md` §B.2), see `reports/f9-refute.md` §3.

`URead0` is `SelfCover.URead` without `cons_exists(T_d, n) = []` (2∅). For a lifetime map `g`
with `g(∅) = ∅` (e.g. `γ⃗_hide ↦ ∅⃗`) under which the declarations are equivariant at `∅⃗`
(`DeclEquivariant`, an instance of `Value.substDecl_mapOpt` for consistent declarations):
- (K1) `uread` commutes with `g`;
- (K2) a `g`-fixed type only reads `g`-fixed types;
- (K3) `uread` is functional;
- (K4) hence once an iteration reads a `g`-fixed type, every later iteration of `g(τ)` reads
  exactly what the same iteration of `τ` reads. -/

namespace BorrowCheck.BC.F9Key
open BorrowCheck.LLBCA

inductive URead0 (D : DeclCtx) : Value → List SelfCover.UProj → Value → Prop where
  | nil : ∀ {τ τ' : Value}, τ' = τ → URead0 D τ [] τ'
  | mutLoan : ∀ {τ σ τ' : Value} {α : Option LftVar} {Q : List SelfCover.UProj},
      τ = .mutLoan α σ → Q ≠ [] → URead0 D σ Q τ' → URead0 D τ Q τ'
  | shrLoan : ∀ {τ σ τ' : Value} {α : Option LftVar} {Q : List SelfCover.UProj},
      τ = .shrLoan α σ → Q ≠ [] → URead0 D σ Q τ' → URead0 D τ Q τ'
  | resLoan : ∀ {τ τ_p τ_c τ_f τ' : Value} {α β : Option LftVar} {Q : List SelfCover.UProj},
      τ = .resLoan α τ_p τ_c β τ_f → Q ≠ [] → URead0 D τ_f Q τ' → URead0 D τ Q τ'
  | box : ∀ {τ σ τ' : Value} {Q Q' : List SelfCover.UProj},
      τ = .box σ → Q = .deref :: Q' → URead0 D σ Q' τ' → URead0 D τ Q τ'
  | mutBorrow : ∀ {τ τ_p τ_c τ' : Value} {α : Option LftVar} {Q Q' : List SelfCover.UProj},
      τ = .mutBorrow α τ_p τ_c → Q = .deref :: Q' → URead0 D τ_c Q' τ' → URead0 D τ Q τ'
  | resBorrow : ∀ {τ τ_p τ_f τ' : Value} {α β : Option LftVar} {Q Q' : List SelfCover.UProj},
      τ = .resBorrow α τ_p β τ_f → Q = .deref :: Q' → URead0 D τ_p Q' τ' → URead0 D τ Q τ'
  | tuple : ∀ {τ τ_k τ' : Value} {τs : List Value} {k : Nat} {Q Q' : List SelfCover.UProj},
      τ = .tuple τs → Q = .field k :: Q' → τs[k]? = some τ_k → URead0 D τ_k Q' τ' →
      URead0 D τ Q τ'
  | cons : ∀ {τ υ_k τ' : Value} {T : String} {n k : Nat} {τs υs : List Value}
      {Q Q' : List SelfCover.UProj},
      τ = .cons T n τs υs → Q = .ctorField n k :: Q' → υs[k]? = some υ_k →
      URead0 D υ_k Q' τ' → URead0 D τ Q τ'
  | adt : ∀ {τ τ_k τ' : Value} {T : String} {T_d : TypeDecl} {n k : Nat}
      {αs : List (Option Lifetime)} {τs : List Value} {Q Q' : List SelfCover.UProj},
      τ = .adt T (αs.map LftVar.ofOpt) τs → Q = .ctorField n k :: Q' →
      D.HasTypeDecl T T_d →
      (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n))[k]? = some τ_k →
      URead0 D τ_k Q' τ' → URead0 D τ Q τ'

inductive UReadIter0 (D : DeclCtx) (τ : Value) (Q : List SelfCover.UProj) :
    Nat → Value → Prop where
  | zero : ∀ {τ' : Value}, τ' = τ → UReadIter0 D τ Q 0 τ'
  | succ : ∀ {k : Nat} {τ'' τ' : Value},
      UReadIter0 D τ Q k τ'' → URead0 D τ'' Q τ' → UReadIter0 D τ Q (k + 1) τ'

/-- The declarations are equivariant at `∅⃗` under `g`: instantiating a constructor at the
    mapped arguments maps its field types. For consistent declarations (fields mention only
    bound lifetimes and no `∅`) and `g(∅) = ∅` this is `Value.substDecl_mapOpt`. -/
def DeclEquivariant (D : DeclCtx) (g : Option Lifetime → Option Lifetime) : Prop :=
  ∀ (T : String) (T_d : TypeDecl) (n : Nat) (αs : List (Option Lifetime)) (τs : List Value),
    D.HasTypeDecl T T_d →
    (T_d.fieldTypes n αs τs (T_d.emptyExistsArgs n)).map (·.mapOptLifetimes g) =
      T_d.fieldTypes n (αs.map g) (τs.map (·.mapOptLifetimes g)) (T_d.emptyExistsArgs n)

variable {D : DeclCtx} {g : Option Lifetime → Option Lifetime}

theorem adt_map (T : String) (αs : List (Option Lifetime)) (τs : List Value) :
    (Value.adt T (αs.map LftVar.ofOpt) τs).mapOptLifetimes g =
      .adt T ((αs.map g).map LftVar.ofOpt) (τs.map (·.mapOptLifetimes g)) := by
  simp [Value.mapOptLifetimes, List.map_map, Function.comp_def]

/-- **(K1) `uread` commutes with lifetime maps** (2∅). -/
theorem URead0.map (hD : DeclEquivariant D g) {τ r : Value} {Q : List SelfCover.UProj}
    (h : URead0 D τ Q r) : URead0 D (τ.mapOptLifetimes g) Q (r.mapOptLifetimes g) := by
  induction h with
  | nil he => subst he; exact .nil rfl
  | mutLoan he hQ _ ih => subst he; exact .mutLoan (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ ih
  | shrLoan he hQ _ ih => subst he; exact .shrLoan (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ ih
  | resLoan he hQ _ ih => subst he; exact .resLoan (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ ih
  | box he hQ _ ih => subst he; exact .box (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ ih
  | mutBorrow he hQ _ ih => subst he; exact .mutBorrow (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ ih
  | resBorrow he hQ _ ih => subst he; exact .resBorrow (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ ih
  | tuple he hQ hk _ ih =>
      subst he
      exact .tuple (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ (by simp [List.getElem?_map, hk]) ih
  | cons he hQ hk _ ih =>
      subst he
      exact .cons (by simp only [Value.mapOptLifetimes]; try exact rfl) hQ (by simp [List.getElem?_map, hk]) ih
  | @adt τ0 τ_k τ' T T_d n k αs τs Q Q' he hQ hd hk _ ih =>
      subst he
      rw [adt_map]
      refine .adt rfl hQ hd ?_ ih
      rw [← hD T T_d n αs τs hd, List.getElem?_map, hk]
      rfl

/-- `τ` is fixed by `g`. -/
def Fixed (g : Option Lifetime → Option Lifetime) (τ : Value) : Prop := τ.mapOptLifetimes g = τ

/-- **(K2) A `g`-fixed type only reads `g`-fixed types** (2∅): subterms of fixed types are
    fixed, and a folded header with fixed arguments has fixed field types at `∅⃗`. -/
theorem URead0.fixed (hD : DeclEquivariant D g) {τ r : Value} {Q : List SelfCover.UProj}
    (h : URead0 D τ Q r) : Fixed g τ → Fixed g r := by
  induction h with
  | nil he => subst he; exact id
  | mutLoan he _ _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.mutLoan.injEq] at hf; exact hf.2
  | shrLoan he _ _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.shrLoan.injEq] at hf; exact hf.2
  | resLoan he _ _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.resLoan.injEq] at hf; exact hf.2.2.2.2
  | box he _ _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.box.injEq] at hf; exact hf
  | mutBorrow he _ _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.mutBorrow.injEq] at hf; exact hf.2.2
  | resBorrow he _ _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.resBorrow.injEq] at hf; exact hf.2.1
  | @tuple τ0 τ_k τ' τs k Q Q' he _ hk _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.tuple.injEq] at hf
      have := congrArg (·[k]?) hf
      simp only [List.getElem?_map, hk, Option.map_some] at this
      exact Option.some.inj this
  | @cons τ0 υ_k τ' T n k τs υs Q Q' he _ hk _ ih =>
      subst he; intro hf; apply ih
      simp only [Fixed, Value.mapOptLifetimes, Value.cons.injEq] at hf
      have := congrArg (·[k]?) hf.2.2.2
      simp only [List.getElem?_map, hk, Option.map_some] at this
      exact Option.some.inj this
  | @adt τ0 τ_k τ' T T_d n k αs τs Q Q' he _ hd hk _ ih =>
      subst he; intro hf; apply ih
      unfold Fixed at hf
      rw [adt_map] at hf
      simp only [Value.adt.injEq, LftVar.map_ofOpt_inj] at hf
      obtain ⟨-, hα, hτ⟩ := hf
      have hl := hD T T_d n αs τs hd
      rw [hα, hτ] at hl
      have := congrArg (·[k]?) hl
      simp only [List.getElem?_map, hk, Option.map_some] at this
      exact Option.some.inj this

/-- **(K3) `uread` is functional** (2∅). -/
theorem URead0.det {τ r r' : Value} {Q : List SelfCover.UProj}
    (h : URead0 D τ Q r) (h' : URead0 D τ Q r') : r = r' := by
  induction h generalizing r' with
  | nil he => subst he; cases h' with
    | nil he' => exact he'.symm
    | _ => simp_all
  | mutLoan he hQ _ ih =>
      subst he
      cases h' with
      | mutLoan he' _ hr' =>
          simp only [Value.mutLoan.injEq] at he'
          obtain ⟨-, rfl⟩ := he'
          exact ih hr'
      | _ => simp_all
  | shrLoan he hQ _ ih =>
      subst he
      cases h' with
      | shrLoan he' _ hr' =>
          simp only [Value.shrLoan.injEq] at he'
          obtain ⟨-, rfl⟩ := he'
          exact ih hr'
      | _ => simp_all
  | resLoan he hQ _ ih =>
      subst he
      cases h' with
      | resLoan he' _ hr' =>
          simp only [Value.resLoan.injEq] at he'
          obtain ⟨-, -, -, -, rfl⟩ := he'
          exact ih hr'
      | _ => simp_all
  | box he hQ _ ih =>
      subst he; subst hQ
      cases h' with
      | box he' hQ' hr' =>
          simp only [Value.box.injEq, List.cons.injEq] at he' hQ'
          obtain ⟨-, rfl⟩ := hQ'
          subst he'
          exact ih hr'
      | _ => simp_all
  | mutBorrow he hQ _ ih =>
      subst he; subst hQ
      cases h' with
      | mutBorrow he' hQ' hr' =>
          simp only [Value.mutBorrow.injEq, List.cons.injEq] at he' hQ'
          obtain ⟨-, rfl⟩ := hQ'
          obtain ⟨-, -, rfl⟩ := he'
          exact ih hr'
      | _ => simp_all
  | resBorrow he hQ _ ih =>
      subst he; subst hQ
      cases h' with
      | resBorrow he' hQ' hr' =>
          simp only [Value.resBorrow.injEq, List.cons.injEq] at he' hQ'
          obtain ⟨-, rfl⟩ := hQ'
          obtain ⟨-, rfl, -, -⟩ := he'
          exact ih hr'
      | _ => simp_all
  | tuple he hQ hk _ ih =>
      subst he; subst hQ
      cases h' with
      | tuple he' hQ' hk' hr' =>
          simp only [Value.tuple.injEq, List.cons.injEq, SelfCover.UProj.field.injEq] at he' hQ'
          obtain ⟨rfl, rfl⟩ := hQ'
          subst he'
          rw [hk] at hk'
          cases hk'
          exact ih hr'
      | _ => simp_all
  | cons he hQ hk _ ih =>
      subst he; subst hQ
      cases h' with
      | cons he' hQ' hk' hr' =>
          simp only [Value.cons.injEq, List.cons.injEq, SelfCover.UProj.ctorField.injEq] at he' hQ'
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hQ'
          obtain ⟨-, -, -, rfl⟩ := he'
          rw [hk] at hk'
          cases hk'
          exact ih hr'
      | _ => simp_all
  | adt he hQ hd hk _ ih =>
      subst he; subst hQ
      cases h' with
      | adt he' hQ' hd' hk' hr' =>
          simp only [Value.adt.injEq, LftVar.map_ofOpt_inj, List.cons.injEq,
            SelfCover.UProj.ctorField.injEq] at he' hQ'
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hQ'
          obtain ⟨rfl, rfl, rfl⟩ := he'
          have := hd.symm.trans hd'
          simp only [DeclCtx.HasTypeDecl] at hd hd'
          rw [hd] at hd'
          cases hd'
          rw [hk] at hk'
          cases hk'
          exact ih hr'
      | _ => simp_all

theorem UReadIter0.map (hD : DeclEquivariant D g) {τ r : Value} {Q : List SelfCover.UProj} :
    ∀ {j : Nat}, UReadIter0 D τ Q j r →
      UReadIter0 D (τ.mapOptLifetimes g) Q j (r.mapOptLifetimes g)
  | 0, .zero he => .zero (by rw [he])
  | _ + 1, .succ hk hr => .succ (UReadIter0.map hD hk) (hr.map hD)

theorem UReadIter0.det {τ r r' : Value} {Q : List SelfCover.UProj} :
    ∀ {j : Nat}, UReadIter0 D τ Q j r → UReadIter0 D τ Q j r' → r = r'
  | 0, .zero he, .zero he' => he.trans he'.symm
  | _ + 1, .succ hk hr, .succ hk' hr' => by
      have := UReadIter0.det hk hk'
      subst this
      exact hr.det hr'

/-- **(K4) Finite-depth independence.** If the `j₀`-th iteration of `uread` on `τ` reads a
    `g`-fixed type, then from `j₀` on, the iterations of `g(τ)` read exactly the iterations
    of `τ`: `uread^j(g(τ), Π) = uread^j(τ, Π)` for `j ≥ j₀` whenever the latter is non-empty. -/
theorem iter_eventually_eq (hD : DeclEquivariant D g) {τ r₀ : Value}
    {Q : List SelfCover.UProj} {j₀ : Nat} (h₀ : UReadIter0 D τ Q j₀ r₀) (hfix : Fixed g r₀) :
    ∀ j ≥ j₀, ∀ r, UReadIter0 D τ Q j r →
      Fixed g r ∧ ∀ r', UReadIter0 D (τ.mapOptLifetimes g) Q j r' → r' = r := by
  have fixed : ∀ j ≥ j₀, ∀ r, UReadIter0 D τ Q j r → Fixed g r := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro r hr; rw [UReadIter0.det hr h₀]; exact hfix
    | succ j hj ih =>
        intro r hr
        cases hr with
        | succ hk hr => exact hr.fixed hD (ih _ hk)
  intro j hj r hr
  refine ⟨fixed j hj r hr, fun r' hr' => ?_⟩
  have := UReadIter0.det hr' (hr.map hD)
  rw [this]
  exact fixed j hj r hr

end BorrowCheck.BC.F9Key

/--
info: 'BorrowCheck.BC.F9Key.iter_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms BorrowCheck.BC.F9Key.iter_eventually_eq
