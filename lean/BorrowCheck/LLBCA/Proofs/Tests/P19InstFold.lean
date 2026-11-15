import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): `reports/p19-restate.md` Checkpoint 27.
L3-fold (`reports/p19-cp21-review.md` §2, `P19CP21Fold.lean`) under instantiated projections:
the formation's cover holds with the path `[.0, *, .(1, 0, [η]), *]`, `η` the hidden list
recorded by the folded `V` value that holds the self-loan.

    V⟨'d, X⟩ ::= C_0 {}
               | C_1 ∃γ { s : Box<mut_loan 'd (Box<V⟨'d, X⟩>, Box<mut_loan γ X>)>,
                          b : &γ mut (X | X),
                          t : Box<mut_loan γ X> }

`τ_f = (Box<V⟨δ, P⟩>, Box<mut_loan η P>)`, ghost `τ_c = (Box<V⟨δ, P⟩>, Box<P>)`. -/

namespace BorrowCheck.BC.P19InstFold

abbrev d : Lifetime := ⟨"d"⟩
abbrev γ : Lifetime := ⟨"g"⟩
abbrev X : Value := .var "X"

abbrev Vd : TypeDecl where
  name := "V"
  lifetimes := [⟨d, .invariant⟩]
  typeVars := [⟨"X", .invariant⟩]
  constructors :=
    [{ name := none, «exists» := [], fields := [] },
     { name := none, «exists» := [γ],
       fields := [{ name := none,
                    type := .box (.mutLoan (some (.free d))
                      (.tuple [.box (.adt "V" [some (.free d)] [X]),
                               .box (.mutLoan (some (.free γ)) X)])) },
                  { name := none, type := .mutBorrow (some (.free γ)) X X },
                  { name := none, type := .box (.mutLoan (some (.free γ)) X) }] }]
  «move» := some [false]
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev D : DeclCtx := ⟨[Vd], []⟩

theorem hasV : D.HasTypeDecl "V" Vd := by simp [DeclCtx.HasTypeDecl, List.find?]

abbrev P : Value := .var "P"
abbrev δ : Lifetime := ⟨"e"⟩
abbrev η : Lifetime := ⟨"h"⟩
abbrev VδP : Value := .adt "V" ([some δ].map LftVar.ofOpt) [P]
abbrev τf : Value := .tuple [.box VδP, .box (.mutLoan (some (.free η)) P)]
abbrev τc : Value := .tuple [.box VδP, .box P]
/-- The read at every depth: the self-loan's slot, `Box<mut_loan δ τ_f>` without its box. -/
abbrev m : Value := .mutLoan (some (.free δ)) τf

def Δ1 : LLBCA.TyVarCtx := ⟨fun a => if a = "P" then some (.var "P") else none, {⟨"P", .move⟩}⟩

theorem fieldTypes_V_η :
    Vd.fieldTypes 1 [some δ] [P] ([η].map some) =
      [.box m, .mutBorrow (some (.free η)) P P, .box (.mutLoan (some (.free η)) P)] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    TypeDecl.substLftVar]

open BorrowCheck.LLBCA

/-- The cover path: component `0`, the box, field `0` of `V::C_1` read at `[η]`, the box. -/
abbrev Pi0 : List SelfCover.UProj := [.field 0, .deref, .ctorField 1 0 [η], .deref]

/-- One iteration from any pair whose first component is `Box<V⟨δ, P⟩>` reads `m`. -/
theorem read_pair (x : Value) : SelfCover.URead D (.tuple [.box VδP, x]) Pi0 m := by
  refine .tuple (τs := [.box VδP, x]) (k := 0) rfl rfl rfl ?_
  refine .box rfl rfl ?_
  refine .adt (T_d := Vd) (αs := [some δ]) (τs := [P]) (ηs := [η]) rfl rfl hasV
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor]) (by rw [fieldTypes_V_η]; rfl) ?_
  exact .box rfl rfl (.nil rfl)

theorem read_m : SelfCover.URead D m Pi0 m :=
  .mutLoan (α := some δ) (σ := τf) (by simp) (by simp) (read_pair (.box (.mutLoan (some (.free η)) P)))

theorem iter_m : ∀ k ≥ 1, SelfCover.UReadIter D τc Pi0 k m
  | 0, h => absurd h (by decide)
  | 1, _ => .succ (.zero rfl) (read_pair (.box P))
  | k + 2, _ => .succ (iter_m (k + 1) (by omega)) read_m

theorem strip_m : SelfCover.strip m = τf := by
  simp [SelfCover.strip]

/-- **L3-fold holds under instantiated projections**: `covers(Γ, τ_f, τ_c)` in every context
    where the recorded `η` is hidden (`hidden_wf`), with `k₀ = 1`. -/
theorem covers_fold (Γ : LLBCA.LftCtx) (hη : η ∈ Γ.hidden) : SelfCover.Covers D Δ1 Γ τf τc := by
  refine .inr ⟨Pi0, 1, by simp, fun hm => ?_, fun k hk => ⟨⟨m, iter_m k hk⟩, fun τ hτ => ?_⟩⟩
  · simp only [Pi0, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false,
      SelfCover.UProj.ctorField.injEq] at hm
    obtain ⟨-, -, rfl⟩ := hm
    simpa using hη
  · obtain rfl := hτ.det (iter_m k hk)
    exact ⟨∅, by rw [strip_m]; exact .refl rfl⟩

/-- info: 'BorrowCheck.BC.P19InstFold.covers_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covers_fold

end BorrowCheck.BC.P19InstFold
