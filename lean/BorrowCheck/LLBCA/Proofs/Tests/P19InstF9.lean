import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverSubtype

/-! Scratch (never imported, never committed): `reports/p19-restate.md` Checkpoint 27.
F9 (`F9Counterexample.lean`) under instantiated projections: before the fold the cover path
carries no instantiation; after BC folds the explicit `E::C_0` at the fresh hidden `γ'`, the
re-chosen path `[.(0, 0, []), *, .(0, 0, [γ']), *]` reads `τ_f` at every depth again.

    E⟨X⟩ ::= E ∃γ { f : Box<T⟨X⟩> }
    T⟨X⟩ ::= T { self : Box<E::C_0⟨X⟩{Box<T⟨X⟩>}>, r : X } -/

namespace BorrowCheck.BC.P19InstF9

abbrev γ : Lifetime := ⟨"γ"⟩

abbrev Ed : TypeDecl where
  name := "E"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [γ],
       fields := [{ name := none, type := .box (.adt "T" [] [.var "X"]) }] }]
  «move» := none
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev Td : TypeDecl where
  name := "T"
  lifetimes := []
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [{ name := none, «exists» := [],
       fields := [{ name := none,
                    type := .box (.cons "E" 0 [.var "X"] [.box (.adt "T" [] [.var "X"])]) },
                  { name := none, type := .var "X" }] }]
  «move» := none
  «copy» := none
  forget := [true]
  call := [true]
  lifetimeConstraints := ∅

abbrev D : DeclCtx := ⟨[Td, Ed], []⟩

theorem hasT : D.HasTypeDecl "T" Td := by simp [DeclCtx.HasTypeDecl, List.find?]
theorem hasE : D.HasTypeDecl "E" Ed := by simp [DeclCtx.HasTypeDecl, List.find?]

abbrev P : Value := .var "P"
abbrev τf : Value := .adt "T" [] [P]
/-- The ghost formed by the cycle. -/
abbrev τc : Value := .cons "T" 0 [P] [.box (.cons "E" 0 [P] [.box (.mutLoan none τf)]), P]
/-- The ghost after BC's fold of `E::C_0` at the hidden `γ'` (`F9Counterexample.fold`). -/
abbrev τc' : Value := .cons "T" 0 [P] [.box (.adt "E" [] [P]), P]
abbrev γ' : Lifetime := ⟨"g"⟩

theorem fieldTypes_Td :
    Td.fieldTypes 0 [] [P] [] = [.box (.cons "E" 0 [P] [.box τf]), P] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    List.findIdx?_cons]

theorem fieldTypes_Ed_γ' : Ed.fieldTypes 0 [] [P] ([γ'].map some) = [.box τf] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.tyArg,
    List.findIdx?_cons]

open BorrowCheck.LLBCA

/-- The path before the fold: no instantiation. -/
abbrev PiB : List SelfCover.UProj := [.ctorField 0 0 [], .deref, .ctorField 0 0 [], .deref]
/-- The path after the fold: the folded `E` is read at `[γ']`. -/
abbrev PiA : List SelfCover.UProj := [.ctorField 0 0 [], .deref, .ctorField 0 0 [γ'], .deref]

/-- `T⟨P⟩` reads `τ_f` along any path whose second projection is into an explicit `E`. -/
theorem read_τf (ηs : List Lifetime) :
    SelfCover.URead D τf [.ctorField 0 0 [], .deref, .ctorField 0 0 ηs, .deref] τf := by
  refine .adt (αs := []) (τ_k := .box (.cons "E" 0 [P] [.box τf])) (ηs := []) rfl rfl hasT
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor]) ?_ ?_
  · rw [List.map_nil, fieldTypes_Td]; rfl
  · exact .box rfl rfl (.cons rfl rfl rfl (.box rfl rfl (.nil rfl)))

theorem strip_τf : SelfCover.strip τf = τf := by simp [SelfCover.strip]

theorem read1 : SelfCover.URead D τc PiB (.mutLoan none τf) :=
  .cons rfl rfl rfl (.box rfl rfl (.cons rfl rfl rfl (.box rfl rfl (.nil rfl))))

theorem readm : SelfCover.URead D (.mutLoan none τf) PiB τf :=
  .mutLoan (α := none) rfl (by simp) (read_τf [])

theorem iterB : ∀ k, SelfCover.UReadIter D τc PiB (k + 2) τf
  | 0 => .succ (.succ (.zero rfl) read1) readm
  | k + 1 => .succ (iterB k) (read_τf [])

/-- `covers` before the fold, without instantiation (`k₀ = 1`), in every context. -/
theorem covers_before (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) : SelfCover.Covers D Δ Γ τf τc := by
  refine .inr ⟨PiB, 1, by simp, fun hm => ?_, fun k hk => ?_⟩
  · simp only [PiB, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false,
      SelfCover.UProj.ctorField.injEq, or_self] at hm
    obtain ⟨-, -, rfl⟩ := hm
    simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    cases j with
    | zero =>
        refine ⟨⟨_, .succ (.zero rfl) read1⟩, fun τ hτ => ?_⟩
        obtain rfl := hτ.det (.succ (.zero rfl) read1)
        exact ⟨∅, by simp only [SelfCover.strip]; exact .refl rfl⟩
    | succ j =>
        refine ⟨⟨_, iterB j⟩, fun τ hτ => ?_⟩
        obtain rfl := hτ.det (iterB j)
        exact ⟨∅, by rw [strip_τf]; exact .refl rfl⟩

theorem read1A : SelfCover.URead D τc' PiA τf := by
  refine .cons rfl rfl rfl (.box rfl rfl ?_)
  refine .adt (αs := []) (T_d := Ed) (τ_k := .box τf) (ηs := [γ']) rfl rfl hasE
    (by simp [TypeDecl.ctorExists, TypeDecl.ctor]) ?_ (.box rfl rfl (.nil rfl))
  rw [fieldTypes_Ed_γ']; rfl

theorem iterA : ∀ k, SelfCover.UReadIter D τc' PiA (k + 1) τf
  | 0 => .succ (.zero rfl) read1A
  | k + 1 => .succ (iterA k) (read_τf [γ'])

/-- **F9 under instantiated projections**: after the fold at `γ'`, which the step hides, the
    re-chosen path covers `τ_f` again (`k₀ = 1`). -/
theorem covers_after (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx) (hγ' : γ' ∈ Γ.hidden) :
    SelfCover.Covers D Δ Γ τf τc' := by
  refine .inr ⟨PiA, 1, by simp, fun hm => ?_, fun k hk => ?_⟩
  · simp only [PiA, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false,
      SelfCover.UProj.ctorField.injEq] at hm
    rcases hm with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · simp
    · simpa using hγ'
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨⟨_, iterA j⟩, fun τ hτ => ?_⟩
    obtain rfl := hτ.det (iterA j)
    exact ⟨∅, by rw [strip_τf]; exact .refl rfl⟩

/-- info: 'BorrowCheck.BC.P19InstF9.covers_before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covers_before

/-- info: 'BorrowCheck.BC.P19InstF9.covers_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covers_after

end BorrowCheck.BC.P19InstF9
