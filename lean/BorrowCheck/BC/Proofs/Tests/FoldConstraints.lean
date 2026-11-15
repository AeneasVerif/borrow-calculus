import BorrowCheck.BC.Tactics.WellFormed

/-! Scratch (never imported, never committed): `reports/bc-fold-constraints.md`.

    T⟨'a, 'b⟩ where 'a ≤ 'b ::= T ∃γ { f : &γ mut (&'a u32 | &'b u32) }       (existential)
    S⟨'a, 'b⟩ where 'a ≤ 'b ::= S { f : &'a u32, g : &'b u32 }                 (plain)
-/

namespace BorrowCheck.BC.FoldConstraints

abbrev a : Lifetime := ⟨"a"⟩
abbrev b : Lifetime := ⟨"b"⟩
abbrev γ : Lifetime := ⟨"γ"⟩
abbrev x₁ : Lifetime := ⟨"x1"⟩
abbrev x₂ : Lifetime := ⟨"x2"⟩
abbrev tU32 : Value := .lit (.int IntTy.u32)

abbrev Td : TypeDecl where
  name := "T"
  lifetimes := [⟨a, .invariant⟩, ⟨b, .invariant⟩]
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [γ],
       fields := [{ name := none,
                    type := .mutBorrow (some (.free γ)) (.shrBorrow (some (.free a)) tU32)
                      (.shrBorrow (some (.free b)) tU32) }] }]
  «move» := some []
  «copy» := none
  forget := []
  call := []
  lifetimeConstraints := {Lifetime.le a b}

abbrev Sd : TypeDecl where
  name := "S"
  lifetimes := [⟨a, .covariant⟩, ⟨b, .covariant⟩]
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [],
       fields := [{ name := none, type := .shrBorrow (some (.free a)) tU32 },
                  { name := none, type := .shrBorrow (some (.free b)) tU32 }] }]
  «move» := some []
  «copy» := none
  forget := []
  call := []
  lifetimeConstraints := {Lifetime.le a b}

abbrev D : DeclCtx := ⟨[Td, Sd], []⟩

theorem hasT : D.HasTypeDecl "T" Td := by simp [DeclCtx.HasTypeDecl, List.find?]
theorem hasS : D.HasTypeDecl "S" Sd := by simp [DeclCtx.HasTypeDecl, List.find?]

/-! ### Lifetime contexts: `x₁`, `x₂` (and `γ`) live, **no constraint** -/

def Γ0 : LftCtx where
  live := {x₁, x₂, γ}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

abbrev fld : Value :=
  .mutBorrow (some (.free γ)) (.shrBorrow (some (.free x₁)) tU32)
    (.shrBorrow (some (.free x₂)) tU32)

theorem fieldTypes_T : Td.fieldTypes 0 [some x₁, some x₂] [] [some γ] = [fld] := by
  simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
    Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.substLftVar,
    List.findIdx?_cons]

/-- **Fold (ExtSubtype-Cons-Adt), existential ADT.** `T{ &γ mut (&x₁ u32 | &x₂ u32) }`
    folds to `T⟨x₁, x₂⟩` although `Γ0` has no `x₁ ≤ x₂`: no premise of the rule
    mentions `T_d.lifetimeConstraints`. -/
theorem fold_T (G : LftCtx) :
    ExtSubtype D .empty ⟨G, {γ}, ∅, ∅⟩ ∅ .regular (.cons "T" 0 [] [fld])
      (.adt "T" ([some x₁, some x₂].map LftVar.ofOpt) []) := by
  refine .consAdt (T_d := Td) (n := 0) (αs' := [some x₁, some x₂]) (τs := []) (τs' := [])
    (υs := [fld]) (τf := [fld]) (γs := [γ]) (Γs := [⟨G, ∅, ∅, ∅⟩])
    rfl rfl hasT rfl rfl (fun j hj => by simp at hj) (by simp) rfl
    (by simp) (by simp) ?nf (fun j hj => by simp at hj) fieldTypes_T rfl ?split rfl ?fld
  case nf =>
    intro i hi
    match i, hi with
    | 0, _ => intro a' h; simp at h; subst h; simp [ExtLftCtx.forbidden, ExtLftCtx.exists]
    | 1, _ => intro a' h; simp at h; subst h; simp [ExtLftCtx.forbidden, ExtLftCtx.exists]
  case split =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k; simp [ExtLftCtx.withHide]
    · intro x hx; simp at hx
    · intro x hx; simp at hx
    · intro k j hkj
      exact absurd (Fin.ext (by have := k.isLt; have := j.isLt; simp at *)) hkj
    · intro k; simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  case fld =>
    intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])

/-- **Fold (Subtype-Cons-Adt), plain ADT.** `S{ &x₁ u32, &x₂ u32 }` folds to `S⟨x₁, x₂⟩`
    in `Γ0` (no `x₁ ≤ x₂`): the property is pre-existing in the base calculus. -/
theorem fold_S :
    Subtype D .empty Γ0 ∅ (.cons "S" 0 [] [.shrBorrow (some (.free x₁)) tU32,
        .shrBorrow (some (.free x₂)) tU32])
      (.adt "S" ([some x₁, some x₂].map LftVar.ofOpt) []) := by
  refine .consAdt (T_d := Sd) (n := 0) (αs' := [some x₁, some x₂]) (τs := []) (τs' := [])
    (τf := [.shrBorrow (some (.free x₁)) tU32, .shrBorrow (some (.free x₂)) tU32])
    rfl rfl hasS rfl rfl (fun j hj => by simp at hj) (by simp) rfl ?ft ?len ?flds
  case ft =>
    simp (config := {decide := true}) [TypeDecl.fieldTypes, TypeDecl.ctor, Constructor.types,
      Value.substDecl, TypeDecl.ctorBinders, TypeDecl.ctorExists, TypeDecl.substLftVar,
      List.findIdx?_cons]
  case len => rfl
  case flds =>
    intro k hk
    match k, hk with
    | 0, _ => exact .refl rfl
    | 1, _ => exact .refl rfl

/-- `Γ''` of Reorg-Subtype-Exists for `Α = {γ}`: `γ` is no longer live. -/
def Γ1 : LftCtx where
  live := {x₁, x₂}
  frozen := ∅
  constraints := ∅
  frozenLive := by simp
  liveValid := by simp

abbrev hdr : Value := .adt "T" ([some x₁, some x₂].map LftVar.ofOpt) []

theorem env_fold (G : LftCtx) :
    ExtEnvSubtype D .empty ⟨G, {γ}, ∅, ∅⟩ ⟨[("y", .cons "T" 0 [] [fld])]⟩ ⟨[("y", hdr)]⟩ := by
  simp only [ExtEnvSubtype]
  refine ⟨trivial, ⟨G, {γ}, ∅, ∅⟩, ⟨G, ∅, ∅, {γ}⟩, ?_, fold_T G, trivial⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    match k with
    | ⟨0, _⟩ => exact rfl
    | ⟨1, _⟩ => exact rfl
  · intro x hx
    simp only [Finset.mem_biUnion] at hx
    obtain ⟨⟨k, hk⟩, -, hx⟩ := hx
    match k, hk with
    | 0, _ => exact hx
    | 1, _ => simp at hx
  · intro x hx
    simp only [Finset.mem_biUnion] at hx
    obtain ⟨⟨k, hk⟩, -, hx⟩ := hx
    match k, hk with
    | 0, _ => simp at hx
    | 1, _ => simp at hx
  · intro k j hkj
    match k, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hkj
    | ⟨0, _⟩, ⟨1, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [ExtLftCtx.exists]
  · intro k
    match k with
    | ⟨0, _⟩ => simp [ExtLftCtx.exists]
    | ⟨1, _⟩ => simp [ExtLftCtx.exists]

/-- **The whole Reorg-Subtype-Exists step** `Γ0, [y ↦ T{fld}] ⇝ Γ1, [y ↦ T⟨x₁, x₂⟩]`
    (`Α = {γ}`, `Β = ∅`, `𝒞 = ∅`): BC accepts it; `Γ1` has no `x₁ ≤ x₂`. -/
theorem reorg_fold :
    DirectReorg D .empty Γ0 ⟨[("y", .cons "T" 0 [] [fld])]⟩ Γ1 ⟨[("y", hdr)]⟩ := by
  refine .subtypeExists (Α := {γ}) (Β := ∅) (C := ∅) ?h1 ?h2 ?h3 ?h4 ?h5 rfl ?env rfl ?valid ?eq
  case h1 => simp [Γ0]
  case h2 => simp [Γ0]
  case h3 => simp [Γ0]
  case h4 => simp
  case h5 => simp
  case env => exact env_fold _
  case valid => bc_solve
  case eq => simp only [Γ1, Γ0]; congr 1

/-! ### The guard: `adt_lft_forgettable` fails once `x₂` is ended with `x₁` live -/

/-- In a context with no constraint, `≤` relates only equal or dead lifetimes. -/
theorem le_inv {Γ : LftCtx} (hC : Γ.constraints = ∅) {x y : Option Lifetime}
    (h : LftLe Γ x y) : x = y ∨ LftDead Γ x := by
  induction h with
  | refl he => exact Or.inl he
  | assum hc => rw [hC] at hc; simp at hc
  | deadLe hd => exact Or.inr hd
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | hd
      · exact ih₂
      · exact Or.inr hd

theorem kill_live : (Γ1.kill (some x₂)).live = {x₁} := by
  ext y
  simp only [LftCtx.kill, LftCtx.killSet]
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hn⟩
    simp [Γ1] at hy
    rcases hy with rfl | rfl
    · rfl
    · exact absurd ⟨x₂, by simp, .refl rfl⟩ hn
  · rintro rfl
    refine ⟨by simp [Γ1], ?_⟩
    rintro ⟨z, hz, hle⟩
    subst hz
    rcases le_inv (Γ := Γ1) rfl hle with h | h
    · simp at h
    · cases h with | mem hn => exact hn (by simp [Γ1])

theorem kill_constraints : (Γ1.kill (some x₂)).constraints = ∅ := by
  simp only [LftCtx.kill, LftCtx.killSet]
  ext c
  simp only [Finset.mem_filter]
  simp [Γ1]

theorem x₁_not_dead : ¬ LftDead (Γ1.kill (some x₂)) (some x₁) := by
  have hl : x₁ ∈ (Γ1.kill (some x₂)).live := by rw [kill_live]; simp
  generalize Γ1.kill (some x₂) = Γk at hl
  intro h
  cases h with | mem hn => exact hn hl

/-- **Ending `x₂` while `x₁` is live: `adt_lft_forgettable` fails**, so Forgettable-Adt
    (hence the pending branch of Endable-Adt, hence Reorg-EndLifetimes) cannot be used on
    `T⟨x₁, x₂⟩`. -/
theorem not_adtLftForgettable :
    ¬ AdtLftForgettable D (Γ1.kill (some x₂)) "T" [some x₁, some x₂] := by
  rintro ⟨T_d, hT, hc⟩
  have : T_d = Td := by
    simp [DeclCtx.HasTypeDecl, List.find?] at hT; exact hT.symm
  subst this
  have h := hc (Lifetime.le a b) (by simp)
  simp (config := {decide := true}) [TypeDecl.lftArg, Lifetime.le, List.findIdx?_cons] at h
  rcases le_inv kill_constraints h with h | h
  · simp at h
  · exact x₁_not_dead h

/-- Same for the plain `S⟨x₁, x₂⟩`. -/
theorem not_adtLftForgettable_S :
    ¬ AdtLftForgettable D (Γ1.kill (some x₂)) "S" [some x₁, some x₂] := by
  rintro ⟨T_d, hT, hc⟩
  have : T_d = Sd := by
    simp [DeclCtx.HasTypeDecl, List.find?] at hT; exact hT.symm
  subst this
  have h := hc (Lifetime.le a b) (by simp)
  simp (config := {decide := true}) [TypeDecl.lftArg, Lifetime.le, List.findIdx?_cons] at h
  rcases le_inv kill_constraints h with h | h
  · simp at h
  · exact x₁_not_dead h

#print axioms fold_S
#print axioms reorg_fold
#print axioms not_adtLftForgettable
#print axioms not_adtLftForgettable_S

end BorrowCheck.BC.FoldConstraints
