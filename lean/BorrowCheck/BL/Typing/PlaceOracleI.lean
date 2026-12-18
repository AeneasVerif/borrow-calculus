module

public import BorrowCheck.BL.Typing.FieldsI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: a PLACE ORACLE — the place-projection instances a rule lemma may use, each with BC's judgement and its
    meaning. The full place record gives one (`PlaceOracle.ofLaws`); BC's derivations, at `noDerefShr` off shared
    loans, give another (`PlaceOracle.ofBC`, `Typing/SoundPlaceI.lean`). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

/-- The path `Π` read in `τ` crosses no shared borrow and no shared loan (reserved loans are crossed into their
    current content). -/
def NoShrAlong : Ty → PathElems → Prop
  | .shrBorrow _ _, .deref :: _ => False
  | .shrLoan _ _, .loan :: _ => False
  | .box τ, .deref :: Pi => NoShrAlong τ Pi
  | .mutBorrow _ _ τ_c, .deref :: Pi => NoShrAlong τ_c Pi
  | .mutLoan _ τ, .loan :: Pi => NoShrAlong τ Pi
  | .resLoan _ _ τ_c _ _, .loan :: Pi => NoShrAlong τ_c Pi
  | .tuple τs, .field i :: Pi => ∀ h : i < τs.length, NoShrAlong τs[i] Pi
  | .cons _ _ _ υs, .field f :: Pi => ∀ h : f < υs.length, NoShrAlong υs[f] Pi
  | _, _ => True

/-- The path `π` of `Ω` crosses no shared borrow and no shared loan. -/
def Env.NoShrAt (Ω : Env) (π : Path) : Prop := ∀ τ, Ω.lookup π.pos = some τ → NoShrAlong τ π.projs

/-- Without a shared reference or a shared loan on the way, `immut` reaches what `mut` reaches. -/
theorem placeProj_mut_of_immut {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (h : Ty.PlaceProj Γ τ P k τ' Pi) (hs : NoShrAlong τ Pi) : Ty.PlaceProj Γ τ P .mut τ' Pi := by
  refine Ty.PlaceProj.rec (motive := fun τ P _ τ' Pi _ => NoShrAlong τ Pi → Ty.PlaceProj Γ τ P .mut τ' Pi)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hs
  · intro _ _ _ _ h₁ h₂ _; exact .base h₁ h₂
  · intro _ _ _ _ _ _ _ _ h₁ h₂ h₃ _ ih hs; subst h₁ h₃; exact .derefBox rfl h₂ rfl (ih hs)
  · intro _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ _ _ ih hs; subst h₁ h₃
    exact .derefMutBorrow rfl h₂ rfl (ih hs) (.inl (by simp))
  · intro _ _ _ _ _ _ _ _ _ h₁ _ h₃ _ _ _ hs; subst h₁ h₃; exact hs.elim
  · intro _ _ _ _ _ _ _ _ h₁ h₂ hd _ ih hs; subst h₁ h₂; exact .enterMutLoan rfl rfl hd (ih hs)
  · intro _ _ _ _ _ _ _ _ h₁ h₂ _ _ _ hs; subst h₁ h₂; exact hs.elim
  · intro _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ hα _ _ ih hs; subst h₁ h₂; exact .enterResLoan rfl rfl hα (.inl (by simp)) (ih hs)
  · intro _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ hi _ ih hs; subst h₁ h₃; exact .fieldTuple rfl h₂ rfl hi (ih (hs hi))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ hf _ ih hs; subst h₁ h₃; exact .fieldCons rfl h₂ rfl hf (ih (hs hf))

theorem envPlaceProj_mut_of_immut {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (h : Env.PlaceProj Γ Ω p .immut τ π) (hs : Env.NoShrAt Ω π) : Env.PlaceProj Γ Ω p .mut τ π := by
  obtain ⟨e₁, e₂, hx, hl, htp⟩ := h
  subst e₂
  exact .base e₁ rfl hx hl (placeProj_mut_of_immut htp (hs _ hl))

theorem noShared_to_noShrAlong {τ : Ty} {Pi : PathElems} (h : NoShared τ Pi) : NoShrAlong τ Pi := by
  induction h with
  | empty e => subst e; cases τ <;> simp [NoShrAlong]
  | box hv hp _ ih => subst hv hp; exact ih
  | mutBorrow hv hp _ ih => subst hv hp; exact ih
  | mutLoan hv hp _ ih => subst hv hp; exact ih
  | resLoan hv hp _ ih => subst hv hp; exact ih
  | fieldTuple hv hget hp _ ih =>
    subst hv hp
    intro hi
    rw [List.getElem?_eq_getElem hi] at hget
    cases hget
    exact ih
  | fieldCons hv hget hp _ ih =>
    subst hv hp
    intro hf
    rw [List.getElem?_eq_getElem hf] at hget
    cases hget
    exact ih

theorem envNoShared_to_noShrAt {Ω : Env} {π : Path} (h : EnvNoShared Ω π) : Env.NoShrAt Ω π := by
  cases h with
  | base hl hs =>
    intro τ hτ
    rw [hl] at hτ
    cases hτ
    exact noShared_to_noShrAlong hs

section Oracle

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- The meaning of an environment-level place projection: BC's derivation at the root type of the binding and
    the meaning of that type-level projection. -/
def EnvPlaceSem (Γ : LftCtx) (Ω : Env) (p : Place) (k : Capa) (τ' : Ty) (π : Path) : Prop :=
  ∃ (x : String) (P : List Proj) (i : Nat) (τ : Ty) (Pi : PathElems), p = ⟨x, P⟩ ∧ π = ⟨i, Pi⟩ ∧
    Ω.pos x = some i ∧ Ω.lookup i = some τ ∧ Ty.PlaceProj Γ τ P k τ' Pi ∧ SemPlaceI GF D Γ τ P k τ' Pi

/-- The place-projection instances a rule lemma may use. `tok` at the level of types, `ok` at the level of
    environments; `mutOfImmut`: on a path without shared reference or shared loan, `immut` reaches what `mut`
    does (the match on a declared type writes the place it reads). -/
structure PlaceOracle where
  tok : LftCtx → Ty → List Proj → Capa → Ty → PathElems → Prop
  tokBC : ∀ {Γ : LftCtx} {τ : Ty} {P : List Proj} {k : Capa} {τ' : Ty} {Pi : PathElems},
    tok Γ τ P k τ' Pi → Ty.PlaceProj Γ τ P k τ' Pi
  tokSound : ∀ {Γ : LftCtx} {τ : Ty} {P : List Proj} {k : Capa} {τ' : Ty} {Pi : PathElems},
    tok Γ τ P k τ' Pi → τ.Formed D → SemPlaceI GF D Γ τ P k τ' Pi
  ok : LftCtx → Env → Place → Capa → Ty → Path → Prop
  toBC : ∀ {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Ty} {π : Path},
    ok Γ Ω p k τ π → Env.PlaceProj Γ Ω p k τ π
  sound : ∀ {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Ty} {π : Path},
    ok Γ Ω p k τ π → Env.Formed D Ω → EnvPlaceSem GF D Γ Ω p k τ π
  mutOfImmut : ∀ {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path},
    ok Γ Ω p .immut τ π → Env.NoShrAt Ω π → ok Γ Ω p .mut τ π

end Oracle

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

/-- The oracle of the full place record: every derivation of BC. -/
def PlaceOracle.ofLaws (L : PlaceLawsI GF D) : PlaceOracle GF D where
  tok := Ty.PlaceProj
  tokBC := id
  tokSound := placeProj_soundI L
  ok := Env.PlaceProj
  toBC := id
  sound := fun h hΩ => by
    obtain ⟨e₁, e₂, hx, hl, htp⟩ := h
    obtain ⟨y, hy⟩ := Inv.lookup_mem hl
    exact ⟨_, _, _, _, _, e₁, e₂, hx, hl, htp, placeProj_soundI L htp (hΩ _ _ hy)⟩
  mutOfImmut := envPlaceProj_mut_of_immut

end BorrowCheck.BL.RulesI
