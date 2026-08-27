import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanReachable
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclPosMutBorrowBlk

/-! # ShrReachability of the interior mutable-loan block family

A field descent creates a reachable `[mutLoanSame, subst@mutLoan]` parent.
The permissive `Reachable.normalise` constructor then admits a normal,
constructor-preserving, measure-smaller child obtained by replacing the born
block with a smaller mutable-loan block and appending a mutable-loan comparison.
That child refutes all four `GateFreeLoanDichotomyW2` conclusions.
-/

namespace BorrowCheck.BC
namespace Block1HloanClose

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

@[simp] theorem shrPremiseByName_size
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlen : T_d.typeVars.length = τs.length)
    (hlen' : T_d.typeVars.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
      SubtypeVT D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (i : Nat) (hi : i < T_d.typeVars.length) :
    (TypeDecl.premiseByName hnd hlen hlen' hτ i hi).1.size =
      (hτ i (by omega) (by omega)).size := by
  have hname : T_d.tyVarName i = (T_d.typeVars[i]).name := by
    simp only [TypeDecl.tyVarName, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
  have e₀ : τs[i]'(by omega) =
      (T_d.tyArg τs (T_d.tyVarName i)).getD
        (.var (T_d.tyVarName i)) := by
    rw [hname, TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (show i < τs.length by omega),
      Option.getD_some]
  have e₁ : τs'[i]'(by omega) =
      (T_d.tyArg τs' (T_d.tyVarName i)).getD
        (.var (T_d.tyVarName i)) := by
    rw [hname, TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (show i < τs'.length by omega),
      Option.getD_some]
  exact (SubtypeVT.castEndsFull e₀ e₁
    (hτ i (by omega) (by omega))).2.2.1

theorem shrThree_le_subtypeVT_sizes
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p₁ p₂ p₃ : Variance} {a₁ b₁ a₂ b₂ a₃ b₃ : Value}
    (h₁ : SubtypeVT D Δ Γ p₁ a₁ b₁)
    (h₂ : SubtypeVT D Δ Γ p₂ a₂ b₂)
    (h₃ : SubtypeVT D Δ Γ p₃ a₃ b₃) :
    3 ≤ h₁.size + (h₂.size + h₃.size) := by
  have hp₁ := SubtypeVT.size_pos h₁
  have hp₂ := SubtypeVT.size_pos h₂
  have hp₃ := SubtypeVT.size_pos h₃
  omega

def ShrReachLeaf : Value := .lit .bool

def ShrReachAtom : Value := .tuple [ShrReachLeaf, ShrReachLeaf, ShrReachLeaf]

def ShrReachLoan : Value := .shrLoan none ShrReachAtom

def ShrReachDecl : TypeDecl where
  lifetimes := [⟨⟨"a"⟩, .invariant⟩]
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [⟨[.shrLoan (some ⟨"a"⟩)
      (.tuple [.var "X", .var "X", .var "X"])]⟩]
  move := none
  forget := none
  «end» := [true]
  lifetimeConstraints := ∅

noncomputable def ShrReachBlockDeclSize : Nat :=
  sizeOf (Value.shrLoan (some ⟨"a"⟩)
    (.tuple [.var "X", .var "X", .var "X"]))

def ShrReachD : DeclCtx :=
  ⟨fun T => if T = "R" then some ShrReachDecl else none⟩

theorem ShrReachD_lookup : ShrReachD.lookup "R" = ShrReachDecl := rfl

abbrev ShrReachΔ : TyVarCtx := TyVarCtx.empty
abbrev ShrReachΓ : LftCtx := LftCtx.empty

theorem ShrReachDecl_consistent : ShrReachDecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro C hC τ hτ
    simp only [ShrReachDecl, List.mem_singleton] at hC
    subst hC
    simp only [List.mem_singleton] at hτ
    subst hτ
    simp [ShrReachDecl, Value.allLifetimes, Value.typeVars,
      TypeDecl.boundLifetimes, TypeDecl.boundTypeVars]
  case refine_2 =>
    intro C hC τ hτ
    simp only [ShrReachDecl, List.mem_singleton] at hC
    subst hC
    simp only [List.mem_singleton] at hτ
    subst hτ
    simp [Value.noEmptyLifetime]
  case refine_3 => intro c hc; exact absurd hc (by simp [ShrReachDecl])
  case refine_4 => simp [ShrReachDecl]
  case refine_5 => simp [ShrReachDecl]
  case refine_6 =>
    intro C hC
    simp [ShrReachDecl] at hC
  case refine_7 =>
    intro C hC
    simp [ShrReachDecl] at hC
  case refine_8 => simp [ShrReachDecl]

theorem ShrReachDecl_ctors : ShrReachDecl.WellFormedCtors ShrReachD := by
  intro C hC i hi
  simp only [ShrReachDecl, List.mem_singleton] at hC
  subst hC
  have h0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst h0
  simp [ShrReachDecl, ShrReachD, TypeDecl.boundTyVarCtx,
    TypeDecl.boundTypeVars]

theorem ShrReachDecl_variance : ShrReachDecl.WfVarianceCond ShrReachD := by
  intro C hC τ hτ
  simp only [ShrReachDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  have hcontent :
      WfVariance ShrReachD false .covariant ShrReachDecl
        (.tuple [.var "X", .var "X", .var "X"]) := by
    refine WfVariance.tuple rfl ?_
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi' with rfl | rfl | rfl
    case inl =>
      exact WfVariance.var (i := 0) (by simp [ShrReachDecl]) rfl
        rfl (by simp [ShrReachDecl, LE.le, Variance.Le])
    case inr.inl =>
      exact WfVariance.var (i := 0) (by simp [ShrReachDecl]) rfl
        rfl (by simp [ShrReachDecl, LE.le, Variance.Le])
    case inr.inr =>
      exact WfVariance.var (i := 0) (by simp [ShrReachDecl]) rfl
        rfl (by simp [ShrReachDecl, LE.le, Variance.Le])
  exact WfVariance.shrLoanRegular (i := 0) (by simp [ShrReachDecl]) rfl rfl
    (by simp [ShrReachDecl, LE.le, Variance.Le])
    hcontent

theorem ShrReachDecl_lft : ShrReachDecl.WfLftConstraints ShrReachD := by
  intro C hC τ hτ
  simp only [ShrReachDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  simp [WfEndable, WfEndables, TypeDecl.tyVarEndable, ShrReachDecl]

theorem ShrReachDecl_wf : ShrReachDecl.WellFormed ShrReachD :=
  ⟨ShrReachDecl_consistent, ShrReachDecl_ctors, ShrReachDecl_variance,
    (by intro C hC; simp [ShrReachDecl] at hC),
    ⟨by intro C hC; simp [ShrReachDecl] at hC,
      by intro C hC; simp [ShrReachDecl] at hC⟩,
    ShrReachDecl_lft⟩

theorem ShrReachD_wf : ShrReachD.WellFormed := by
  intro T hT
  simp only [DeclCtx.lookup, ShrReachD]
  split
  case isTrue => exact ShrReachDecl_wf
  case isFalse h =>
    exact absurd hT (by simp [DeclCtx.Mem, ShrReachD, h])

def ShrReachFolded : Value := .adt "R" [none] [ShrReachLeaf]

def ShrReachConstructor : Value :=
  .cons "R" 0 [none] [ShrReachLeaf] [ShrReachAtom]

def ShrReachAdtDeriv : SubtypeT ShrReachD ShrReachΔ ShrReachΓ ShrReachFolded ShrReachFolded :=
  .adt rfl rfl rfl
    (fun i hi => by
      have hi0 : i = 0 := by
        simp only [List.length_singleton] at hi
        omega
      subst hi0
      exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩)
    rfl
    (fun j hj => by
      have hj0 : j = 0 := by
        simp only [List.length_singleton] at hj
        omega
      subst hj0
      exact .covariant (.refl rfl))

def ShrReachIntroDeriv : SubtypeT ShrReachD ShrReachΔ ShrReachΓ ShrReachAtom ShrReachLoan :=
  .shrLoanRight rfl rfl (.refl rfl)

theorem ShrReachLftArg (i : Nat) (hi : i < [none].length) :
    LftComp ShrReachΓ ((ShrReachD.lookup "R").lftVariance i)
      [none][i] ([none][i]'(by omega)) := by
  have hi0 : i = 0 := by
    simp only [List.length_singleton] at hi
    omega
  subst hi0
  exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

def ShrReachTyArg (j : Nat) (hj : j < [ShrReachLeaf].length) :
    SubtypeVT ShrReachD ShrReachΔ ShrReachΓ ((ShrReachD.lookup "R").tyVarVariance j)
      [ShrReachLeaf][j] ([ShrReachLeaf][j]'(by omega)) := by
  have hj0 : j = 0 := by
    simp only [List.length_singleton] at hj
    omega
  subst hj0
  exact .covariant (.refl rfl)

theorem ShrReachD_mem : ShrReachD.Mem "R" := by
  simp [DeclCtx.Mem, ShrReachD]

theorem ShrReachFolded_wf : ShrReachFolded.WellFormed ShrReachD ShrReachΔ := by
  rw [ShrReachFolded, Value.WellFormed.adt_iff, ShrReachD_lookup]
  exact ⟨⟨ShrReachD_mem, rfl, rfl⟩, by
    intro τ hτ
    simp only [List.mem_singleton] at hτ
    subst hτ
    simp [ShrReachLeaf]⟩

theorem ShrReachBlockOk :
    AdtBlockOk ShrReachD ShrReachΔ "R" [none] [none]
      [ShrReachLeaf] [ShrReachLeaf] 0 :=
  AdtBlockOk.of_wellFormed ShrReachD_wf ShrReachFolded_wf ShrReachFolded_wf
    (by rw [ShrReachD_lookup]; decide)

theorem ShrReach_fieldTypes :
    ShrReachDecl.fieldTypes 0 [none] [ShrReachLeaf] = [ShrReachLoan] := by
  simp [ShrReachDecl, ShrReachLeaf, ShrReachAtom, ShrReachLoan, TypeDecl.fieldTypes,
    TypeDecl.ctor, Value.substDecl, TypeDecl.lftArg, TypeDecl.tyArg]

def ShrReachConsDeriv :
    SubtypeT ShrReachD ShrReachΔ ShrReachΓ ShrReachConstructor ShrReachFolded :=
  .consAdt (τf := [ShrReachLoan]) 0 rfl rfl ShrReachAdtDeriv
    (by rw [ShrReachD_lookup]; simp [ShrReachDecl])
    (by rw [ShrReachD_lookup]; exact ShrReach_fieldTypes)
    rfl
    (fun k hk => by
      have hk0 : k = 0 := by
        simp only [List.length_singleton] at hk
        omega
      subst hk0
      exact ShrReachIntroDeriv)

def ShrReachEntry :
    GenChain ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachConstructor ShrReachFolded :=
  .cons (.base (.covariant ShrReachConsDeriv))
    (.single (.base (.covariant ShrReachAdtDeriv)))

theorem ShrReachEntry_reachable : ShrReachEntry.Reachable :=
  GenChain.Reachable.entry _ _

theorem ShrReachHead_field_isSome :
    ((Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
      (.covariant ShrReachConsDeriv)).asAdtField? ShrReachD_wf 0).isSome = true :=
  by
    simp only [Gen.asAdtField?, Gen.baseAdtFields?, ShrReachConsDeriv,
      SubtypeVT.adtFields?, SubtypeT.adtFields?, dif_pos,
      Option.isSome_some]

noncomputable def ShrReachHeadFields :=
  ((Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
    (.covariant ShrReachConsDeriv)).asAdtField? ShrReachD_wf 0).get
      ShrReachHead_field_isSome

theorem ShrReachHeadFields_mem :
    ShrReachHeadFields ∈
      (Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
        (.covariant ShrReachConsDeriv)).asAdtField? ShrReachD_wf 0 :=
  Option.get_mem _

theorem ShrReachTail_field_isSome :
    ((Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
      (.covariant ShrReachAdtDeriv)).asAdtField? ShrReachD_wf 0).isSome = true :=
  by
    simp only [Gen.asAdtField?, Gen.baseAdtFields?, ShrReachAdtDeriv,
      SubtypeVT.adtFields?, SubtypeT.adtFields?, Gen.adtBlockFields?,
      dif_pos ShrReachBlockOk, Option.map_some, Option.isSome_some]

noncomputable def ShrReachTailFields :=
  ((Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
    (.covariant ShrReachAdtDeriv)).asAdtField? ShrReachD_wf 0).get
      ShrReachTail_field_isSome

theorem ShrReachTailFields_mem :
    ShrReachTailFields ∈
      (Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
        (.covariant ShrReachAdtDeriv)).asAdtField? ShrReachD_wf 0 :=
  Option.get_mem _

theorem ShrReachEntry_field_isSome :
    (ShrReachEntry.asAdtField? ShrReachD_wf 0).isSome = true := by
  exact DeclPosMutBorrowBlk.consAdt_adt_chain_asAdtField?_isSome
    (T := "R") (n := 0)
    (αs := [none]) (αs' := [none]) (αs'' := [none])
    (τs := [ShrReachLeaf]) (τs' := [ShrReachLeaf]) (τs'' := [ShrReachLeaf])
    (υs := [ShrReachAtom]) (τf := [ShrReachLoan])
    (a := ShrReachConstructor) (b := ShrReachFolded) (c := ShrReachFolded)
    ShrReachD_wf 0 rfl rfl ShrReachAdtDeriv
    (by rw [ShrReachD_lookup]; simp [ShrReachDecl])
    (by rw [ShrReachD_lookup]; exact ShrReach_fieldTypes)
    rfl
    (fun k hk => by
      have hk0 : k = 0 := by
        simp only [List.length_singleton] at hk
        omega
      subst hk0
      exact ShrReachIntroDeriv)
    rfl rfl ShrReachLftArg rfl ShrReachTyArg ShrReachBlockOk

noncomputable def ShrReachFields :
    AdtFieldsChain ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachConstructor ShrReachFolded
      0 ShrReachEntry.npromoAt ShrReachEntry.roots ShrReachEntry.nodes :=
  (ShrReachEntry.asAdtField? ShrReachD_wf 0).get ShrReachEntry_field_isSome

theorem ShrReachFields_mem :
    ShrReachFields ∈ ShrReachEntry.asAdtField? ShrReachD_wf 0 :=
  Option.get_mem _

theorem ShrReachFields_left : ShrReachFields.left = [ShrReachAtom] := by
  rcases ShrReachFields.ha with ⟨hv, _⟩ | ⟨υs, hv, hfs⟩
  case inl =>
    simp [ShrReachConstructor] at hv
  case inr =>
    simp only [ShrReachConstructor] at hv
    injection hv with _ _ _ _ hυs
    rw [hfs, hυs]

theorem ShrReachFields_right : ShrReachFields.right = [ShrReachLoan] := by
  rcases ShrReachFields.hb with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ShrReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ShrReachD_lookup, ShrReach_fieldTypes]
  case inr =>
    simp [ShrReachFolded] at hv

theorem ShrReachFields_left_zero : 0 < ShrReachFields.left.length := by
  rw [ShrReachFields_left]
  simp

theorem ShrReachFields_right_zero : 0 < ShrReachFields.right.length := by
  rw [ShrReachFields_right]
  simp

theorem ShrReachHeadFields_left : ShrReachHeadFields.left = [ShrReachAtom] := by
  rcases ShrReachHeadFields.ha with ⟨hv, _⟩ | ⟨υs, hv, hfs⟩
  case inl => simp [ShrReachConstructor] at hv
  case inr =>
    simp only [ShrReachConstructor] at hv
    injection hv with _ _ _ _ hυs
    rw [hfs, hυs]

theorem ShrReachHeadFields_right : ShrReachHeadFields.right = [ShrReachLoan] := by
  rcases ShrReachHeadFields.hb with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ShrReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ShrReachD_lookup, ShrReach_fieldTypes]
  case inr => simp [ShrReachFolded] at hv

theorem ShrReachTailFields_left : ShrReachTailFields.left = [ShrReachLoan] := by
  rcases ShrReachTailFields.ha with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ShrReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ShrReachD_lookup, ShrReach_fieldTypes]
  case inr => simp [ShrReachFolded] at hv

theorem ShrReachTailFields_right : ShrReachTailFields.right = [ShrReachLoan] := by
  rcases ShrReachTailFields.hb with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ShrReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ShrReachD_lookup, ShrReach_fieldTypes]
  case inr => simp [ShrReachFolded] at hv

theorem ShrReachHeadFields_left_zero : 0 < ShrReachHeadFields.left.length := by
  rw [ShrReachHeadFields_left]
  simp

theorem ShrReachHeadFields_right_zero : 0 < ShrReachHeadFields.right.length := by
  rw [ShrReachHeadFields_right]
  simp

theorem ShrReachTailFields_left_zero : 0 < ShrReachTailFields.left.length := by
  rw [ShrReachTailFields_left]
  simp

theorem ShrReachTailFields_right_zero : 0 < ShrReachTailFields.right.length := by
  rw [ShrReachTailFields_right]
  simp

theorem ShrReachHeadFields_left_get :
    ShrReachHeadFields.left[0]'ShrReachHeadFields_left_zero = ShrReachAtom := by
  simp [ShrReachHeadFields_left]

theorem ShrReachHeadFields_right_get :
    ShrReachHeadFields.right[0]'ShrReachHeadFields_right_zero = ShrReachLoan := by
  simp [ShrReachHeadFields_right]

theorem ShrReachTailFields_left_get :
    ShrReachTailFields.left[0]'ShrReachTailFields_left_zero = ShrReachLoan := by
  simp [ShrReachTailFields_left]

theorem ShrReachTailFields_right_get :
    ShrReachTailFields.right[0]'ShrReachTailFields_right_zero = ShrReachLoan := by
  simp [ShrReachTailFields_right]

noncomputable def ShrReachHeadElem :
    Gen ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachAtom ShrReachLoan :=
  (Gen.castParts ShrReachHeadFields_left_get ShrReachHeadFields_right_get
    (ShrReachHeadFields.fs 0 ShrReachHeadFields_left_zero
      ShrReachHeadFields_right_zero)).1

theorem isShrLoanRightBase_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    Gen.IsShrLoanRightBase (Gen.castParts hx hy g).1 ↔
      Gen.IsShrLoanRightBase g := by
  subst hx
  subst hy
  rfl

theorem ShrReach_head_field_intro
    (w : AdtFieldsG ShrReachD ShrReachΔ ShrReachΓ .covariant
      ShrReachConstructor ShrReachFolded 0
      (Gen.base (.covariant ShrReachConsDeriv)).npromoAt
      (Gen.base (.covariant ShrReachConsDeriv)).roots
      (Gen.base (.covariant ShrReachConsDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
        (.covariant ShrReachConsDeriv)).asAdtField? ShrReachD_wf 0)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    Gen.IsShrLoanRightBase (w.fs k hk hk') := by
  rw [Option.mem_def] at hw
  simp only [Gen.asAdtField?, Gen.baseAdtFields?,
    ShrReachConsDeriv, SubtypeVT.adtFields?, SubtypeT.adtFields?,
    dif_pos, Option.some.injEq] at hw
  subst w
  have hk0 : k = 0 := by
    simp only [List.length_singleton] at hk
    omega
  subst hk0
  exact trivial

theorem ShrReachHeadElem_intro : Gen.IsShrLoanRightBase ShrReachHeadElem := by
  unfold ShrReachHeadElem
  rw [isShrLoanRightBase_castParts]
  exact ShrReach_head_field_intro ShrReachHeadFields ShrReachHeadFields_mem 0
    ShrReachHeadFields_left_zero ShrReachHeadFields_right_zero

theorem isShrLoanRightBase_inv {p : Variance} {a b : Value}
    {g : Gen D Δ Γ p a b} (hg : Gen.IsShrLoanRightBase g) :
    ∃ (τ τ' : Value) (α : Option Lifetime) (hv : a = τ)
      (hv' : b = .shrLoan α τ') (hin : SubtypeT D Δ Γ τ τ'),
      HEq g (Gen.base (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant)
        (.covariant (SubtypeT.shrLoanRight hv hv' hin))) := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | base h =>
    cases h with
    | contravariant _ => exact absurd hg id
    | invariant _ _ => exact absurd hg id
    | covariant h₀ =>
      cases h₀ with
      | shrLoanRight hv hv' hin =>
          exact ⟨_, _, _, hv, hv', hin, HEq.rfl⟩
      | refl _ => exact absurd hg id
      | mutBorrow _ _ _ _ _ => exact absurd hg id
      | shrBorrow _ _ _ _ => exact absurd hg id
      | mutLoan _ _ _ _ => exact absurd hg id
      | shrLoan _ _ _ _ => exact absurd hg id
      | box _ _ _ => exact absurd hg id
      | tuple _ _ _ _ => exact absurd hg id
      | bot _ _ _ _ => exact absurd hg id
      | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg id
      | shrBorrowDeadRight _ _ _ _ => exact absurd hg id
      | mutLoanDeadLeft _ _ _ _ => exact absurd hg id
      | shrLoanDeadLeft _ _ _ _ => exact absurd hg id
      | mutLoanRight _ _ _ _ => exact absurd hg id
      | mutLoanSame _ _ _ => exact absurd hg id
      | adt _ _ _ _ _ _ => exact absurd hg id
      | cons _ _ _ _ _ => exact absurd hg id
      | consAdt _ _ _ _ _ _ _ _ => exact absurd hg id
      | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg id

theorem isShrLoanRightBase_inv_cov {a b : Value}
    {g : Gen D Δ Γ .covariant a b} (hg : Gen.IsShrLoanRightBase g) :
    ∃ (τ τ' : Value) (α : Option Lifetime) (hv : a = τ)
      (hv' : b = .shrLoan α τ') (hin : SubtypeT D Δ Γ τ τ'),
      g = Gen.base (.covariant (SubtypeT.shrLoanRight hv hv' hin)) := by
  obtain ⟨τ, τ', α, hv, hv', hin, h⟩ := isShrLoanRightBase_inv hg
  exact ⟨τ, τ', α, hv, hv', hin, eq_of_heq h⟩

theorem asShrLoanRightLast_isSome_of_isShrLoanRightBase
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b)
    (hg : Gen.IsShrLoanRightBase g) :
    g.asShrLoanRightLast?.isSome = true := by
  cases g with
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hg id
  | flip _ => exact absurd hg id
  | both _ _ => exact absurd hg id
  | base h =>
    cases h with
    | contravariant _ => exact absurd hg id
    | invariant _ _ => exact absurd hg id
    | covariant h₀ =>
      cases h₀ with
      | shrLoanRight hv hv' hin =>
          exact Gen.asShrLoanRightLast?_isSome_shrLoanRight hv hv' hin
      | refl _ => exact absurd hg id
      | mutBorrow _ _ _ _ _ => exact absurd hg id
      | shrBorrow _ _ _ _ => exact absurd hg id
      | mutLoan _ _ _ _ => exact absurd hg id
      | shrLoan _ _ _ _ => exact absurd hg id
      | box _ _ _ => exact absurd hg id
      | tuple _ _ _ _ => exact absurd hg id
      | bot _ _ _ _ => exact absurd hg id
      | mutBorrowDeadRight _ _ _ _ _ => exact absurd hg id
      | shrBorrowDeadRight _ _ _ _ => exact absurd hg id
      | mutLoanDeadLeft _ _ _ _ => exact absurd hg id
      | shrLoanDeadLeft _ _ _ _ => exact absurd hg id
      | mutLoanRight _ _ _ _ => exact absurd hg id
      | mutLoanSame _ _ _ => exact absurd hg id
      | adt _ _ _ _ _ _ => exact absurd hg id
      | cons _ _ _ _ _ => exact absurd hg id
      | consAdt _ _ _ _ _ _ _ _ => exact absurd hg id
      | adtStruct _ _ _ _ _ _ _ _ => exact absurd hg id

theorem ShrReach_head_field_nodes
    (w : AdtFieldsG ShrReachD ShrReachΔ ShrReachΓ .covariant
      ShrReachConstructor ShrReachFolded 0
      (Gen.base (.covariant ShrReachConsDeriv)).npromoAt
      (Gen.base (.covariant ShrReachConsDeriv)).roots
      (Gen.base (.covariant ShrReachConsDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
        (.covariant ShrReachConsDeriv)).asAdtField? ShrReachD_wf 0)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    (w.fs k hk hk').nodes = [] := by
  rw [Option.mem_def] at hw
  simp only [Gen.asAdtField?, Gen.baseAdtFields?, ShrReachConsDeriv,
    SubtypeVT.adtFields?, SubtypeT.adtFields?, dif_pos,
    Option.some.injEq] at hw
  subst w
  have hk0 : k = 0 := by
    simp only [List.length_singleton] at hk
    omega
  subst hk0
  simp [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, ShrReachIntroDeriv,
    SubtypeT.skel, DerivSkel.nodes, SubTag.isUnfold]

theorem ShrReachHeadElem_nodes : ShrReachHeadElem.nodes = [] := by
  unfold ShrReachHeadElem
  rw [Gen.castParts_nodes]
  exact ShrReach_head_field_nodes ShrReachHeadFields ShrReachHeadFields_mem 0
    ShrReachHeadFields_left_zero ShrReachHeadFields_right_zero

noncomputable def ShrReachBornBlock :
    Gen ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachLoan ShrReachLoan :=
  (Gen.castParts ShrReachTailFields_left_get ShrReachTailFields_right_get
    (ShrReachTailFields.fs 0 ShrReachTailFields_left_zero
      ShrReachTailFields_right_zero)).1

theorem ShrReachAdt_adtFields_none :
    (SubtypeVT.covariant ShrReachAdtDeriv).adtFields? = none := by
  rfl

theorem ShrReach_baseAdtFields_eq :
    Gen.baseAdtFields? 0 (SubtypeVT.covariant ShrReachAdtDeriv) =
      (Gen.adtBlockFields? 0 (SubtypeVT.covariant ShrReachAdtDeriv)).map (·.1) := by
  unfold Gen.baseAdtFields?
  split
  case h_1 => rfl
  case h_2 w hw =>
    rw [ShrReachAdt_adtFields_none] at hw
    exact absurd hw (by simp)

noncomputable def shrFirstFieldMass
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} {ctor n : Nat} {rs : List (Root D Δ)}
    {ns : List DerivSkel}
    (w : AdtFieldsG D Δ Γ p a b ctor n rs ns) : Nat :=
  if hl : 0 < w.left.length then
    if hr : 0 < w.right.length then
      (w.fs 0 hl hr).mass
    else 0
  else 0

noncomputable def shrFirstFieldDecl
      {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
      {a b : Value} {ctor n : Nat} {rs : List (Root D Δ)}
      {ns : List DerivSkel}
      (w : AdtFieldsG D Δ Γ p a b ctor n rs ns) : Nat :=
    if hl : 0 < w.left.length then
      if hr : 0 < w.right.length then
        (w.fs 0 hl hr).declSize
      else 0
    else 0

theorem ShrReach_field_firstMass
    (w : AdtFieldsG ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachFolded ShrReachFolded
      0 (Gen.base (.covariant ShrReachAdtDeriv)).npromoAt
      (Gen.base (.covariant ShrReachAdtDeriv)).roots
      (Gen.base (.covariant ShrReachAdtDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
        (.covariant ShrReachAdtDeriv)).asAdtField? ShrReachD_wf 0) :
    3 ≤ shrFirstFieldMass w := by
  simp only [Option.mem_def, Gen.asAdtField?, ShrReach_baseAdtFields_eq] at hw
  unfold Gen.adtBlockFields? at hw
  simp only [ShrReachAdtDeriv] at hw
  split at hw
  case isTrue hb =>
    simp only [Option.map_some, Option.some.injEq] at hw
    subst w
    simp [shrFirstFieldMass, Gen.adtBlockField, Gen.fieldBlock, Gen.castParts,
      Gen.mass, ShrReachAdtDeriv, ShrReachD_lookup, ShrReachDecl,
      ShrReachLeaf, Value.declOccW, sumUpTo, TypeDecl.fieldTypes,
      TypeDecl.ctor, TypeDecl.premisesByName, TypeDecl.tyVarName,
      TypeDecl.tyVarVariance, TypeDecl.tyArg, Value.substDecl,
      Values.declOccW]
    exact shrThree_le_subtypeVT_sizes _ _ _
  case isFalse hb =>
    simp only [Option.map_none] at hw
    cases hw

theorem ShrReachTailFields_firstMass :
    3 ≤ shrFirstFieldMass ShrReachTailFields :=
  ShrReach_field_firstMass ShrReachTailFields ShrReachTailFields_mem

theorem ShrReach_field_firstDecl
    (w : AdtFieldsG ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachFolded ShrReachFolded
      0 (Gen.base (.covariant ShrReachAdtDeriv)).npromoAt
      (Gen.base (.covariant ShrReachAdtDeriv)).roots
      (Gen.base (.covariant ShrReachAdtDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
        (.covariant ShrReachAdtDeriv)).asAdtField? ShrReachD_wf 0) :
    shrFirstFieldDecl w = ShrReachBlockDeclSize := by
  simp only [Option.mem_def, Gen.asAdtField?, ShrReach_baseAdtFields_eq] at hw
  unfold Gen.adtBlockFields? at hw
  simp only [ShrReachAdtDeriv] at hw
  split at hw
  case isTrue hb =>
    simp only [Option.map_some, Option.some.injEq] at hw
    subst w
    simp [shrFirstFieldDecl, Gen.adtBlockField, Gen.fieldBlock, Gen.castParts,
      Gen.declSize, ShrReachAdtDeriv, ShrReachD_lookup, ShrReachDecl,
      ShrReachBlockDeclSize, ShrReachLeaf, TypeDecl.fieldTypes,
      TypeDecl.ctor]
  case isFalse hb =>
    simp only [Option.map_none] at hw
    cases hw

theorem ShrReachTailFields_firstDecl :
    shrFirstFieldDecl ShrReachTailFields = ShrReachBlockDeclSize :=
  ShrReach_field_firstDecl ShrReachTailFields ShrReachTailFields_mem

theorem ShrReachBornBlock_mass : 3 ≤ ShrReachBornBlock.mass := by
  have heq : ShrReachBornBlock.mass = shrFirstFieldMass ShrReachTailFields := by
    unfold shrFirstFieldMass ShrReachBornBlock
    rw [dif_pos ShrReachTailFields_left_zero, dif_pos ShrReachTailFields_right_zero]
    exact
      (Gen.castParts ShrReachTailFields_left_get ShrReachTailFields_right_get
        (ShrReachTailFields.fs 0 ShrReachTailFields_left_zero
          ShrReachTailFields_right_zero)).2.2.2.1
  rw [heq]
  exact ShrReachTailFields_firstMass

theorem ShrReachBornBlock_decl :
    ShrReachBornBlock.declSize = ShrReachBlockDeclSize := by
  have heq :
      ShrReachBornBlock.declSize = shrFirstFieldDecl ShrReachTailFields := by
    unfold shrFirstFieldDecl ShrReachBornBlock
    rw [dif_pos ShrReachTailFields_left_zero, dif_pos ShrReachTailFields_right_zero]
    exact
      (Gen.castParts ShrReachTailFields_left_get ShrReachTailFields_right_get
        (ShrReachTailFields.fs 0 ShrReachTailFields_left_zero
          ShrReachTailFields_right_zero)).2.2.1
  rw [heq]
  exact ShrReachTailFields_firstDecl

theorem shrIsBlock_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    Gen.IsBlock (Gen.castParts hx hy g).1 ↔ Gen.IsBlock g := by
  subst hx
  subst hy
  rfl

theorem ShrReach_field_isBlock
    (w : AdtFieldsG ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachFolded ShrReachFolded
      0 (Gen.base (.covariant ShrReachAdtDeriv)).npromoAt
      (Gen.base (.covariant ShrReachAdtDeriv)).roots
      (Gen.base (.covariant ShrReachAdtDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
        (.covariant ShrReachAdtDeriv)).asAdtField? ShrReachD_wf 0)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    Gen.IsBlock (w.fs k hk hk') := by
  simp only [Option.mem_def, Gen.asAdtField?, ShrReach_baseAdtFields_eq] at hw
  unfold Gen.adtBlockFields? at hw
  simp only [ShrReachAdtDeriv] at hw
  split at hw
  case isTrue hb =>
    simp only [Option.map_some, Option.some.injEq] at hw
    subst w
    have hlen :
        ((ShrReachD.lookup "R").fieldTypes 0 [none] [ShrReachLeaf]).length = 1 := by
      rw [ShrReachD_lookup, ShrReach_fieldTypes]
      rfl
    change k <
      ((ShrReachD.lookup "R").fieldTypes 0 [none] [ShrReachLeaf]).length at hk
    have hk0 : k = 0 := by
      omega
    subst hk0
    exact trivial
  case isFalse hb =>
    simp only [Option.map_none] at hw
    cases hw

theorem ShrReachBornBlock_isBlock : Gen.IsBlock ShrReachBornBlock := by
  unfold ShrReachBornBlock
  rw [shrIsBlock_castParts]
  exact ShrReach_field_isBlock ShrReachTailFields ShrReachTailFields_mem 0
    ShrReachTailFields_left_zero ShrReachTailFields_right_zero

noncomputable def ShrReachCombinedFields :
    AdtFieldsChain ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachConstructor ShrReachFolded
      0 ShrReachEntry.npromoAt ShrReachEntry.roots ShrReachEntry.nodes := by
  let w := ShrReachHeadFields
  let v := ShrReachTailFields
  have hall := w.hb.eq v.ha rfl
  have hmid : w.right = v.left := hall.2.2.2
  have hwl := w.hlen
  have hvl := v.hlen
  refine
    { T := w.T
      αs := w.αs
      τs := w.τs
      αs' := v.αs'
      τs' := v.τs'
      left := w.left
      right := v.right
      ha := w.ha
      hb := by rw [hall.1]; exact v.hb
      hlen := by rw [hwl, hmid, hvl]
      fs := fun k hk hk' =>
        .cons (w.fs k hk (by omega))
          (GenChain.castEnds (by simp only [hmid]) rfl
            (.single (v.fs k (by rw [← hmid]; omega) hk'))).1
      hnpromo := ?_
      hroots := ?_
      hnodes := ?_ }
  · intro k hk hk'
    have h₁ := w.hnpromo k hk (by omega)
    have h₂ := v.hnpromo k (by rw [← hmid]; omega) hk'
    have h₃ :=
      (GenChain.castEnds (x' := w.right[k]'(by omega))
        (by simp only [hmid]) rfl
        (.single (v.fs k (by rw [← hmid]; omega) hk'))).2.1
    simp only [ShrReachEntry, GenChain.npromoAt] at h₃ ⊢
    omega
  · intro k hk hk' x hx
    have h₃ :=
      (GenChain.castEnds (x' := w.right[k]'(by omega))
        (by simp only [hmid]) rfl
        (.single (v.fs k (by rw [← hmid]; omega) hk'))).2.2.2.2
    simp only [GenChain.roots, List.mem_append] at hx
    simp only [ShrReachEntry, GenChain.roots]
    rcases hx with hx | hx
    case inl =>
      exact (w.hroots k hk (by omega) x hx).mono
        (List.subset_append_left _ _)
    case inr =>
      rw [h₃] at hx
      exact (v.hroots k (by rw [← hmid]; omega) hk' x hx).mono
        (List.subset_append_right _ _)
  · intro k hk hk'
    simp only [ShrReachEntry, GenChain.nodes]
    rw [GenChain.castEnds_nodes]
    exact append_sublist_append (w.hnodes k hk (by omega))
      (v.hnodes k (by rw [← hmid]; omega) hk')

theorem ShrReachCombinedFields_mem :
    ShrReachCombinedFields ∈ ShrReachEntry.asAdtField? ShrReachD_wf 0 := by
  have hh := Option.mem_def.mp ShrReachHeadFields_mem
  have ht := Option.mem_def.mp ShrReachTailFields_mem
  simp only [ShrReachEntry, GenChain.asAdtField?, hh, ht]
  rfl

theorem ShrReachCombinedFields_left :
    ShrReachCombinedFields.left = [ShrReachAtom] := by
  exact ShrReachHeadFields_left

theorem ShrReachCombinedFields_right :
    ShrReachCombinedFields.right = [ShrReachLoan] := by
  exact ShrReachTailFields_right

theorem ShrReachCombinedFields_left_zero :
    0 < ShrReachCombinedFields.left.length := by
  rw [ShrReachCombinedFields_left]
  simp

theorem ShrReachCombinedFields_right_zero :
    0 < ShrReachCombinedFields.right.length := by
  rw [ShrReachCombinedFields_right]
  simp

theorem ShrReachCombinedFields_left_get :
    ShrReachCombinedFields.left[0]'ShrReachCombinedFields_left_zero = ShrReachAtom := by
  simp [ShrReachCombinedFields_left]

theorem ShrReachCombinedFields_right_get :
    ShrReachCombinedFields.right[0]'ShrReachCombinedFields_right_zero = ShrReachLoan := by
  simp [ShrReachCombinedFields_right]

noncomputable def ShrReachSimpleParent :
    GenChain ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachAtom ShrReachLoan :=
  .cons ShrReachHeadElem (.single ShrReachBornBlock)

theorem ShrReachFields_left_get :
    ShrReachFields.left[0]'ShrReachFields_left_zero = ShrReachAtom := by
  simp [ShrReachFields_left]

theorem ShrReachFields_right_get :
    ShrReachFields.right[0]'ShrReachFields_right_zero = ShrReachLoan := by
  simp [ShrReachFields_right]

theorem shrReachable_castEnds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) (hr : c.Reachable) :
    (GenChain.castEnds hx hy c).1.Reachable := by
  subst hx
  subst hy
  exact hr

@[simp] theorem shrCastEnds_npromoAt_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.npromoAt = c.npromoAt :=
  (GenChain.castEnds hx hy c).2.1

@[simp] theorem shrCastEnds_decl_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.decl = c.decl :=
  (GenChain.castEnds hx hy c).2.2.1

@[simp] theorem shrCastEnds_mass_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.mass = c.mass :=
  (GenChain.castEnds hx hy c).2.2.2.1

@[simp] theorem shrCastParts_npromoAt_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.npromoAt = g.npromoAt :=
  (Gen.castParts hx hy g).2.1

@[simp] theorem shrCastParts_declSize_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.declSize = g.declSize :=
  (Gen.castParts hx hy g).2.2.1

@[simp] theorem shrCastParts_mass_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.mass = g.mass :=
  (Gen.castParts hx hy g).2.2.2.1

@[simp] theorem shrUses_castParts_iff
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (S : GenKinds) :
    (Gen.castParts hx hy g).1.Uses S ↔ g.Uses S := by
  subst hx
  subst hy
  rfl

@[simp] theorem shrAllUses_castEnds_iff
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) (S : GenKinds) :
    (GenChain.castEnds hx hy c).1.AllUses S ↔ c.AllUses S := by
  subst hx
  subst hy
  rfl

noncomputable def ShrReachParent :
    GenChain ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachAtom ShrReachLoan :=
  (GenChain.castEnds ShrReachCombinedFields_left_get ShrReachCombinedFields_right_get
    (ShrReachCombinedFields.fs 0 ShrReachCombinedFields_left_zero
      ShrReachCombinedFields_right_zero)).1

theorem ShrReachParent_reachable : ShrReachParent.Reachable := by
  apply shrReachable_castEnds
  exact GenChain.Reachable.adtField ShrReachEntry ShrReachEntry_reachable ShrReachD_wf 0
    ShrReachCombinedFields ShrReachCombinedFields_mem 0 ShrReachCombinedFields_left_zero
      ShrReachCombinedFields_right_zero

theorem ShrReachParent_measure_eq_simple :
    ShrReachParent.measure = ShrReachSimpleParent.measure := by
  simp [ShrReachParent, ShrReachSimpleParent, ShrReachCombinedFields, ShrReachHeadElem,
    ShrReachBornBlock, GenChain.measure, GenChain.decl, GenChain.mass,
    GenChain.npromoAt]

theorem ShrReachParent_allUses_iff (S : GenKinds) :
    ShrReachParent.AllUses S ↔ ShrReachSimpleParent.AllUses S := by
  simp [ShrReachParent, ShrReachSimpleParent, ShrReachCombinedFields, ShrReachHeadElem,
    ShrReachBornBlock, GenChain.AllUses]

def ShrReachσVar : Value :=
  .shrLoan (some ⟨"a"⟩) (.tuple [.var "X", .var "X", .var "X"])

theorem ShrReachσVar_subst :
    ShrReachσVar.substDecl ShrReachDecl [none] [ShrReachLeaf] = ShrReachLoan := by
  simp [ShrReachσVar, ShrReachDecl, ShrReachLeaf, ShrReachAtom, ShrReachLoan,
    Value.substDecl, TypeDecl.lftArg, TypeDecl.tyArg]

theorem ShrReachσVar_wfv :
    WfVariance ShrReachD false .covariant ShrReachDecl ShrReachσVar := by
  have hcontent :
      WfVariance ShrReachD false .covariant ShrReachDecl
        (.tuple [.var "X", .var "X", .var "X"]) := by
    refine WfVariance.tuple rfl ?_
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi' with rfl | rfl | rfl
    case inl =>
      exact WfVariance.var (i := 0) (by simp [ShrReachDecl]) rfl
        rfl (by simp [ShrReachDecl, LE.le, Variance.Le])
    case inr.inl =>
      exact WfVariance.var (i := 0) (by simp [ShrReachDecl]) rfl
        rfl (by simp [ShrReachDecl, LE.le, Variance.Le])
    case inr.inr =>
      exact WfVariance.var (i := 0) (by simp [ShrReachDecl]) rfl
        rfl (by simp [ShrReachDecl, LE.le, Variance.Le])
  exact WfVariance.shrLoanRegular (i := 0) (by simp [ShrReachDecl]) rfl rfl
    (by simp [ShrReachDecl, LE.le, Variance.Le]) hcontent

noncomputable def ShrReachVarBlock :
    Gen ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachLoan ShrReachLoan :=
  ShrReachσVar_subst ▸
    Gen.subst (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ) (p := .covariant)
      ShrReachDecl ShrReachσVar [none] [none] [ShrReachLeaf] [ShrReachLeaf]
      ShrReachσVar_wfv
      (by
        simp [ShrReachσVar, ShrReachDecl, ShrReachD, TypeDecl.boundTyVarCtx,
          TypeDecl.boundTypeVars])
      (by
        simp [ShrReachσVar, ShrReachD, ShrReachDecl, Value.ArityOk,
          Values.ArityOk])
      (by
        intro l hl
        have hl0 : l = 0 := by
          simp only [ShrReachDecl, List.length_singleton] at hl
          omega
        subst hl0
        exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩)
      (fun j hj => by
        have hj0 : j = 0 := by
          simp only [ShrReachDecl, List.length_singleton] at hj
          omega
        subst hj0
        simpa [ShrReachDecl, TypeDecl.tyArg] using
          (@SharedSubtypeV.refl_self ShrReachD ShrReachΔ ShrReachΓ
            .covariant ShrReachLeaf))
      ⟨ShrReachD_wf, rfl, rfl,
        (by intro v hv; simp only [List.mem_singleton] at hv; subst hv; simp [ShrReachLeaf]),
        (by intro v hv; simp only [List.mem_singleton] at hv; subst hv; simp [ShrReachLeaf]),
        rfl⟩
      (fun i hi => by
        have hi0 : i = 0 := by
          simp only [ShrReachDecl, List.length_singleton] at hi
          omega
        subst hi0
        simpa [ShrReachDecl, TypeDecl.tyArg, TypeDecl.tyVarName,
          TypeDecl.tyVarVariance] using
          (SubtypeVT.covariant
            (SubtypeT.refl (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ)
              (v₀ := ShrReachLeaf) (τ := ShrReachLeaf) rfl)))

def ShrReachσConcrete : Value :=
  .shrLoan (some ⟨"a"⟩) ShrReachAtom

def ShrReachSmallDecl : TypeDecl where
  lifetimes := [⟨⟨"a"⟩, .contravariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

theorem ShrReachσConcrete_subst :
    ShrReachσConcrete.substDecl ShrReachSmallDecl [] [] = ShrReachLoan := by
  simp [ShrReachσConcrete, ShrReachAtom, ShrReachLeaf, ShrReachLoan, Value.substDecl,
    TypeDecl.lftArg, ShrReachSmallDecl]

theorem ShrReachσConcrete_wfv :
    WfVariance ShrReachD false .covariant ShrReachSmallDecl ShrReachσConcrete := by
  have hcontent :
      WfVariance ShrReachD false .covariant ShrReachSmallDecl ShrReachAtom := by
    refine WfVariance.tuple rfl ?_
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi' with rfl | rfl | rfl
    case inl => exact WfVariance.lit rfl
    case inr.inl => exact WfVariance.lit rfl
    case inr.inr => exact WfVariance.lit rfl
  exact WfVariance.shrLoanRegular (i := 0) (by simp [ShrReachSmallDecl]) rfl rfl rfl
    hcontent

noncomputable def ShrReachConcreteBlockRaw :
    Gen ShrReachD ShrReachΔ ShrReachΓ .covariant
      (ShrReachσConcrete.substDecl ShrReachSmallDecl [] [])
      (ShrReachσConcrete.substDecl ShrReachSmallDecl [] []) :=
  Gen.subst (D := ShrReachD) (Δ := ShrReachΔ) (Γ := ShrReachΓ) (p := .covariant)
      ShrReachSmallDecl ShrReachσConcrete [] [] [] []
      ShrReachσConcrete_wfv
      (by simp [ShrReachσConcrete, ShrReachAtom, ShrReachLeaf])
      (by
        simp [ShrReachσConcrete, ShrReachAtom, ShrReachLeaf, Value.ArityOk,
          Values.ArityOk])
      (by
        intro l hl
        have hl0 : l = 0 := by
          simp only [ShrReachSmallDecl, List.length_cons, List.length_nil] at hl
          omega
        subst hl0
        exact LftLe.refl rfl)
      (by intro j hj; simp [ShrReachSmallDecl] at hj)
      ⟨ShrReachD_wf, rfl, rfl, by simp, by simp, rfl⟩
      (by intro i hi; simp [ShrReachSmallDecl] at hi)

noncomputable def ShrReachConcreteBlock :
    Gen ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachLoan ShrReachLoan :=
  (Gen.castParts ShrReachσConcrete_subst ShrReachσConcrete_subst
    ShrReachConcreteBlockRaw).1

theorem ShrReachConcreteBlock_decl :
    ShrReachConcreteBlock.declSize < ShrReachBlockDeclSize := by
  rw [show ShrReachConcreteBlock.declSize = ShrReachConcreteBlockRaw.declSize from
    shrCastParts_declSize_eq _ _ _]
  simp [ShrReachConcreteBlockRaw, ShrReachBlockDeclSize, ShrReachσConcrete, ShrReachAtom,
    ShrReachLeaf, ShrReachSmallDecl, Gen.declSize]
  have hx : 1 < sizeOf "X" := by decide
  omega

theorem ShrReachConcreteBlock_npromo :
    ShrReachConcreteBlock.npromoAt = 0 := by
  rw [show ShrReachConcreteBlock.npromoAt = ShrReachConcreteBlockRaw.npromoAt from
    shrCastParts_npromoAt_eq _ _ _]
  simp [ShrReachConcreteBlockRaw, Gen.npromoAt, ShrReachSmallDecl, sumUpTo]

theorem shrHandOut_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.handOut? = none) :
    (Gen.castParts hx hy g).1.handOut? = none := by
  subst hx
  subst hy
  exact h

theorem shrIsRefl_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.isRefl? = none) :
    (Gen.castParts hx hy g).1.isRefl? = none := by
  subst hx
  subst hy
  exact h

theorem shrPushFlip_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.pushFlip? = none) :
    (Gen.castParts hx hy g).1.pushFlip? = none := by
  subst hx
  subst hy
  exact h

theorem ShrReachHeadElem_handOut : ShrReachHeadElem.handOut? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    isShrLoanRightBase_inv_cov ShrReachHeadElem_intro
  rw [hg]
  rfl

theorem ShrReachHeadElem_noRefl : ShrReachHeadElem.isRefl? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    isShrLoanRightBase_inv_cov ShrReachHeadElem_intro
  rw [hg]
  rfl

theorem ShrReachHeadElem_noFlip : ShrReachHeadElem.pushFlip? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    isShrLoanRightBase_inv_cov ShrReachHeadElem_intro
  rw [hg]
  rfl

theorem ShrReachConcreteBlock_handOut : ShrReachConcreteBlock.handOut? = none := by
  apply shrHandOut_eq_none_of_castParts
  rfl

theorem ShrReachConcreteBlock_noRefl : ShrReachConcreteBlock.isRefl? = none := by
  apply shrIsRefl_eq_none_of_castParts
  rfl

theorem ShrReachConcreteBlock_noFlip : ShrReachConcreteBlock.pushFlip? = none := by
  apply shrPushFlip_eq_none_of_castParts
  rfl

theorem ShrReachConcreteBlock_nodes : ShrReachConcreteBlock.nodes = [] := by
  unfold ShrReachConcreteBlock
  rw [Gen.castParts_nodes]
  rfl

theorem ShrReachConcreteBlock_isBlock : Gen.IsBlock ShrReachConcreteBlock := by
  unfold ShrReachConcreteBlock
  rw [shrIsBlock_castParts]
  exact trivial

theorem shrAsForgetGate_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asForgetGate? = none) :
    (Gen.castParts hx hy g).1.asForgetGate? = none := by
  subst hx
  subst hy
  exact h

theorem shrAsShrBorrowF_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asShrBorrowF? = none) :
    (Gen.castParts hx hy g).1.asShrBorrowF? = none := by
  subst hx
  subst hy
  exact h

theorem shrAsMutBorrowBlkFF_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutBorrowBlkFF? = none) :
    (Gen.castParts hx hy g).1.asMutBorrowBlkFF? = none := by
  subst hx
  subst hy
  exact h

theorem ShrReachConcreteBlock_forgetGate :
    ShrReachConcreteBlock.asForgetGate? = none := by
  unfold ShrReachConcreteBlock
  apply shrAsForgetGate_eq_none_of_castParts
  rfl

theorem ShrReachConcreteBlock_noShrBorrow :
    ShrReachConcreteBlock.asShrBorrowF? = none := by
  unfold ShrReachConcreteBlock
  apply shrAsShrBorrowF_eq_none_of_castParts
  rfl

theorem ShrReachConcreteBlock_noMutBorrow :
    ShrReachConcreteBlock.asMutBorrowBlkFF? = none := by
  unfold ShrReachConcreteBlock
  apply shrAsMutBorrowBlkFF_eq_none_of_castParts
  rfl

def ShrReachCmpDeriv :
    SubtypeT ShrReachD ShrReachΔ ShrReachΓ ShrReachLoan ShrReachLoan :=
  .shrLoan rfl rfl (LftLe.refl rfl) (.refl rfl)

noncomputable def ShrReachInteriorChain :
    GenChain ShrReachD ShrReachΔ ShrReachΓ .covariant ShrReachAtom ShrReachLoan :=
  .cons ShrReachHeadElem
    (.cons ShrReachConcreteBlock
      (.single (.base (.covariant ShrReachCmpDeriv))))

theorem ShrReachInterior_mle_parent :
    MLe ShrReachInteriorChain.measure ShrReachParent.measure := by
  rw [ShrReachParent_measure_eq_simple]
  have hdecl := ShrReachConcreteBlock_decl
  simp only [MLe, ShrReachInteriorChain, ShrReachSimpleParent, GenChain.measure,
    GenChain.npromoAt, GenChain.decl, GenChain.mass]
  rw [ShrReachConcreteBlock_npromo, ShrReachBornBlock_decl]
  have hcmp :
      (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)).npromoAt = 0 := rfl
  rw [hcmp]
  have hcmpDecl :
      (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)).declSize = 0 := rfl
  rw [hcmpDecl]
  refine ⟨by omega, Or.inl ?_⟩
  omega

theorem ShrReachInterior_normal : ShrReachInteriorChain.Normal :=
  ⟨ShrReachHeadElem_handOut, ShrReachConcreteBlock_handOut, rfl⟩

theorem ShrReachInterior_noRefl : ShrReachInteriorChain.NoRefl :=
  ⟨ShrReachHeadElem_noRefl, ShrReachConcreteBlock_noRefl, rfl⟩

theorem ShrReachInterior_flipFree : ShrReachInteriorChain.FlipFree :=
  ⟨ShrReachHeadElem_noFlip, ShrReachConcreteBlock_noFlip, rfl⟩

theorem ShrReachCmp_nodes :
    (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)).nodes = [] := by
  simp [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, ShrReachCmpDeriv,
    SubtypeT.skel, DerivSkel.nodes, SubTag.isUnfold]

theorem ShrReachInterior_nodes : ShrReachInteriorChain.nodes = [] := by
  simp [ShrReachInteriorChain, GenChain.nodes, ShrReachHeadElem_nodes,
    ShrReachConcreteBlock_nodes, ShrReachCmp_nodes]

theorem ShrReachInterior_roots_covered :
    ∀ s ∈ ShrReachInteriorChain.roots, Roots.Covers ShrReachParent.roots s := by
  intro s hs
  apply Roots.Covers.of_npromo_zero
  have hle := Roots.npromo_le_of_mem hs
  rw [GenChain.npromo_roots, ShrReachInterior_nodes] at hle
  simp only [List.length_nil] at hle
  omega

theorem ShrReachInterior_nodes_subperm :
    ShrReachInteriorChain.nodes.Subperm ShrReachParent.nodes := by
  rw [ShrReachInterior_nodes]
  simp

theorem shrSubst_permission_of_isBlock_uses
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) (hb : Gen.IsBlock g)
    (S : GenKinds) (hu : g.Uses S) : S.subst := by
  cases g with
  | base _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hu
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id

theorem ShrReachConcreteBlock_uses (S : GenKinds) (h : S.subst) :
    ShrReachConcreteBlock.Uses S := by
  unfold ShrReachConcreteBlock
  rw [shrUses_castParts_iff]
  exact h

theorem ShrReachInterior_allUses (S : GenKinds)
    (h : ShrReachParent.AllUses S) : ShrReachInteriorChain.AllUses S := by
  have hp := (ShrReachParent_allUses_iff S).mp h
  have hsubst :=
    shrSubst_permission_of_isBlock_uses ShrReachBornBlock ShrReachBornBlock_isBlock
      S hp.2
  exact ⟨hp.1, ShrReachConcreteBlock_uses S hsubst, trivial⟩

noncomputable def ShrReachInteriorNormalised : Normalised ShrReachParent :=
  ⟨ShrReachInteriorChain, ShrReachInterior_mle_parent, ShrReachInterior_normal,
    ShrReachInterior_noRefl, ShrReachInterior_roots_covered,
    ShrReachInterior_nodes_subperm, ShrReachInterior_flipFree,
    ShrReachInterior_allUses⟩

theorem ShrReachInterior_reachable : ShrReachInteriorChain.Reachable :=
  GenChain.Reachable.normalise ShrReachParent ShrReachParent_reachable
    ShrReachInteriorNormalised

theorem ShrReachHeadElem_forgetGate : ShrReachHeadElem.asForgetGate? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    isShrLoanRightBase_inv_cov ShrReachHeadElem_intro
  rw [hg]
  rfl

theorem ShrReachHeadElem_noMutLoanRight :
    ShrReachHeadElem.asMutLoanRightLast? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    isShrLoanRightBase_inv_cov ShrReachHeadElem_intro
  rw [hg]
  rfl

theorem shrAsMutLoanRightLast_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutLoanRightLast? = none) :
    (Gen.castParts hx hy g).1.asMutLoanRightLast? = none := by
  subst hx
  subst hy
  exact h

theorem ShrReachConcreteBlock_noMutLoanRight :
    ShrReachConcreteBlock.asMutLoanRightLast? = none := by
  unfold ShrReachConcreteBlock
  apply shrAsMutLoanRightLast_eq_none_of_castParts
  rfl

theorem ShrReachInterior_gateFree : ¬ ShrReachInteriorChain.AnyGate := by
  intro h
  rcases h with hhead | hblock | hlast
  case inl =>
    rw [ShrReachHeadElem_forgetGate] at hhead
    exact Bool.noConfusion hhead
  case inr.inl =>
    rw [ShrReachConcreteBlock_forgetGate] at hblock
    exact Bool.noConfusion hblock
  case inr.inr =>
    exact Bool.noConfusion hlast

theorem ShrReachInterior_headIntro : ShrReachInteriorChain.HeadIsLoanIntroP := by
  exact Or.inl (Or.inr
    (asShrLoanRightLast_isSome_of_isShrLoanRightBase
      ShrReachHeadElem ShrReachHeadElem_intro))

theorem ShrReachPrefix_not_contractible :
    ¬ (GenChain.cons ShrReachHeadElem
      (GenChain.single ShrReachConcreteBlock)).HasContractiblePair := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    isShrLoanRightBase_inv_cov ShrReachHeadElem_intro
  rw [hg]
  have hstep :=
    Coverage.pairStep_none_of_blockR
      (Gen.base (.covariant (SubtypeT.shrLoanRight hv hv' hin)))
      ShrReachConcreteBlock ShrReachConcreteBlock_isBlock
  have hpair :=
    Coverage.pairContract_none_of_blockR
      (Gen.base (.covariant (SubtypeT.shrLoanRight hv hv' hin)))
      ShrReachConcreteBlock ShrReachConcreteBlock_isBlock
  have hcontract :=
    Gen.pairContractBlk?_eq_none_of_noShrBorrow_base
      (.covariant (SubtypeT.shrLoanRight hv hv' hin))
      ShrReachConcreteBlock hpair ShrReachConcreteBlock_noShrBorrow
      ShrReachConcreteBlock_noMutBorrow
  intro h
  rcases h with h | h
  case inl =>
    rw [hstep] at h
    exact Bool.noConfusion h
  case inr =>
    rw [hcontract] at h
    exact Bool.noConfusion h

theorem ShrReachBlockCmp_pairStep_none :
    ShrReachConcreteBlock.pairStep?
      (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)) = none :=
  Coverage.pairStep_none_of_blockL _ _ ShrReachConcreteBlock_isBlock

theorem ShrReachBlockCmp_pairContract_none :
    ShrReachConcreteBlock.pairContract?
      (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)) = none :=
  Coverage.pairContract_none_of_blockL _ _ ShrReachConcreteBlock_isBlock

theorem ShrReachBlockCmp_pairContractBlk_none :
    ShrReachConcreteBlock.pairContractBlk?
      (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)) = none :=
  Gen.pairContractBlk?_eq_none_of_noShrBorrow _ _
    ShrReachBlockCmp_pairContract_none rfl ShrReachConcreteBlock_noShrBorrow rfl
      ShrReachConcreteBlock_noMutBorrow

theorem ShrReachInterior_not_contractible :
    ¬ ShrReachInteriorChain.HasContractiblePair := by
  intro h
  rcases h with hstep | hblk | htailStep | htailBlk
  case inl =>
    exact ShrReachPrefix_not_contractible (Or.inl hstep)
  case inr.inl =>
    exact ShrReachPrefix_not_contractible (Or.inr hblk)
  case inr.inr.inl =>
    rw [ShrReachBlockCmp_pairStep_none] at htailStep
    exact Bool.noConfusion htailStep
  case inr.inr.inr =>
    rw [ShrReachBlockCmp_pairContractBlk_none] at htailBlk
    exact Bool.noConfusion htailBlk

theorem ShrReachCmp_not_intro :
    ¬ (Gen.IsIntro (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)) ∨
      (Gen.base
        (SubtypeVT.covariant ShrReachCmpDeriv)).asMutLoanRightLast?.isSome =
          true) := by
  rintro (h | h)
  case inl =>
    rcases h with hmut | hshr
    case inl => exact Bool.noConfusion hmut
    case inr => exact Bool.noConfusion hshr
  case inr =>
    exact Bool.noConfusion h

theorem ShrReachCmp_noMutLoanRight :
    (Gen.base
      (SubtypeVT.covariant ShrReachCmpDeriv)).asMutLoanRightLast? = none := by
  rfl

theorem ShrReachInterior_not_lastIntro :
    ¬ ShrReachInteriorChain.LastElemIsIntroP :=
  ShrReachCmp_not_intro

theorem not_isShrLoanRightBase_of_isBlock
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) (hb : Gen.IsBlock g) :
    ¬ Gen.IsShrLoanRightBase g := by
  cases g with
  | base _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id

theorem ShrReachInterior_not_endRead :
    ¬ ShrReachInteriorChain.endReadFires := by
  change ¬ (Gen.IsMutLoanSameBase ShrReachConcreteBlock ∧
    Gen.IsBlock (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)))
  intro h
  exact not_isMutLoanSameBase_of_isBlock ShrReachConcreteBlock
    ShrReachConcreteBlock_isBlock h.1

theorem ShrReachInterior_asMutLoanRight_none :
    ShrReachInteriorChain.asMutLoanRight? = none := by
  simp only [ShrReachInteriorChain, GenChain.asMutLoanRight?]
  rw [ShrReachCmp_noMutLoanRight, ShrReachConcreteBlock_noMutLoanRight,
    ShrReachHeadElem_noMutLoanRight]

theorem ShrReachInterior_refutes_GateFreeLoanDichotomyW2 :
    ShrReachInteriorChain.Reachable ∧ ShrReachInteriorChain.Normal ∧
      ¬ ShrReachInteriorChain.AnyGate ∧ ShrReachInteriorChain.NoRefl ∧
      ShrReachInteriorChain.HeadIsLoanIntroP ∧
      ¬ (ShrReachInteriorChain.HasContractiblePair ∨
        ShrReachInteriorChain.LastElemIsIntroP ∨
        ShrReachInteriorChain.endReadFires ∨
        ShrReachInteriorChain.asMutLoanRight?.isSome = true) := by
  refine ⟨ShrReachInterior_reachable, ShrReachInterior_normal,
    ShrReachInterior_gateFree, ShrReachInterior_noRefl,
    ShrReachInterior_headIntro, ?_⟩
  intro h
  rcases h with hpair | hlast | hend | hright
  case inl =>
    exact ShrReachInterior_not_contractible hpair
  case inr.inl =>
    exact ShrReachInterior_not_lastIntro hlast
  case inr.inr.inl =>
    exact ShrReachInterior_not_endRead hend
  case inr.inr.inr =>
    rw [ShrReachInterior_asMutLoanRight_none] at hright
    exact Bool.noConfusion hright

def chainLength {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → GenChain D Δ Γ p a b → Nat
  | _, _, .single _ => 1
  | _, _, .cons _ t => 1 + chainLength t

theorem chainLength_append {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} :
    ∀ {a b c : Value} (l : GenChain D Δ Γ p a b)
      (r : GenChain D Δ Γ p b c),
      chainLength (l.append r) = chainLength l + chainLength r
  | _, _, _, .single _, _ => by rfl
  | _, _, _, .cons _ t, r => by
      simp only [GenChain.append, chainLength, chainLength_append t r,
        Nat.add_assoc]

theorem chainLength_pos {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    0 < chainLength c := by
  cases c with
  | single _ => simp [chainLength]
  | cons _ _ =>
      simp only [chainLength]
      omega

theorem ShrReachHeadElem_noMutLoanSame :
    ShrReachHeadElem.asMutLoanSameLast? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    isShrLoanRightBase_inv_cov ShrReachHeadElem_intro
  rw [hg]
  rfl

theorem shrAsMutLoanSameLast_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutLoanSameLast? = none) :
    (Gen.castParts hx hy g).1.asMutLoanSameLast? = none := by
  subst hx
  subst hy
  exact h

theorem ShrReachConcreteBlock_noMutLoanSame :
    ShrReachConcreteBlock.asMutLoanSameLast? = none := by
  unfold ShrReachConcreteBlock
  have hraw : ShrReachConcreteBlockRaw.asMutLoanSameLast? = none := rfl
  exact shrAsMutLoanSameLast_eq_none_of_castParts _ _ _ hraw

theorem ShrReachPrefix_noMutLoanSame :
    (GenChain.cons ShrReachHeadElem
      (GenChain.single ShrReachConcreteBlock)).asMutLoanSame? = none :=
  GenChain.asMutLoanSame?_cons_single_eq_none _ _
    ShrReachConcreteBlock_noMutLoanSame
    (GenChain.endReadArm?_eq_none_of_head _ _
      ShrReachHeadElem_noMutLoanSame)

theorem ShrReachInterior_no_mutLoanSameInteriorData :
    ¬ Nonempty ShrReachInteriorChain.MutLoanSameInteriorData := by
  rintro ⟨d⟩
  rcases d with ⟨split, right_read⟩
  rcases split with ⟨mid, left, right, whole, left_read⟩
  have hlen := congrArg chainLength whole
  rw [chainLength_append] at hlen
  have hright := chainLength_pos right
  have hleft := chainLength_pos left
  have htarget : chainLength ShrReachInteriorChain = 3 := rfl
  rw [htarget] at hlen
  cases left with
  | single g =>
      cases right with
      | single h =>
          change 1 + 1 = 3 at hlen
          omega
      | cons h t =>
          have ht : chainLength t = 1 := by
            change 1 + (1 + chainLength t) = 3 at hlen
            omega
          cases t with
          | single k =>
              have hwhole := whole
              change GenChain.cons g
                (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ShrReachHeadElem
                    (GenChain.cons ShrReachConcreteBlock
                      (GenChain.single
                        (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)))) at hwhole
              cases hwhole
              change (GenChain.single
                ShrReachHeadElem).asMutLoanSame?.isSome = true at left_read
              simp only [GenChain.asMutLoanSame?,
                ShrReachHeadElem_noMutLoanSame, Option.isSome_none] at left_read
              exact Bool.noConfusion left_read
          | cons k t' =>
              change 1 + chainLength t' = 1 at ht
              have htpos := chainLength_pos t'
              omega
  | cons g t =>
      cases t with
      | single h =>
          have hwhole := whole
          cases right with
          | single k =>
              change GenChain.cons g
                (GenChain.cons h (GenChain.single k)) =
                  GenChain.cons ShrReachHeadElem
                    (GenChain.cons ShrReachConcreteBlock
                      (GenChain.single
                        (Gen.base (SubtypeVT.covariant ShrReachCmpDeriv)))) at hwhole
              cases hwhole
              rw [ShrReachPrefix_noMutLoanSame] at left_read
              exact Bool.noConfusion left_read
          | cons k t' =>
              change (1 + 1) + (1 + chainLength t') = 3 at hlen
              have htpos := chainLength_pos t'
              omega
      | cons h t' =>
          change (1 + (1 + chainLength t')) + chainLength right = 3 at hlen
          have htpos := chainLength_pos t'
          have hrpos := chainLength_pos right
          omega

end Block1HloanClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.DeclPosMutBorrowBlk.consAdt_adt_chain_asAdtField?_isSome
#print axioms BorrowCheck.BC.Block1HloanClose.isShrLoanRightBase_inv_cov
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_hasContractiblePair_of_tailBlockAfterLoanIntro
#print axioms BorrowCheck.BC.Block1HloanClose.ShrReachParent_reachable
#print axioms BorrowCheck.BC.Block1HloanClose.ShrReachInterior_mle_parent
#print axioms BorrowCheck.BC.Block1HloanClose.ShrReachInteriorNormalised
#print axioms BorrowCheck.BC.Block1HloanClose.ShrReachInterior_reachable
#print axioms BorrowCheck.BC.Block1HloanClose.ShrReachInterior_refutes_GateFreeLoanDichotomyW2
#print axioms BorrowCheck.BC.Block1HloanClose.ShrReachInterior_no_mutLoanSameInteriorData
end Audit
