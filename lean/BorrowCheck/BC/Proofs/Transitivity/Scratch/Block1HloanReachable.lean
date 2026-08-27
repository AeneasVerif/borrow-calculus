import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1HloanClose
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclPosMutBorrowBlk

/-! # Reachability of the interior mutable-loan block family

A field descent creates a reachable `[mutLoanSame, subst@mutLoan]` parent.
The permissive `Reachable.normalise` constructor then admits a normal,
constructor-preserving, measure-smaller child obtained by replacing the born
block with a smaller mutable-loan block and appending a mutable-loan comparison.
That child refutes all four `GateFreeLoanDichotomyW2` conclusions.
-/

namespace BorrowCheck.BC
namespace Block1HloanClose

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

@[simp] theorem premiseByName_size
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

theorem three_le_subtypeVT_sizes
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

def ReachLeaf : Value := .lit .bool

def ReachAtom : Value := .tuple [ReachLeaf, ReachLeaf, ReachLeaf]

def ReachLoan : Value := .mutLoan none ReachAtom

def ReachDecl : TypeDecl where
  lifetimes := [⟨⟨"a"⟩, .invariant⟩]
  typeVars := [⟨"X", .covariant⟩]
  constructors :=
    [⟨[.mutLoan (some ⟨"a"⟩)
      (.tuple [.var "X", .var "X", .var "X"])]⟩]
  move := none
  forget := none
  «end» := [true]
  lifetimeConstraints := ∅

noncomputable def ReachBlockDeclSize : Nat :=
  sizeOf (Value.mutLoan (some ⟨"a"⟩)
    (.tuple [.var "X", .var "X", .var "X"]))

def ReachD : DeclCtx :=
  ⟨fun T => if T = "R" then some ReachDecl else none⟩

theorem ReachD_lookup : ReachD.lookup "R" = ReachDecl := rfl

abbrev ReachΔ : TyVarCtx := TyVarCtx.empty
abbrev ReachΓ : LftCtx := LftCtx.empty

theorem ReachDecl_consistent : ReachDecl.Consistent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro C hC τ hτ
    simp only [ReachDecl, List.mem_singleton] at hC
    subst hC
    simp only [List.mem_singleton] at hτ
    subst hτ
    simp [ReachDecl, Value.allLifetimes, Value.typeVars,
      TypeDecl.boundLifetimes, TypeDecl.boundTypeVars]
  case refine_2 =>
    intro C hC τ hτ
    simp only [ReachDecl, List.mem_singleton] at hC
    subst hC
    simp only [List.mem_singleton] at hτ
    subst hτ
    simp [Value.noEmptyLifetime]
  case refine_3 => intro c hc; exact absurd hc (by simp [ReachDecl])
  case refine_4 => simp [ReachDecl]
  case refine_5 => simp [ReachDecl]
  case refine_6 =>
    intro C hC
    simp [ReachDecl] at hC
  case refine_7 =>
    intro C hC
    simp [ReachDecl] at hC
  case refine_8 => simp [ReachDecl]

theorem ReachDecl_ctors : ReachDecl.WellFormedCtors ReachD := by
  intro C hC i hi
  simp only [ReachDecl, List.mem_singleton] at hC
  subst hC
  have h0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst h0
  simp [ReachDecl, ReachD, TypeDecl.boundTyVarCtx,
    TypeDecl.boundTypeVars]

theorem ReachDecl_variance : ReachDecl.WfVarianceCond ReachD := by
  intro C hC τ hτ
  simp only [ReachDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  have hcontent :
      WfVariance ReachD false .covariant ReachDecl
        (.tuple [.var "X", .var "X", .var "X"]) := by
    refine WfVariance.tuple rfl ?_
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi' with rfl | rfl | rfl
    case inl =>
      exact WfVariance.var (i := 0) (by simp [ReachDecl]) rfl
        rfl (by simp [ReachDecl, LE.le, Variance.Le])
    case inr.inl =>
      exact WfVariance.var (i := 0) (by simp [ReachDecl]) rfl
        rfl (by simp [ReachDecl, LE.le, Variance.Le])
    case inr.inr =>
      exact WfVariance.var (i := 0) (by simp [ReachDecl]) rfl
        rfl (by simp [ReachDecl, LE.le, Variance.Le])
  exact WfVariance.mutLoan (i := 0) (by simp [ReachDecl]) rfl rfl
    (by simp [ReachDecl, LE.le, Variance.Le])
    hcontent

theorem ReachDecl_lft : ReachDecl.WfLftConstraints ReachD := by
  intro C hC τ hτ
  simp only [ReachDecl, List.mem_singleton] at hC
  subst hC
  simp only [List.mem_singleton] at hτ
  subst hτ
  simp [WfEndable, WfEndables, TypeDecl.tyVarEndable, ReachDecl]

theorem ReachDecl_wf : ReachDecl.WellFormed ReachD :=
  ⟨ReachDecl_consistent, ReachDecl_ctors, ReachDecl_variance,
    (by intro C hC; simp [ReachDecl] at hC),
    ⟨by intro C hC; simp [ReachDecl] at hC,
      by intro C hC; simp [ReachDecl] at hC⟩,
    ReachDecl_lft⟩

theorem ReachD_wf : ReachD.WellFormed := by
  intro T hT
  simp only [DeclCtx.lookup, ReachD]
  split
  case isTrue => exact ReachDecl_wf
  case isFalse h =>
    exact absurd hT (by simp [DeclCtx.Mem, ReachD, h])

def ReachFolded : Value := .adt "R" [none] [ReachLeaf]

def ReachConstructor : Value :=
  .cons "R" 0 [none] [ReachLeaf] [ReachAtom]

def ReachAdtDeriv : SubtypeT ReachD ReachΔ ReachΓ ReachFolded ReachFolded :=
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

def ReachIntroDeriv : SubtypeT ReachD ReachΔ ReachΓ ReachAtom ReachLoan :=
  .mutLoanSame rfl rfl (.refl rfl)

theorem ReachLftArg (i : Nat) (hi : i < [none].length) :
    LftComp ReachΓ ((ReachD.lookup "R").lftVariance i)
      [none][i] ([none][i]'(by omega)) := by
  have hi0 : i = 0 := by
    simp only [List.length_singleton] at hi
    omega
  subst hi0
  exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

def ReachTyArg (j : Nat) (hj : j < [ReachLeaf].length) :
    SubtypeVT ReachD ReachΔ ReachΓ ((ReachD.lookup "R").tyVarVariance j)
      [ReachLeaf][j] ([ReachLeaf][j]'(by omega)) := by
  have hj0 : j = 0 := by
    simp only [List.length_singleton] at hj
    omega
  subst hj0
  exact .covariant (.refl rfl)

theorem ReachD_mem : ReachD.Mem "R" := by
  simp [DeclCtx.Mem, ReachD]

theorem ReachFolded_wf : ReachFolded.WellFormed ReachD ReachΔ := by
  rw [ReachFolded, Value.WellFormed.adt_iff, ReachD_lookup]
  exact ⟨⟨ReachD_mem, rfl, rfl⟩, by
    intro τ hτ
    simp only [List.mem_singleton] at hτ
    subst hτ
    simp [ReachLeaf]⟩

theorem ReachBlockOk :
    AdtBlockOk ReachD ReachΔ "R" [none] [none]
      [ReachLeaf] [ReachLeaf] 0 :=
  AdtBlockOk.of_wellFormed ReachD_wf ReachFolded_wf ReachFolded_wf
    (by rw [ReachD_lookup]; decide)

theorem Reach_fieldTypes :
    ReachDecl.fieldTypes 0 [none] [ReachLeaf] = [ReachLoan] := by
  simp [ReachDecl, ReachLeaf, ReachAtom, ReachLoan, TypeDecl.fieldTypes,
    TypeDecl.ctor, Value.substDecl, TypeDecl.lftArg, TypeDecl.tyArg]

def ReachConsDeriv :
    SubtypeT ReachD ReachΔ ReachΓ ReachConstructor ReachFolded :=
  .consAdt (τf := [ReachLoan]) 0 rfl rfl ReachAdtDeriv
    (by rw [ReachD_lookup]; simp [ReachDecl])
    (by rw [ReachD_lookup]; exact Reach_fieldTypes)
    rfl
    (fun k hk => by
      have hk0 : k = 0 := by
        simp only [List.length_singleton] at hk
        omega
      subst hk0
      exact ReachIntroDeriv)

def ReachEntry :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachConstructor ReachFolded :=
  .cons (.base (.covariant ReachConsDeriv))
    (.single (.base (.covariant ReachAdtDeriv)))

theorem ReachEntry_reachable : ReachEntry.Reachable :=
  GenChain.Reachable.entry _ _

theorem ReachHead_field_isSome :
    ((Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
      (.covariant ReachConsDeriv)).asAdtField? ReachD_wf 0).isSome = true :=
  by
    simp only [Gen.asAdtField?, Gen.baseAdtFields?, ReachConsDeriv,
      SubtypeVT.adtFields?, SubtypeT.adtFields?, dif_pos,
      Option.isSome_some]

noncomputable def ReachHeadFields :=
  ((Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
    (.covariant ReachConsDeriv)).asAdtField? ReachD_wf 0).get
      ReachHead_field_isSome

theorem ReachHeadFields_mem :
    ReachHeadFields ∈
      (Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (.covariant ReachConsDeriv)).asAdtField? ReachD_wf 0 :=
  Option.get_mem _

theorem ReachTail_field_isSome :
    ((Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
      (.covariant ReachAdtDeriv)).asAdtField? ReachD_wf 0).isSome = true :=
  by
    simp only [Gen.asAdtField?, Gen.baseAdtFields?, ReachAdtDeriv,
      SubtypeVT.adtFields?, SubtypeT.adtFields?, Gen.adtBlockFields?,
      dif_pos ReachBlockOk, Option.map_some, Option.isSome_some]

noncomputable def ReachTailFields :=
  ((Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
    (.covariant ReachAdtDeriv)).asAdtField? ReachD_wf 0).get
      ReachTail_field_isSome

theorem ReachTailFields_mem :
    ReachTailFields ∈
      (Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (.covariant ReachAdtDeriv)).asAdtField? ReachD_wf 0 :=
  Option.get_mem _

theorem ReachEntry_field_isSome :
    (ReachEntry.asAdtField? ReachD_wf 0).isSome = true := by
  exact DeclPosMutBorrowBlk.consAdt_adt_chain_asAdtField?_isSome
    (T := "R") (n := 0)
    (αs := [none]) (αs' := [none]) (αs'' := [none])
    (τs := [ReachLeaf]) (τs' := [ReachLeaf]) (τs'' := [ReachLeaf])
    (υs := [ReachAtom]) (τf := [ReachLoan])
    (a := ReachConstructor) (b := ReachFolded) (c := ReachFolded)
    ReachD_wf 0 rfl rfl ReachAdtDeriv
    (by rw [ReachD_lookup]; simp [ReachDecl])
    (by rw [ReachD_lookup]; exact Reach_fieldTypes)
    rfl
    (fun k hk => by
      have hk0 : k = 0 := by
        simp only [List.length_singleton] at hk
        omega
      subst hk0
      exact ReachIntroDeriv)
    rfl rfl ReachLftArg rfl ReachTyArg ReachBlockOk

noncomputable def ReachFields :
    AdtFieldsChain ReachD ReachΔ ReachΓ .covariant ReachConstructor ReachFolded
      0 ReachEntry.npromoAt ReachEntry.roots ReachEntry.nodes :=
  (ReachEntry.asAdtField? ReachD_wf 0).get ReachEntry_field_isSome

theorem ReachFields_mem :
    ReachFields ∈ ReachEntry.asAdtField? ReachD_wf 0 :=
  Option.get_mem _

theorem ReachFields_left : ReachFields.left = [ReachAtom] := by
  rcases ReachFields.ha with ⟨hv, _⟩ | ⟨υs, hv, hfs⟩
  case inl =>
    simp [ReachConstructor] at hv
  case inr =>
    simp only [ReachConstructor] at hv
    injection hv with _ _ _ _ hυs
    rw [hfs, hυs]

theorem ReachFields_right : ReachFields.right = [ReachLoan] := by
  rcases ReachFields.hb with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ReachD_lookup, Reach_fieldTypes]
  case inr =>
    simp [ReachFolded] at hv

theorem ReachFields_left_zero : 0 < ReachFields.left.length := by
  rw [ReachFields_left]
  simp

theorem ReachFields_right_zero : 0 < ReachFields.right.length := by
  rw [ReachFields_right]
  simp

theorem ReachHeadFields_left : ReachHeadFields.left = [ReachAtom] := by
  rcases ReachHeadFields.ha with ⟨hv, _⟩ | ⟨υs, hv, hfs⟩
  case inl => simp [ReachConstructor] at hv
  case inr =>
    simp only [ReachConstructor] at hv
    injection hv with _ _ _ _ hυs
    rw [hfs, hυs]

theorem ReachHeadFields_right : ReachHeadFields.right = [ReachLoan] := by
  rcases ReachHeadFields.hb with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ReachD_lookup, Reach_fieldTypes]
  case inr => simp [ReachFolded] at hv

theorem ReachTailFields_left : ReachTailFields.left = [ReachLoan] := by
  rcases ReachTailFields.ha with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ReachD_lookup, Reach_fieldTypes]
  case inr => simp [ReachFolded] at hv

theorem ReachTailFields_right : ReachTailFields.right = [ReachLoan] := by
  rcases ReachTailFields.hb with ⟨hv, hfs⟩ | ⟨υs, hv, _⟩
  case inl =>
    simp only [ReachFolded] at hv
    injection hv with hT hαs hτs
    rw [hfs, ← hT, ← hαs, ← hτs, ReachD_lookup, Reach_fieldTypes]
  case inr => simp [ReachFolded] at hv

theorem ReachHeadFields_left_zero : 0 < ReachHeadFields.left.length := by
  rw [ReachHeadFields_left]
  simp

theorem ReachHeadFields_right_zero : 0 < ReachHeadFields.right.length := by
  rw [ReachHeadFields_right]
  simp

theorem ReachTailFields_left_zero : 0 < ReachTailFields.left.length := by
  rw [ReachTailFields_left]
  simp

theorem ReachTailFields_right_zero : 0 < ReachTailFields.right.length := by
  rw [ReachTailFields_right]
  simp

theorem ReachHeadFields_left_get :
    ReachHeadFields.left[0]'ReachHeadFields_left_zero = ReachAtom := by
  simp [ReachHeadFields_left]

theorem ReachHeadFields_right_get :
    ReachHeadFields.right[0]'ReachHeadFields_right_zero = ReachLoan := by
  simp [ReachHeadFields_right]

theorem ReachTailFields_left_get :
    ReachTailFields.left[0]'ReachTailFields_left_zero = ReachLoan := by
  simp [ReachTailFields_left]

theorem ReachTailFields_right_get :
    ReachTailFields.right[0]'ReachTailFields_right_zero = ReachLoan := by
  simp [ReachTailFields_right]

noncomputable def ReachHeadElem :
    Gen ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  (Gen.castParts ReachHeadFields_left_get ReachHeadFields_right_get
    (ReachHeadFields.fs 0 ReachHeadFields_left_zero
      ReachHeadFields_right_zero)).1

theorem isMutLoanSameBase_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    Gen.IsMutLoanSameBase (Gen.castParts hx hy g).1 ↔
      Gen.IsMutLoanSameBase g := by
  subst hx
  subst hy
  rfl

theorem Reach_head_field_intro
    (w : AdtFieldsG ReachD ReachΔ ReachΓ .covariant
      ReachConstructor ReachFolded 0
      (Gen.base (.covariant ReachConsDeriv)).npromoAt
      (Gen.base (.covariant ReachConsDeriv)).roots
      (Gen.base (.covariant ReachConsDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (.covariant ReachConsDeriv)).asAdtField? ReachD_wf 0)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    Gen.IsMutLoanSameBase (w.fs k hk hk') := by
  rw [Option.mem_def] at hw
  simp only [Gen.asAdtField?, Gen.baseAdtFields?,
    ReachConsDeriv, SubtypeVT.adtFields?, SubtypeT.adtFields?,
    dif_pos, Option.some.injEq] at hw
  subst w
  have hk0 : k = 0 := by
    simp only [List.length_singleton] at hk
    omega
  subst hk0
  exact trivial

theorem ReachHeadElem_intro : Gen.IsMutLoanSameBase ReachHeadElem := by
  unfold ReachHeadElem
  rw [isMutLoanSameBase_castParts]
  exact Reach_head_field_intro ReachHeadFields ReachHeadFields_mem 0
    ReachHeadFields_left_zero ReachHeadFields_right_zero

theorem Reach_head_field_nodes
    (w : AdtFieldsG ReachD ReachΔ ReachΓ .covariant
      ReachConstructor ReachFolded 0
      (Gen.base (.covariant ReachConsDeriv)).npromoAt
      (Gen.base (.covariant ReachConsDeriv)).roots
      (Gen.base (.covariant ReachConsDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (.covariant ReachConsDeriv)).asAdtField? ReachD_wf 0)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    (w.fs k hk hk').nodes = [] := by
  rw [Option.mem_def] at hw
  simp only [Gen.asAdtField?, Gen.baseAdtFields?, ReachConsDeriv,
    SubtypeVT.adtFields?, SubtypeT.adtFields?, dif_pos,
    Option.some.injEq] at hw
  subst w
  have hk0 : k = 0 := by
    simp only [List.length_singleton] at hk
    omega
  subst hk0
  simp [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, ReachIntroDeriv,
    SubtypeT.skel, DerivSkel.nodes, SubTag.isUnfold]

theorem ReachHeadElem_nodes : ReachHeadElem.nodes = [] := by
  unfold ReachHeadElem
  rw [Gen.castParts_nodes]
  exact Reach_head_field_nodes ReachHeadFields ReachHeadFields_mem 0
    ReachHeadFields_left_zero ReachHeadFields_right_zero

noncomputable def ReachBornBlock :
    Gen ReachD ReachΔ ReachΓ .covariant ReachLoan ReachLoan :=
  (Gen.castParts ReachTailFields_left_get ReachTailFields_right_get
    (ReachTailFields.fs 0 ReachTailFields_left_zero
      ReachTailFields_right_zero)).1

theorem ReachAdt_adtFields_none :
    (SubtypeVT.covariant ReachAdtDeriv).adtFields? = none := by
  rfl

theorem Reach_baseAdtFields_eq :
    Gen.baseAdtFields? 0 (SubtypeVT.covariant ReachAdtDeriv) =
      (Gen.adtBlockFields? 0 (SubtypeVT.covariant ReachAdtDeriv)).map (·.1) := by
  unfold Gen.baseAdtFields?
  split
  case h_1 => rfl
  case h_2 w hw =>
    rw [ReachAdt_adtFields_none] at hw
    exact absurd hw (by simp)

noncomputable def firstFieldMass
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} {ctor n : Nat} {rs : List (Root D Δ)}
    {ns : List DerivSkel}
    (w : AdtFieldsG D Δ Γ p a b ctor n rs ns) : Nat :=
  if hl : 0 < w.left.length then
    if hr : 0 < w.right.length then
      (w.fs 0 hl hr).mass
    else 0
  else 0

noncomputable def firstFieldDecl
      {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
      {a b : Value} {ctor n : Nat} {rs : List (Root D Δ)}
      {ns : List DerivSkel}
      (w : AdtFieldsG D Δ Γ p a b ctor n rs ns) : Nat :=
    if hl : 0 < w.left.length then
      if hr : 0 < w.right.length then
        (w.fs 0 hl hr).declSize
      else 0
    else 0

theorem Reach_field_firstMass
    (w : AdtFieldsG ReachD ReachΔ ReachΓ .covariant ReachFolded ReachFolded
      0 (Gen.base (.covariant ReachAdtDeriv)).npromoAt
      (Gen.base (.covariant ReachAdtDeriv)).roots
      (Gen.base (.covariant ReachAdtDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (.covariant ReachAdtDeriv)).asAdtField? ReachD_wf 0) :
    3 ≤ firstFieldMass w := by
  simp only [Option.mem_def, Gen.asAdtField?, Reach_baseAdtFields_eq] at hw
  unfold Gen.adtBlockFields? at hw
  simp only [ReachAdtDeriv] at hw
  split at hw
  case isTrue hb =>
    simp only [Option.map_some, Option.some.injEq] at hw
    subst w
    simp [firstFieldMass, Gen.adtBlockField, Gen.fieldBlock, Gen.castParts,
      Gen.mass, ReachAdtDeriv, ReachD_lookup, ReachDecl,
      ReachLeaf, Value.declOccW, sumUpTo, TypeDecl.fieldTypes,
      TypeDecl.ctor, TypeDecl.premisesByName, TypeDecl.tyVarName,
      TypeDecl.tyVarVariance, TypeDecl.tyArg, Value.substDecl,
      Values.declOccW]
    exact three_le_subtypeVT_sizes _ _ _
  case isFalse hb =>
    simp only [Option.map_none] at hw
    cases hw

theorem ReachTailFields_firstMass :
    3 ≤ firstFieldMass ReachTailFields :=
  Reach_field_firstMass ReachTailFields ReachTailFields_mem

theorem Reach_field_firstDecl
    (w : AdtFieldsG ReachD ReachΔ ReachΓ .covariant ReachFolded ReachFolded
      0 (Gen.base (.covariant ReachAdtDeriv)).npromoAt
      (Gen.base (.covariant ReachAdtDeriv)).roots
      (Gen.base (.covariant ReachAdtDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (.covariant ReachAdtDeriv)).asAdtField? ReachD_wf 0) :
    firstFieldDecl w = ReachBlockDeclSize := by
  simp only [Option.mem_def, Gen.asAdtField?, Reach_baseAdtFields_eq] at hw
  unfold Gen.adtBlockFields? at hw
  simp only [ReachAdtDeriv] at hw
  split at hw
  case isTrue hb =>
    simp only [Option.map_some, Option.some.injEq] at hw
    subst w
    simp [firstFieldDecl, Gen.adtBlockField, Gen.fieldBlock, Gen.castParts,
      Gen.declSize, ReachAdtDeriv, ReachD_lookup, ReachDecl,
      ReachBlockDeclSize, ReachLeaf, TypeDecl.fieldTypes,
      TypeDecl.ctor]
  case isFalse hb =>
    simp only [Option.map_none] at hw
    cases hw

theorem ReachTailFields_firstDecl :
    firstFieldDecl ReachTailFields = ReachBlockDeclSize :=
  Reach_field_firstDecl ReachTailFields ReachTailFields_mem

theorem ReachBornBlock_mass : 3 ≤ ReachBornBlock.mass := by
  have heq : ReachBornBlock.mass = firstFieldMass ReachTailFields := by
    unfold firstFieldMass ReachBornBlock
    rw [dif_pos ReachTailFields_left_zero, dif_pos ReachTailFields_right_zero]
    exact
      (Gen.castParts ReachTailFields_left_get ReachTailFields_right_get
        (ReachTailFields.fs 0 ReachTailFields_left_zero
          ReachTailFields_right_zero)).2.2.2.1
  rw [heq]
  exact ReachTailFields_firstMass

theorem ReachBornBlock_decl :
    ReachBornBlock.declSize = ReachBlockDeclSize := by
  have heq :
      ReachBornBlock.declSize = firstFieldDecl ReachTailFields := by
    unfold firstFieldDecl ReachBornBlock
    rw [dif_pos ReachTailFields_left_zero, dif_pos ReachTailFields_right_zero]
    exact
      (Gen.castParts ReachTailFields_left_get ReachTailFields_right_get
        (ReachTailFields.fs 0 ReachTailFields_left_zero
          ReachTailFields_right_zero)).2.2.1
  rw [heq]
  exact ReachTailFields_firstDecl

theorem isBlock_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    Gen.IsBlock (Gen.castParts hx hy g).1 ↔ Gen.IsBlock g := by
  subst hx
  subst hy
  rfl

theorem Reach_field_isBlock
    (w : AdtFieldsG ReachD ReachΔ ReachΓ .covariant ReachFolded ReachFolded
      0 (Gen.base (.covariant ReachAdtDeriv)).npromoAt
      (Gen.base (.covariant ReachAdtDeriv)).roots
      (Gen.base (.covariant ReachAdtDeriv)).nodes)
    (hw : w ∈
      (Gen.base (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
        (.covariant ReachAdtDeriv)).asAdtField? ReachD_wf 0)
    (k : Nat) (hk : k < w.left.length) (hk' : k < w.right.length) :
    Gen.IsBlock (w.fs k hk hk') := by
  simp only [Option.mem_def, Gen.asAdtField?, Reach_baseAdtFields_eq] at hw
  unfold Gen.adtBlockFields? at hw
  simp only [ReachAdtDeriv] at hw
  split at hw
  case isTrue hb =>
    simp only [Option.map_some, Option.some.injEq] at hw
    subst w
    have hlen :
        ((ReachD.lookup "R").fieldTypes 0 [none] [ReachLeaf]).length = 1 := by
      rw [ReachD_lookup, Reach_fieldTypes]
      rfl
    change k <
      ((ReachD.lookup "R").fieldTypes 0 [none] [ReachLeaf]).length at hk
    have hk0 : k = 0 := by
      omega
    subst hk0
    exact trivial
  case isFalse hb =>
    simp only [Option.map_none] at hw
    cases hw

theorem ReachBornBlock_isBlock : Gen.IsBlock ReachBornBlock := by
  unfold ReachBornBlock
  rw [isBlock_castParts]
  exact Reach_field_isBlock ReachTailFields ReachTailFields_mem 0
    ReachTailFields_left_zero ReachTailFields_right_zero

noncomputable def ReachCombinedFields :
    AdtFieldsChain ReachD ReachΔ ReachΓ .covariant ReachConstructor ReachFolded
      0 ReachEntry.npromoAt ReachEntry.roots ReachEntry.nodes := by
  let w := ReachHeadFields
  let v := ReachTailFields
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
    simp only [ReachEntry, GenChain.npromoAt] at h₃ ⊢
    omega
  · intro k hk hk' x hx
    have h₃ :=
      (GenChain.castEnds (x' := w.right[k]'(by omega))
        (by simp only [hmid]) rfl
        (.single (v.fs k (by rw [← hmid]; omega) hk'))).2.2.2.2
    simp only [GenChain.roots, List.mem_append] at hx
    simp only [ReachEntry, GenChain.roots]
    rcases hx with hx | hx
    case inl =>
      exact (w.hroots k hk (by omega) x hx).mono
        (List.subset_append_left _ _)
    case inr =>
      rw [h₃] at hx
      exact (v.hroots k (by rw [← hmid]; omega) hk' x hx).mono
        (List.subset_append_right _ _)
  · intro k hk hk'
    simp only [ReachEntry, GenChain.nodes]
    rw [GenChain.castEnds_nodes]
    exact append_sublist_append (w.hnodes k hk (by omega))
      (v.hnodes k (by rw [← hmid]; omega) hk')

theorem ReachCombinedFields_mem :
    ReachCombinedFields ∈ ReachEntry.asAdtField? ReachD_wf 0 := by
  have hh := Option.mem_def.mp ReachHeadFields_mem
  have ht := Option.mem_def.mp ReachTailFields_mem
  simp only [ReachEntry, GenChain.asAdtField?, hh, ht]
  rfl

theorem ReachCombinedFields_left :
    ReachCombinedFields.left = [ReachAtom] := by
  exact ReachHeadFields_left

theorem ReachCombinedFields_right :
    ReachCombinedFields.right = [ReachLoan] := by
  exact ReachTailFields_right

theorem ReachCombinedFields_left_zero :
    0 < ReachCombinedFields.left.length := by
  rw [ReachCombinedFields_left]
  simp

theorem ReachCombinedFields_right_zero :
    0 < ReachCombinedFields.right.length := by
  rw [ReachCombinedFields_right]
  simp

theorem ReachCombinedFields_left_get :
    ReachCombinedFields.left[0]'ReachCombinedFields_left_zero = ReachAtom := by
  simp [ReachCombinedFields_left]

theorem ReachCombinedFields_right_get :
    ReachCombinedFields.right[0]'ReachCombinedFields_right_zero = ReachLoan := by
  simp [ReachCombinedFields_right]

noncomputable def ReachSimpleParent :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  .cons ReachHeadElem (.single ReachBornBlock)

theorem ReachFields_left_get :
    ReachFields.left[0]'ReachFields_left_zero = ReachAtom := by
  simp [ReachFields_left]

theorem ReachFields_right_get :
    ReachFields.right[0]'ReachFields_right_zero = ReachLoan := by
  simp [ReachFields_right]

theorem reachable_castEnds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) (hr : c.Reachable) :
    (GenChain.castEnds hx hy c).1.Reachable := by
  subst hx
  subst hy
  exact hr

@[simp] theorem castEnds_npromoAt_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.npromoAt = c.npromoAt :=
  (GenChain.castEnds hx hy c).2.1

@[simp] theorem castEnds_decl_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.decl = c.decl :=
  (GenChain.castEnds hx hy c).2.2.1

@[simp] theorem castEnds_mass_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    (GenChain.castEnds hx hy c).1.mass = c.mass :=
  (GenChain.castEnds hx hy c).2.2.2.1

@[simp] theorem castParts_npromoAt_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.npromoAt = g.npromoAt :=
  (Gen.castParts hx hy g).2.1

@[simp] theorem castParts_declSize_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.declSize = g.declSize :=
  (Gen.castParts hx hy g).2.2.1

@[simp] theorem castParts_mass_eq
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) :
    (Gen.castParts hx hy g).1.mass = g.mass :=
  (Gen.castParts hx hy g).2.2.2.1

@[simp] theorem uses_castParts_iff
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (S : GenKinds) :
    (Gen.castParts hx hy g).1.Uses S ↔ g.Uses S := by
  subst hx
  subst hy
  rfl

@[simp] theorem allUses_castEnds_iff
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) (S : GenKinds) :
    (GenChain.castEnds hx hy c).1.AllUses S ↔ c.AllUses S := by
  subst hx
  subst hy
  rfl

noncomputable def ReachParent :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  (GenChain.castEnds ReachCombinedFields_left_get ReachCombinedFields_right_get
    (ReachCombinedFields.fs 0 ReachCombinedFields_left_zero
      ReachCombinedFields_right_zero)).1

theorem ReachParent_reachable : ReachParent.Reachable := by
  apply reachable_castEnds
  exact GenChain.Reachable.adtField ReachEntry ReachEntry_reachable ReachD_wf 0
    ReachCombinedFields ReachCombinedFields_mem 0 ReachCombinedFields_left_zero
      ReachCombinedFields_right_zero

theorem ReachParent_measure_eq_simple :
    ReachParent.measure = ReachSimpleParent.measure := by
  simp [ReachParent, ReachSimpleParent, ReachCombinedFields, ReachHeadElem,
    ReachBornBlock, GenChain.measure, GenChain.decl, GenChain.mass,
    GenChain.npromoAt]

theorem ReachParent_allUses_iff (S : GenKinds) :
    ReachParent.AllUses S ↔ ReachSimpleParent.AllUses S := by
  simp [ReachParent, ReachSimpleParent, ReachCombinedFields, ReachHeadElem,
    ReachBornBlock, GenChain.AllUses]

def ReachσVar : Value :=
  .mutLoan (some ⟨"a"⟩) (.tuple [.var "X", .var "X", .var "X"])

theorem ReachσVar_subst :
    ReachσVar.substDecl ReachDecl [none] [ReachLeaf] = ReachLoan := by
  simp [ReachσVar, ReachDecl, ReachLeaf, ReachAtom, ReachLoan,
    Value.substDecl, TypeDecl.lftArg, TypeDecl.tyArg]

theorem ReachσVar_wfv :
    WfVariance ReachD false .covariant ReachDecl ReachσVar := by
  have hcontent :
      WfVariance ReachD false .covariant ReachDecl
        (.tuple [.var "X", .var "X", .var "X"]) := by
    refine WfVariance.tuple rfl ?_
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi' with rfl | rfl | rfl
    case inl =>
      exact WfVariance.var (i := 0) (by simp [ReachDecl]) rfl
        rfl (by simp [ReachDecl, LE.le, Variance.Le])
    case inr.inl =>
      exact WfVariance.var (i := 0) (by simp [ReachDecl]) rfl
        rfl (by simp [ReachDecl, LE.le, Variance.Le])
    case inr.inr =>
      exact WfVariance.var (i := 0) (by simp [ReachDecl]) rfl
        rfl (by simp [ReachDecl, LE.le, Variance.Le])
  exact WfVariance.mutLoan (i := 0) (by simp [ReachDecl]) rfl rfl
    (by simp [ReachDecl, LE.le, Variance.Le]) hcontent

noncomputable def ReachVarBlock :
    Gen ReachD ReachΔ ReachΓ .covariant ReachLoan ReachLoan :=
  ReachσVar_subst ▸
    Gen.subst (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ) (p := .covariant)
      ReachDecl ReachσVar [none] [none] [ReachLeaf] [ReachLeaf]
      ReachσVar_wfv
      (by
        simp [ReachσVar, ReachDecl, ReachD, TypeDecl.boundTyVarCtx,
          TypeDecl.boundTypeVars])
      (by
        simp [ReachσVar, ReachD, ReachDecl, Value.ArityOk,
          Values.ArityOk])
      (by
        intro l hl
        have hl0 : l = 0 := by
          simp only [ReachDecl, List.length_singleton] at hl
          omega
        subst hl0
        exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩)
      (fun j hj => by
        have hj0 : j = 0 := by
          simp only [ReachDecl, List.length_singleton] at hj
          omega
        subst hj0
        simpa [ReachDecl, TypeDecl.tyArg] using
          (@SharedSubtypeV.refl_self ReachD ReachΔ ReachΓ
            .covariant ReachLeaf))
      ⟨ReachD_wf, rfl, rfl,
        (by intro v hv; simp only [List.mem_singleton] at hv; subst hv; simp [ReachLeaf]),
        (by intro v hv; simp only [List.mem_singleton] at hv; subst hv; simp [ReachLeaf]),
        rfl⟩
      (fun i hi => by
        have hi0 : i = 0 := by
          simp only [ReachDecl, List.length_singleton] at hi
          omega
        subst hi0
        simpa [ReachDecl, TypeDecl.tyArg, TypeDecl.tyVarName,
          TypeDecl.tyVarVariance] using
          (SubtypeVT.covariant
            (SubtypeT.refl (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ)
              (v₀ := ReachLeaf) (τ := ReachLeaf) rfl)))

def ReachσConcrete : Value :=
  .mutLoan (some ⟨"a"⟩) ReachAtom

def ReachSmallDecl : TypeDecl where
  lifetimes := [⟨⟨"a"⟩, .contravariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

theorem ReachσConcrete_subst :
    ReachσConcrete.substDecl ReachSmallDecl [] [] = ReachLoan := by
  simp [ReachσConcrete, ReachAtom, ReachLeaf, ReachLoan, Value.substDecl,
    TypeDecl.lftArg, ReachSmallDecl]

theorem ReachσConcrete_wfv :
    WfVariance ReachD false .covariant ReachSmallDecl ReachσConcrete := by
  have hcontent :
      WfVariance ReachD false .covariant ReachSmallDecl ReachAtom := by
    refine WfVariance.tuple rfl ?_
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hi' with rfl | rfl | rfl
    case inl => exact WfVariance.lit rfl
    case inr.inl => exact WfVariance.lit rfl
    case inr.inr => exact WfVariance.lit rfl
  exact WfVariance.mutLoan (i := 0) (by simp [ReachSmallDecl]) rfl rfl rfl
    hcontent

noncomputable def ReachConcreteBlockRaw :
    Gen ReachD ReachΔ ReachΓ .covariant
      (ReachσConcrete.substDecl ReachSmallDecl [] [])
      (ReachσConcrete.substDecl ReachSmallDecl [] []) :=
  Gen.subst (D := ReachD) (Δ := ReachΔ) (Γ := ReachΓ) (p := .covariant)
      ReachSmallDecl ReachσConcrete [] [] [] []
      ReachσConcrete_wfv
      (by simp [ReachσConcrete, ReachAtom, ReachLeaf])
      (by
        simp [ReachσConcrete, ReachAtom, ReachLeaf, Value.ArityOk,
          Values.ArityOk])
      (by
        intro l hl
        have hl0 : l = 0 := by
          simp only [ReachSmallDecl, List.length_cons, List.length_nil] at hl
          omega
        subst hl0
        exact LftLe.refl rfl)
      (by intro j hj; simp [ReachSmallDecl] at hj)
      ⟨ReachD_wf, rfl, rfl, by simp, by simp, rfl⟩
      (by intro i hi; simp [ReachSmallDecl] at hi)

noncomputable def ReachConcreteBlock :
    Gen ReachD ReachΔ ReachΓ .covariant ReachLoan ReachLoan :=
  (Gen.castParts ReachσConcrete_subst ReachσConcrete_subst
    ReachConcreteBlockRaw).1

theorem ReachConcreteBlock_decl :
    ReachConcreteBlock.declSize < ReachBlockDeclSize := by
  rw [show ReachConcreteBlock.declSize = ReachConcreteBlockRaw.declSize from
    castParts_declSize_eq _ _ _]
  simp [ReachConcreteBlockRaw, ReachBlockDeclSize, ReachσConcrete, ReachAtom,
    ReachLeaf, ReachSmallDecl, Gen.declSize]
  have hx : 1 < sizeOf "X" := by decide
  omega

theorem ReachConcreteBlock_npromo :
    ReachConcreteBlock.npromoAt = 0 := by
  rw [show ReachConcreteBlock.npromoAt = ReachConcreteBlockRaw.npromoAt from
    castParts_npromoAt_eq _ _ _]
  simp [ReachConcreteBlockRaw, Gen.npromoAt, ReachSmallDecl, sumUpTo]

theorem handOut_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.handOut? = none) :
    (Gen.castParts hx hy g).1.handOut? = none := by
  subst hx
  subst hy
  exact h

theorem isRefl_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.isRefl? = none) :
    (Gen.castParts hx hy g).1.isRefl? = none := by
  subst hx
  subst hy
  exact h

theorem pushFlip_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.pushFlip? = none) :
    (Gen.castParts hx hy g).1.pushFlip? = none := by
  subst hx
  subst hy
  exact h

theorem ReachHeadElem_handOut : ReachHeadElem.handOut? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    Coverage.isMutLoanSameBase_inv_cov ReachHeadElem_intro
  rw [hg]
  rfl

theorem ReachHeadElem_noRefl : ReachHeadElem.isRefl? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    Coverage.isMutLoanSameBase_inv_cov ReachHeadElem_intro
  rw [hg]
  rfl

theorem ReachHeadElem_noFlip : ReachHeadElem.pushFlip? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    Coverage.isMutLoanSameBase_inv_cov ReachHeadElem_intro
  rw [hg]
  rfl

theorem ReachConcreteBlock_handOut : ReachConcreteBlock.handOut? = none := by
  apply handOut_eq_none_of_castParts
  rfl

theorem ReachConcreteBlock_noRefl : ReachConcreteBlock.isRefl? = none := by
  apply isRefl_eq_none_of_castParts
  rfl

theorem ReachConcreteBlock_noFlip : ReachConcreteBlock.pushFlip? = none := by
  apply pushFlip_eq_none_of_castParts
  rfl

theorem ReachConcreteBlock_nodes : ReachConcreteBlock.nodes = [] := by
  unfold ReachConcreteBlock
  rw [Gen.castParts_nodes]
  rfl

theorem ReachConcreteBlock_isBlock : Gen.IsBlock ReachConcreteBlock := by
  unfold ReachConcreteBlock
  rw [isBlock_castParts]
  exact trivial

theorem asForgetGate_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asForgetGate? = none) :
    (Gen.castParts hx hy g).1.asForgetGate? = none := by
  subst hx
  subst hy
  exact h

theorem asShrBorrowF_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asShrBorrowF? = none) :
    (Gen.castParts hx hy g).1.asShrBorrowF? = none := by
  subst hx
  subst hy
  exact h

theorem asMutBorrowBlkFF_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutBorrowBlkFF? = none) :
    (Gen.castParts hx hy g).1.asMutBorrowBlkFF? = none := by
  subst hx
  subst hy
  exact h

theorem ReachConcreteBlock_forgetGate :
    ReachConcreteBlock.asForgetGate? = none := by
  unfold ReachConcreteBlock
  apply asForgetGate_eq_none_of_castParts
  rfl

theorem ReachConcreteBlock_noShrBorrow :
    ReachConcreteBlock.asShrBorrowF? = none := by
  unfold ReachConcreteBlock
  apply asShrBorrowF_eq_none_of_castParts
  rfl

theorem ReachConcreteBlock_noMutBorrow :
    ReachConcreteBlock.asMutBorrowBlkFF? = none := by
  unfold ReachConcreteBlock
  apply asMutBorrowBlkFF_eq_none_of_castParts
  rfl

def ReachCmpDeriv :
    SubtypeT ReachD ReachΔ ReachΓ ReachLoan ReachLoan :=
  .mutLoan rfl rfl (LftLe.refl rfl) (.refl rfl)

noncomputable def ReachInteriorChain :
    GenChain ReachD ReachΔ ReachΓ .covariant ReachAtom ReachLoan :=
  .cons ReachHeadElem
    (.cons ReachConcreteBlock
      (.single (.base (.covariant ReachCmpDeriv))))

theorem ReachInterior_mle_parent :
    MLe ReachInteriorChain.measure ReachParent.measure := by
  rw [ReachParent_measure_eq_simple]
  have hdecl := ReachConcreteBlock_decl
  simp only [MLe, ReachInteriorChain, ReachSimpleParent, GenChain.measure,
    GenChain.npromoAt, GenChain.decl, GenChain.mass]
  rw [ReachConcreteBlock_npromo, ReachBornBlock_decl]
  have hcmp :
      (Gen.base (SubtypeVT.covariant ReachCmpDeriv)).npromoAt = 0 := rfl
  rw [hcmp]
  have hcmpDecl :
      (Gen.base (SubtypeVT.covariant ReachCmpDeriv)).declSize = 0 := rfl
  rw [hcmpDecl]
  refine ⟨by omega, Or.inl ?_⟩
  omega

theorem ReachInterior_normal : ReachInteriorChain.Normal :=
  ⟨ReachHeadElem_handOut, ReachConcreteBlock_handOut, rfl⟩

theorem ReachInterior_noRefl : ReachInteriorChain.NoRefl :=
  ⟨ReachHeadElem_noRefl, ReachConcreteBlock_noRefl, rfl⟩

theorem ReachInterior_flipFree : ReachInteriorChain.FlipFree :=
  ⟨ReachHeadElem_noFlip, ReachConcreteBlock_noFlip, rfl⟩

theorem ReachCmp_nodes :
    (Gen.base (SubtypeVT.covariant ReachCmpDeriv)).nodes = [] := by
  simp [Gen.nodes, SubtypeVT.nodes, SubtypeVT.skel, ReachCmpDeriv,
    SubtypeT.skel, DerivSkel.nodes, SubTag.isUnfold]

theorem ReachInterior_nodes : ReachInteriorChain.nodes = [] := by
  simp [ReachInteriorChain, GenChain.nodes, ReachHeadElem_nodes,
    ReachConcreteBlock_nodes, ReachCmp_nodes]

theorem ReachInterior_roots_covered :
    ∀ s ∈ ReachInteriorChain.roots, Roots.Covers ReachParent.roots s := by
  intro s hs
  apply Roots.Covers.of_npromo_zero
  have hle := Roots.npromo_le_of_mem hs
  rw [GenChain.npromo_roots, ReachInterior_nodes] at hle
  simp only [List.length_nil] at hle
  omega

theorem ReachInterior_nodes_subperm :
    ReachInteriorChain.nodes.Subperm ReachParent.nodes := by
  rw [ReachInterior_nodes]
  simp

theorem subst_permission_of_isBlock_uses
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) (hb : Gen.IsBlock g)
    (S : GenKinds) (hu : g.Uses S) : S.subst := by
  cases g with
  | base _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hu
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id

theorem ReachConcreteBlock_uses (S : GenKinds) (h : S.subst) :
    ReachConcreteBlock.Uses S := by
  unfold ReachConcreteBlock
  rw [uses_castParts_iff]
  exact h

theorem ReachInterior_allUses (S : GenKinds)
    (h : ReachParent.AllUses S) : ReachInteriorChain.AllUses S := by
  have hp := (ReachParent_allUses_iff S).mp h
  have hsubst :=
    subst_permission_of_isBlock_uses ReachBornBlock ReachBornBlock_isBlock
      S hp.2
  exact ⟨hp.1, ReachConcreteBlock_uses S hsubst, trivial⟩

noncomputable def ReachInteriorNormalised : Normalised ReachParent :=
  ⟨ReachInteriorChain, ReachInterior_mle_parent, ReachInterior_normal,
    ReachInterior_noRefl, ReachInterior_roots_covered,
    ReachInterior_nodes_subperm, ReachInterior_flipFree,
    ReachInterior_allUses⟩

theorem ReachInterior_reachable : ReachInteriorChain.Reachable :=
  GenChain.Reachable.normalise ReachParent ReachParent_reachable
    ReachInteriorNormalised

theorem ReachHeadElem_forgetGate : ReachHeadElem.asForgetGate? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    Coverage.isMutLoanSameBase_inv_cov ReachHeadElem_intro
  rw [hg]
  rfl

theorem ReachHeadElem_noMutLoanRight :
    ReachHeadElem.asMutLoanRightLast? = none := by
  obtain ⟨τ, τ', α, hv, hv', hin, hg⟩ :=
    Coverage.isMutLoanSameBase_inv_cov ReachHeadElem_intro
  rw [hg]
  rfl

theorem asMutLoanRightLast_eq_none_of_castParts
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) (h : g.asMutLoanRightLast? = none) :
    (Gen.castParts hx hy g).1.asMutLoanRightLast? = none := by
  subst hx
  subst hy
  exact h

theorem ReachConcreteBlock_noMutLoanRight :
    ReachConcreteBlock.asMutLoanRightLast? = none := by
  unfold ReachConcreteBlock
  apply asMutLoanRightLast_eq_none_of_castParts
  rfl

theorem ReachInterior_gateFree : ¬ ReachInteriorChain.AnyGate := by
  intro h
  rcases h with hhead | hblock | hlast
  case inl =>
    rw [ReachHeadElem_forgetGate] at hhead
    exact Bool.noConfusion hhead
  case inr.inl =>
    rw [ReachConcreteBlock_forgetGate] at hblock
    exact Bool.noConfusion hblock
  case inr.inr =>
    exact Bool.noConfusion hlast

theorem ReachInterior_headIntro : ReachInteriorChain.HeadIsLoanIntroP := by
  exact Or.inl (Or.inl
    (Hole8.asMutLoanSameLast?_isSome_of_isMutLoanSameBase
      ReachHeadElem ReachHeadElem_intro))

theorem ReachPrefix_tailBlock :
    (GenChain.cons ReachHeadElem
      (GenChain.single ReachConcreteBlock)).TailBlockAfterLoanIntro :=
  ⟨ReachHeadElem_intro, ReachConcreteBlock_isBlock⟩

theorem ReachPrefix_not_contractible :
    ¬ (GenChain.cons ReachHeadElem
      (GenChain.single ReachConcreteBlock)).HasContractiblePair :=
  Block1NoSubstLift.not_hasContractiblePair_of_tailBlockAfterLoanIntro _
    ReachPrefix_tailBlock

theorem ReachBlockCmp_pairStep_none :
    ReachConcreteBlock.pairStep?
      (Gen.base (SubtypeVT.covariant ReachCmpDeriv)) = none :=
  Coverage.pairStep_none_of_blockL _ _ ReachConcreteBlock_isBlock

theorem ReachBlockCmp_pairContract_none :
    ReachConcreteBlock.pairContract?
      (Gen.base (SubtypeVT.covariant ReachCmpDeriv)) = none :=
  Coverage.pairContract_none_of_blockL _ _ ReachConcreteBlock_isBlock

theorem ReachBlockCmp_pairContractBlk_none :
    ReachConcreteBlock.pairContractBlk?
      (Gen.base (SubtypeVT.covariant ReachCmpDeriv)) = none :=
  Gen.pairContractBlk?_eq_none_of_noShrBorrow _ _
    ReachBlockCmp_pairContract_none rfl ReachConcreteBlock_noShrBorrow rfl
      ReachConcreteBlock_noMutBorrow

theorem ReachInterior_not_contractible :
    ¬ ReachInteriorChain.HasContractiblePair := by
  intro h
  rcases h with hstep | hblk | htailStep | htailBlk
  case inl =>
    exact ReachPrefix_not_contractible (Or.inl hstep)
  case inr.inl =>
    exact ReachPrefix_not_contractible (Or.inr hblk)
  case inr.inr.inl =>
    rw [ReachBlockCmp_pairStep_none] at htailStep
    exact Bool.noConfusion htailStep
  case inr.inr.inr =>
    rw [ReachBlockCmp_pairContractBlk_none] at htailBlk
    exact Bool.noConfusion htailBlk

theorem ReachCmp_not_intro :
    ¬ (Gen.IsIntro (Gen.base (SubtypeVT.covariant ReachCmpDeriv)) ∨
      (Gen.base
        (SubtypeVT.covariant ReachCmpDeriv)).asMutLoanRightLast?.isSome =
          true) := by
  rintro (h | h)
  case inl =>
    rcases h with hmut | hshr
    case inl => exact Bool.noConfusion hmut
    case inr => exact Bool.noConfusion hshr
  case inr =>
    exact Bool.noConfusion h

theorem ReachCmp_noMutLoanRight :
    (Gen.base
      (SubtypeVT.covariant ReachCmpDeriv)).asMutLoanRightLast? = none := by
  rfl

theorem ReachInterior_not_lastIntro :
    ¬ ReachInteriorChain.LastElemIsIntroP :=
  ReachCmp_not_intro

theorem not_isMutLoanSameBase_of_isBlock
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (g : Gen D Δ Γ p a b) (hb : Gen.IsBlock g) :
    ¬ Gen.IsMutLoanSameBase g := by
  cases g with
  | base _ => exact absurd hb id
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact id
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact absurd hb id
  | flip _ => exact absurd hb id
  | both _ _ => exact absurd hb id

theorem ReachInterior_not_endRead :
    ¬ ReachInteriorChain.endReadFires := by
  change ¬ (Gen.IsMutLoanSameBase ReachConcreteBlock ∧
    Gen.IsBlock (Gen.base (SubtypeVT.covariant ReachCmpDeriv)))
  intro h
  exact not_isMutLoanSameBase_of_isBlock ReachConcreteBlock
    ReachConcreteBlock_isBlock h.1

theorem ReachInterior_asMutLoanRight_none :
    ReachInteriorChain.asMutLoanRight? = none := by
  simp only [ReachInteriorChain, GenChain.asMutLoanRight?]
  rw [ReachCmp_noMutLoanRight, ReachConcreteBlock_noMutLoanRight,
    ReachHeadElem_noMutLoanRight]

theorem ReachInterior_refutes_GateFreeLoanDichotomyW2 :
    ReachInteriorChain.Reachable ∧ ReachInteriorChain.Normal ∧
      ¬ ReachInteriorChain.AnyGate ∧ ReachInteriorChain.NoRefl ∧
      ReachInteriorChain.HeadIsLoanIntroP ∧
      ¬ (ReachInteriorChain.HasContractiblePair ∨
        ReachInteriorChain.LastElemIsIntroP ∨
        ReachInteriorChain.endReadFires ∨
        ReachInteriorChain.asMutLoanRight?.isSome = true) := by
  refine ⟨ReachInterior_reachable, ReachInterior_normal,
    ReachInterior_gateFree, ReachInterior_noRefl,
    ReachInterior_headIntro, ?_⟩
  intro h
  rcases h with hpair | hlast | hend | hright
  case inl =>
    exact ReachInterior_not_contractible hpair
  case inr.inl =>
    exact ReachInterior_not_lastIntro hlast
  case inr.inr.inl =>
    exact ReachInterior_not_endRead hend
  case inr.inr.inr =>
    rw [ReachInterior_asMutLoanRight_none] at hright
    exact Bool.noConfusion hright

end Block1HloanClose
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.DeclPosMutBorrowBlk.consAdt_adt_chain_asAdtField?_isSome
#print axioms BorrowCheck.BC.Coverage.isMutLoanSameBase_inv_cov
#print axioms BorrowCheck.BC.Block1NoSubstLift.not_hasContractiblePair_of_tailBlockAfterLoanIntro
#print axioms BorrowCheck.BC.Block1HloanClose.ReachParent_reachable
#print axioms BorrowCheck.BC.Block1HloanClose.ReachInterior_mle_parent
#print axioms BorrowCheck.BC.Block1HloanClose.ReachInteriorNormalised
#print axioms BorrowCheck.BC.Block1HloanClose.ReachInterior_reachable
#print axioms BorrowCheck.BC.Block1HloanClose.ReachInterior_refutes_GateFreeLoanDichotomyW2
end Audit
