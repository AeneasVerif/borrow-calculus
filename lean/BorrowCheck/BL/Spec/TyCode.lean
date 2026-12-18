module

public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.VariantsBasic

@[expose] public section

/-! The code of a BC type: its slots (free lifetime occurrences), its skeleton, and both read through codes for
    its type variables. -/

namespace BorrowCheck.BC

/-- The slot of an optional lifetime variable: a free lifetime or `∅` is one slot, a bound one none. -/
def LftVar.slot : Option LftVar → List (Option Lifetime)
  | some (.bound _) => []
  | α => [LftVar.toFree? α]

theorem LftVar.slot_ofOpt : ∀ x : Option Lifetime, LftVar.slot (LftVar.ofOpt x) = [x]
  | none => rfl
  | some _ => rfl

@[simp] theorem LftVar.slot_mapFree (g : Option Lifetime → Option Lifetime) :
    ∀ α : Option LftVar, LftVar.slot (LftVar.mapFree g α) = (LftVar.slot α).map g
  | some (.bound _) => rfl
  | some (.free l) => by simp only [LftVar.mapFree, LftVar.slot_ofOpt]; rfl
  | none => by simp only [LftVar.mapFree, LftVar.slot_ofOpt]; rfl

def LftVarConstraint.slots (C : List LftVarConstraint) : List (Option Lifetime) :=
  C.flatMap fun c => LftVar.slot c.shorter ++ LftVar.slot c.longer

mutual
/-- The slots of a type: its free occurrences (names and `∅`) outside layout annotations, in the order of
    `Ty.mapOptLifetimes`. -/
def Ty.slots : Ty → List (Option Lifetime)
  | .lit _ | .var _ | .symbolic _ _ => []
  | .mutBorrow α τ_p τ_c => LftVar.slot α ++ τ_p.slots ++ τ_c.slots
  | .mutLoan α τ | .shrBorrow α τ | .shrLoan α τ => LftVar.slot α ++ τ.slots
  | .resBorrow α τ_p β τ_f => LftVar.slot α ++ τ_p.slots ++ LftVar.slot β ++ τ_f.slots
  | .resLoan α τ_p τ_c β τ_f => LftVar.slot α ++ τ_p.slots ++ τ_c.slots ++ LftVar.slot β ++ τ_f.slots
  | .bot _ => []
  | .box τ => τ.slots
  | .tuple τs => Tys.slots τs
  | .adt _ αs τs => αs.flatMap LftVar.slot ++ Tys.slots τs
  | .cons _ _ _ υs => Tys.slots υs
  | .fnPtr _ C τs τ => LftVarConstraint.slots C ++ Tys.slots τs ++ τ.slots
  | .ifThenElse _ τ₀ τ₁ => τ₀.slots ++ τ₁.slots
  | .variants _ _ V => Variants.slots V

def Tys.slots : List Ty → List (Option Lifetime)
  | [] => []
  | τ :: τs => τ.slots ++ Tys.slots τs

def Variants.slots : List (Option (List Ty)) → List (Option Lifetime)
  | [] => []
  | none :: V => Variants.slots V
  | some υs :: V => Tys.slots υs ++ Variants.slots V
end

@[simp] theorem Tys.slots_eq : ∀ τs : List Ty, Tys.slots τs = τs.flatMap Ty.slots
  | [] => rfl
  | τ :: τs => by simp [Tys.slots, Tys.slots_eq τs]

@[simp] theorem Variants.slots_eq : ∀ V : List (Option (List Ty)),
    Variants.slots V = V.flatMap (fun υs? => (υs?.getD []).flatMap Ty.slots)
  | [] => rfl
  | none :: V => by simp [Variants.slots, Variants.slots_eq V]
  | some υs :: V => by simp [Variants.slots, Variants.slots_eq V]

/-- The skeleton of a type: every free occurrence erased to `∅`. -/
def Ty.skel (τ : Ty) : Ty := τ.mapOptLifetimes fun _ => none

/-- The skeleton of a type read through code skeletons for its variables: free lifetimes erased. -/
def Ty.skelIn (sk : String → Ty) (τ : Ty) : Ty := τ.subst ⟨fun _ => none, sk⟩

mutual
/-- The slots of a type read by `f`, the atoms `va a` spliced at each occurrence of the variable `a`. -/
def Ty.atomsIn {X : Type*} (f : Option Lifetime → X) (va : String → List X) : Ty → List X
  | .lit _ | .symbolic _ _ => []
  | .var a => va a
  | .mutBorrow α τ_p τ_c => (LftVar.slot α).map f ++ τ_p.atomsIn f va ++ τ_c.atomsIn f va
  | .mutLoan α τ | .shrBorrow α τ | .shrLoan α τ => (LftVar.slot α).map f ++ τ.atomsIn f va
  | .resBorrow α τ_p β τ_f =>
      (LftVar.slot α).map f ++ τ_p.atomsIn f va ++ (LftVar.slot β).map f ++ τ_f.atomsIn f va
  | .resLoan α τ_p τ_c β τ_f =>
      (LftVar.slot α).map f ++ τ_p.atomsIn f va ++ τ_c.atomsIn f va ++ (LftVar.slot β).map f ++ τ_f.atomsIn f va
  | .bot _ => []
  | .box τ => τ.atomsIn f va
  | .tuple τs => Tys.atomsIn f va τs
  | .adt _ αs τs => (αs.flatMap LftVar.slot).map f ++ Tys.atomsIn f va τs
  | .cons _ _ _ υs => Tys.atomsIn f va υs
  | .fnPtr _ C τs τ => (LftVarConstraint.slots C).map f ++ Tys.atomsIn f va τs ++ τ.atomsIn f va
  | .ifThenElse _ τ₀ τ₁ => τ₀.atomsIn f va ++ τ₁.atomsIn f va
  | .variants _ _ V => Variants.atomsIn f va V

def Tys.atomsIn {X : Type*} (f : Option Lifetime → X) (va : String → List X) : List Ty → List X
  | [] => []
  | τ :: τs => τ.atomsIn f va ++ Tys.atomsIn f va τs

def Variants.atomsIn {X : Type*} (f : Option Lifetime → X) (va : String → List X) :
    List (Option (List Ty)) → List X
  | [] => []
  | none :: V => Variants.atomsIn f va V
  | some υs :: V => Tys.atomsIn f va υs ++ Variants.atomsIn f va V
end

@[simp] theorem Tys.atomsIn_eq {X : Type*} (f : Option Lifetime → X) (va : String → List X) :
    ∀ τs : List Ty, Tys.atomsIn f va τs = τs.flatMap (Ty.atomsIn f va)
  | [] => rfl
  | τ :: τs => by simp [Tys.atomsIn, Tys.atomsIn_eq f va τs]

@[simp] theorem Variants.atomsIn_eq {X : Type*} (f : Option Lifetime → X) (va : String → List X) :
    ∀ V : List (Option (List Ty)),
      Variants.atomsIn f va V = V.flatMap (fun υs? => (υs?.getD []).flatMap (Ty.atomsIn f va))
  | [] => rfl
  | none :: V => by simp [Variants.atomsIn, Variants.atomsIn_eq f va V]
  | some υs :: V => by simp [Variants.atomsIn, Variants.atomsIn_eq f va V]

theorem Ty.atomsIn_map {X Y : Type*} (g : X → Y) (f : Option Lifetime → X) (va : String → List X) :
    ∀ τ : Ty, τ.atomsIn (g ∘ f) (fun a => (va a).map g) = (τ.atomsIn f va).map g := by
  apply Ty.induct
  case lit => intros; simp [Ty.atomsIn]
  case var => intros; simp [Ty.atomsIn]
  case symbolic => intros; simp [Ty.atomsIn]
  case mutBorrow => intro _ _ _ ih₁ ih₂; simp [Ty.atomsIn, ih₁, ih₂]
  case mutLoan => intro _ _ ih; simp [Ty.atomsIn, ih]
  case shrBorrow => intro _ _ ih; simp [Ty.atomsIn, ih]
  case shrLoan => intro _ _ ih; simp [Ty.atomsIn, ih]
  case box => intro _ ih; simp [Ty.atomsIn, ih]
  case bot => intros; simp [Ty.atomsIn]
  case resBorrow => intro _ _ _ _ ih₁ ih₂; simp [Ty.atomsIn, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃; simp [Ty.atomsIn, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp [Ty.atomsIn, ih₁, ih₂]
  case tuple => intro τs ih; simp [Ty.atomsIn, List.map_flatMap, List.flatMap_congr ih]
  case adt => intro _ _ τs ih; simp [Ty.atomsIn, List.map_flatMap, List.flatMap_congr ih]
  case cons => intro _ _ _ υs _ ih₂; simp [Ty.atomsIn, List.map_flatMap, List.flatMap_congr ih₂]
  case fnPtr => intro _ _ τs τ ihs ih; simp [Ty.atomsIn, List.map_flatMap, List.flatMap_congr ihs, ih]
  case variants =>
    intro _ _ V _ ihV
    simp only [Ty.atomsIn, Variants.atomsIn_eq, List.map_flatMap]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.getD_some]
        exact List.flatMap_congr (ihV υs hmem)

/-- `l` cut into consecutive blocks of the lengths `ns`. -/
def List.blocks {X : Type*} : List Nat → List X → List (List X)
  | [], _ => []
  | n :: ns, l => l.take n :: List.blocks ns (l.drop n)

theorem List.blocks_map {X Y : Type*} (g : X → Y) :
    ∀ (ns : List Nat) (l : List X), List.blocks ns (l.map g) = (List.blocks ns l).map (List.map g)
  | [], _ => rfl
  | n :: ns, l => by
    simp only [List.blocks, List.map_cons, List.map_take, ← List.blocks_map g ns, List.map_drop]

theorem List.blocks_flatten {X : Type*} : ∀ (ls : List (List X)) (rest : List X),
    List.blocks (ls.map List.length) (ls.flatten ++ rest) = ls
  | [], _ => rfl
  | l :: ls, rest => by
    simp only [List.map_cons, List.blocks, List.flatten_cons, List.append_assoc, List.take_left',
      List.drop_left', List.blocks_flatten ls rest]

theorem LftVar.subst_mapFree_erase {σ : Subst} (hσ : ∀ x, σ.lftVars x = none)
    (g : Option Lifetime → Option Lifetime) : ∀ α : Option LftVar,
    LftVar.subst σ (LftVar.mapFree g α) = LftVar.subst σ α
  | some (.bound _) => rfl
  | some (.free l) => by
    simp only [LftVar.mapFree, LftVar.subst, hσ]
    cases g (some l) <;> simp [LftVar.ofOpt, LftVar.subst, hσ]
  | none => by
    simp only [LftVar.mapFree, LftVar.subst]
    cases g none <;> simp [LftVar.ofOpt, LftVar.subst, hσ]

/-- A substitution that erases every free lifetime does not see a lifetime map. -/
theorem Ty.subst_mapOptLifetimes_erase (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Ty) (σ : Subst), (∀ x, σ.lftVars x = none) → (τ.mapOptLifetimes g).subst σ = τ.subst σ := by
  apply Ty.induct
  case lit => intros; simp [Ty.mapOptLifetimes, Ty.subst]
  case var => intros; simp [Ty.mapOptLifetimes, Ty.subst]
  case symbolic => intros; simp [Ty.mapOptLifetimes, Ty.subst]
  case mutBorrow => intro _ _ _ ih₁ ih₂ σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih₁ σ hσ, ih₂ σ hσ, LftVar.subst_mapFree_erase hσ]
  case mutLoan => intro _ _ ih σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih σ hσ, LftVar.subst_mapFree_erase hσ]
  case shrBorrow => intro _ _ ih σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih σ hσ, LftVar.subst_mapFree_erase hσ]
  case shrLoan => intro _ _ ih σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih σ hσ, LftVar.subst_mapFree_erase hσ]
  case box => intro _ ih σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih σ hσ]
  case bot => intro _ ih σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih σ hσ]
  case resBorrow => intro _ _ _ _ ih₁ ih₂ σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih₁ σ hσ, ih₂ σ hσ, LftVar.subst_mapFree_erase hσ]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃ σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih₁ σ hσ, ih₂ σ hσ, ih₃ σ hσ, LftVar.subst_mapFree_erase hσ]
  case ifThenElse => intro _ _ _ ih₁ ih₂ σ hσ; simp [Ty.mapOptLifetimes, Ty.subst, ih₁ σ hσ, ih₂ σ hσ]
  case tuple => intro τs ih σ hσ; simp only [Ty.mapOptLifetimes, Ty.subst, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h σ hσ
  case adt => intro _ αs τs ih σ hσ; simp only [Ty.mapOptLifetimes, Ty.subst, List.map_map]; congr 1 <;> [exact List.map_congr_left fun α _ => LftVar.subst_mapFree_erase hσ g α; exact List.map_congr_left fun τ h => ih τ h σ hσ]
  case cons => intro _ _ τs υs ih₁ ih₂ σ hσ; simp only [Ty.mapOptLifetimes, Ty.subst, List.map_map]; congr 1 <;> [exact List.map_congr_left fun τ h => ih₁ τ h σ hσ; exact List.map_congr_left fun τ h => ih₂ τ h σ hσ]
  case fnPtr =>
    intro _ C τs τ ihs ih σ hσ
    have hσ' : ∀ x, σ.shift.lftVars x = none := hσ
    simp only [Ty.mapOptLifetimes, Ty.subst, LftVarConstraint.mapFree, List.map_map, Function.comp_def,
      LftVar.subst_mapFree_erase hσ, ih σ.shift hσ']
    congr 1
    exact List.map_congr_left fun τ h => ihs τ h σ.shift hσ'
  case variants =>
    intro _ τs V ihτ ihV σ hσ
    rw [Ty.mapOptLifetimes_variants, Ty.subst_variants, Ty.subst_variants, Variants.map_optMap_map]
    refine congrArg₂ (Ty.variants _) ?_ ?_
    · rw [List.map_map]; exact List.map_congr_left fun τ h => ihτ τ h σ hσ
    · exact Variants.map_optMap_congr fun υs hυs =>
        List.map_congr_left fun υ hυ => ihV υs hυs υ hυ σ hσ

theorem Ty.skelIn_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (sk : String → Ty) (τ : Ty) :
    (τ.mapOptLifetimes g).skelIn sk = τ.skelIn sk :=
  Ty.subst_mapOptLifetimes_erase g τ _ fun _ => rfl

theorem Ty.atomsIn_mapOptLifetimes {X : Type*} (g : Option Lifetime → Option Lifetime) (f : Option Lifetime → X)
    (va : String → List X) : ∀ τ : Ty, (τ.mapOptLifetimes g).atomsIn f va = τ.atomsIn (f ∘ g) va := by
  apply Ty.induct
  case lit => intros; simp [Ty.mapOptLifetimes, Ty.atomsIn]
  case var => intros; simp [Ty.mapOptLifetimes, Ty.atomsIn]
  case symbolic => intros; simp [Ty.mapOptLifetimes, Ty.atomsIn]
  case mutBorrow => intro _ _ _ ih₁ ih₂; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih₁, ih₂]
  case mutLoan => intro _ _ ih; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih]
  case shrBorrow => intro _ _ ih; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih]
  case shrLoan => intro _ _ ih; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih]
  case box => intro _ ih; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih]
  case bot => intros; simp [Ty.mapOptLifetimes, Ty.atomsIn]
  case resBorrow => intro _ _ _ _ ih₁ ih₂; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp [Ty.mapOptLifetimes, Ty.atomsIn, ih₁, ih₂]
  case tuple => intro τs ih; simp [Ty.mapOptLifetimes, Ty.atomsIn, List.flatMap_map, List.flatMap_congr ih]
  case adt =>
    intro _ _ τs ih
    simp [Ty.mapOptLifetimes, Ty.atomsIn, List.flatMap_map, List.flatMap_congr ih]
    simp [List.map_flatMap, ← List.map_map]
  case cons => intro _ _ _ υs _ ih₂; simp [Ty.mapOptLifetimes, Ty.atomsIn, List.flatMap_map, List.flatMap_congr ih₂]
  case fnPtr =>
    intro _ _ τs τ ihs ih
    simp [Ty.mapOptLifetimes, Ty.atomsIn, List.flatMap_map, List.flatMap_congr ihs, ih, LftVarConstraint.slots,
      LftVarConstraint.mapFree]
    simp [List.map_flatMap, ← List.map_map]
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.mapOptLifetimes_variants]
    simp only [Ty.atomsIn, Variants.atomsIn_eq, List.flatMap_map]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.map_some, Option.getD_some, List.flatMap_map]
        exact List.flatMap_congr (ihV υs hmem)

/-- A type read through a symbol interpretation: every `ifThenElse` replaced by the branch `sym` chooses; the content
    of layout annotations dropped, as in `Ty.eraseLayout`. -/
def Ty.resolve (sym : SymbolicId → Literal.Ty → Literal.Val) : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => if sym s .bool = .bool true then τ₀.resolve sym else τ₁.resolve sym
  | .mutBorrow α τ_p τ_c => .mutBorrow α (τ_p.resolve sym) (τ_c.resolve sym)
  | .mutLoan α τ => .mutLoan α (τ.resolve sym)
  | .shrBorrow α τ => .shrBorrow α (τ.resolve sym)
  | .shrLoan α τ => .shrLoan α (τ.resolve sym)
  | .resBorrow α τ_p β τ_f => .resBorrow α (τ_p.resolve sym) β (τ_f.resolve sym)
  | .resLoan α τ_p τ_c β τ_f => .resLoan α (τ_p.resolve sym) (τ_c.resolve sym) β (τ_f.resolve sym)
  | .box τ => .box (τ.resolve sym)
  | .bot _ => .bot (.tuple [])
  | .tuple τs => .tuple (τs.map (Ty.resolve sym))
  | .adt T αs τs => .adt T αs (τs.map (Ty.resolve sym))
  | .cons T n _ υs => .cons T n [] (υs.map (Ty.resolve sym))
  | .fnPtr n C τs τ => .fnPtr n C (τs.map (Ty.resolve sym)) (τ.resolve sym)
  | .variants T _ V => .variants T [] (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map (Ty.resolve sym)))

theorem Ty.resolve_variants (sym : SymbolicId → Literal.Ty → Literal.Val) (T : String)
    (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).resolve sym =
      .variants T [] (V.map (Option.map (List.map (Ty.resolve sym)))) := by
  simp only [Ty.resolve, Ty.variants.injEq, true_and]
  congr 1; funext υs?; cases υs? <;> rfl

/-- A type read through a symbol interpretation, its layout annotations kept: every `ifThenElse` outside an
    annotation replaced by the branch `sym` chooses. -/
def Ty.resolveIte (sym : SymbolicId → Literal.Ty → Literal.Val) : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => if sym s .bool = .bool true then τ₀.resolveIte sym else τ₁.resolveIte sym
  | .mutBorrow α τ_p τ_c => .mutBorrow α (τ_p.resolveIte sym) (τ_c.resolveIte sym)
  | .mutLoan α τ => .mutLoan α (τ.resolveIte sym)
  | .shrBorrow α τ => .shrBorrow α (τ.resolveIte sym)
  | .shrLoan α τ => .shrLoan α (τ.resolveIte sym)
  | .resBorrow α τ_p β τ_f => .resBorrow α (τ_p.resolveIte sym) β (τ_f.resolveIte sym)
  | .resLoan α τ_p τ_c β τ_f => .resLoan α (τ_p.resolveIte sym) (τ_c.resolveIte sym) β (τ_f.resolveIte sym)
  | .box τ => .box (τ.resolveIte sym)
  | .bot τ => .bot τ
  | .tuple τs => .tuple (τs.map (Ty.resolveIte sym))
  | .adt T αs τs => .adt T αs (τs.map (Ty.resolveIte sym))
  | .cons T n τs υs => .cons T n τs (υs.map (Ty.resolveIte sym))
  | .fnPtr n C τs τ => .fnPtr n C (τs.map (Ty.resolveIte sym)) (τ.resolveIte sym)
  | .variants T τs V => .variants T τs (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map (Ty.resolveIte sym)))

theorem Ty.resolveIte_variants (sym : SymbolicId → Literal.Ty → Literal.Val) (T : String)
    (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).resolveIte sym =
      .variants T τs (V.map (Option.map (List.map (Ty.resolveIte sym)))) := by
  simp only [Ty.resolveIte, Ty.variants.injEq, true_and]
  congr 1; funext υs?; cases υs? <;> rfl

theorem Ty.resolveIte_open (sym : SymbolicId → Literal.Ty → Literal.Val) (βs : List (Option Lifetime)) :
    ∀ (τ : Ty) (k : Nat), (τ.open βs k).resolveIte sym = (τ.resolveIte sym).open βs k := by
  apply Ty.induct
  case ifThenElse => intro _ _ _ ih₁ ih₂ k; simp only [Ty.open, Ty.resolveIte, ih₁, ih₂]; split <;> rfl
  case tuple => intro τs ih k; simp only [Ty.open, Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h k
  case adt => intro _ _ τs ih k; simp only [Ty.open, Ty.resolveIte, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h k
  case cons =>
    intro _ _ _ υs _ ih k; simp only [Ty.open, Ty.resolveIte, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h k
  case fnPtr =>
    intro _ _ τs τ ihs ih k; simp only [Ty.open, Ty.resolveIte, List.map_map, ih]; congr 1
    exact List.map_congr_left fun τ h => ihs τ h (k + 1)
  case variants =>
    intro _ _ V _ ihV k
    rw [Ty.open_variants, Ty.resolveIte_variants, Ty.resolveIte_variants, Ty.open_variants,
      Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ihV υs hυs υ hυ k
  all_goals intros; simp_all [Ty.open, Ty.resolveIte]

section Resolve
variable (sym : SymbolicId → Literal.Ty → Literal.Val)

theorem Ty.resolve_shiftLft : ∀ (τ : Ty) (c : Nat), (τ.shiftLft c).resolve sym = (τ.resolve sym).shiftLft c := by
  apply Ty.induct
  case lit => intros; simp [Ty.shiftLft, Ty.resolve]
  case var => intros; simp [Ty.shiftLft, Ty.resolve]
  case symbolic => intros; simp [Ty.shiftLft, Ty.resolve]
  case mutBorrow => intro _ _ _ ih₁ ih₂ c; simp [Ty.shiftLft, Ty.resolve, ih₁, ih₂]
  case mutLoan => intro _ _ ih c; simp [Ty.shiftLft, Ty.resolve, ih]
  case shrBorrow => intro _ _ ih c; simp [Ty.shiftLft, Ty.resolve, ih]
  case shrLoan => intro _ _ ih c; simp [Ty.shiftLft, Ty.resolve, ih]
  case box => intro _ ih c; simp [Ty.shiftLft, Ty.resolve, ih]
  case bot => intros; simp [Ty.shiftLft, Ty.resolve]
  case resBorrow => intro _ _ _ _ ih₁ ih₂ c; simp [Ty.shiftLft, Ty.resolve, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃ c; simp [Ty.shiftLft, Ty.resolve, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂ c; simp only [Ty.shiftLft, Ty.resolve, ih₁, ih₂]; split <;> rfl
  case tuple => intro τs ih c; simp only [Ty.shiftLft, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h c
  case adt =>
    intro _ _ τs ih c; simp only [Ty.shiftLft, Ty.resolve, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h c
  case cons =>
    intro _ _ τs υs _ ih₂ c; simp only [Ty.shiftLft, Ty.resolve, List.map_map, List.map_nil]; congr 1
    exact List.map_congr_left fun τ h => ih₂ τ h c
  case fnPtr =>
    intro _ _ τs τ ihs ih c; simp only [Ty.shiftLft, Ty.resolve, List.map_map, ih]; congr 1
    exact List.map_congr_left fun τ h => ihs τ h (c + 1)
  case variants =>
    intro _ _ V _ ihV c
    rw [Ty.shiftLft_variants, Ty.resolve_variants, Ty.resolve_variants, Ty.shiftLft_variants,
      List.map_nil, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ihV υs hυs υ hυ c

/-- A substitution with its type images read through `sym`. -/
def Subst.resolve (σ : Subst) : Subst := ⟨σ.lftVars, fun a => (σ.tyVars a).resolve sym⟩

/-- **Reading through `sym` commutes with substitution.** -/
theorem Ty.resolve_subst : ∀ (τ : Ty) (σ : Subst), (τ.subst σ).resolve sym = (τ.resolve sym).subst (σ.resolve sym) := by
  apply Ty.induct
  case lit => intros; simp [Ty.subst, Ty.resolve]
  case var => intros; simp [Ty.subst, Ty.resolve, Subst.resolve]
  case symbolic => intros; simp [Ty.subst, Ty.resolve]
  case mutBorrow => intro _ _ _ ih₁ ih₂ σ; simp [Ty.subst, Ty.resolve, ih₁, ih₂, LftVar.subst, Subst.resolve]
  case mutLoan => intro _ _ ih σ; simp [Ty.subst, Ty.resolve, ih, LftVar.subst, Subst.resolve]
  case shrBorrow => intro _ _ ih σ; simp [Ty.subst, Ty.resolve, ih, LftVar.subst, Subst.resolve]
  case shrLoan => intro _ _ ih σ; simp [Ty.subst, Ty.resolve, ih, LftVar.subst, Subst.resolve]
  case box => intro _ ih σ; simp [Ty.subst, Ty.resolve, ih]
  case bot => intros; simp [Ty.subst, Ty.resolve]
  case resBorrow => intro _ _ _ _ ih₁ ih₂ σ; simp [Ty.subst, Ty.resolve, ih₁, ih₂, LftVar.subst, Subst.resolve]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃ σ; simp [Ty.subst, Ty.resolve, ih₁, ih₂, ih₃, LftVar.subst, Subst.resolve]
  case ifThenElse => intro _ _ _ ih₁ ih₂ σ; simp only [Ty.subst, Ty.resolve, ih₁, ih₂]; split <;> rfl
  case tuple => intro τs ih σ; simp only [Ty.subst, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h σ
  case adt =>
    intro _ _ τs ih σ; simp only [Ty.subst, Ty.resolve, List.map_map]; congr 1
    exact List.map_congr_left fun τ h => ih τ h σ
  case cons =>
    intro _ _ τs υs _ ih₂ σ; simp only [Ty.subst, Ty.resolve, List.map_map, List.map_nil]; congr 1
    exact List.map_congr_left fun τ h => ih₂ τ h σ
  case fnPtr =>
    intro _ _ τs τ ihs ih σ
    have hsh : (σ.shift).resolve sym = (σ.resolve sym).shift := by
      simp only [Subst.resolve, Subst.shift, Ty.resolve_shiftLft]
    simp only [Ty.subst, Ty.resolve, List.map_map, ih, hsh]
    congr 1
    exact List.map_congr_left fun τ h => by rw [Function.comp_apply, Function.comp_apply, ihs τ h σ.shift, hsh]
  case variants =>
    intro _ _ V _ ihV σ
    rw [Ty.subst_variants, Ty.resolve_variants, Ty.resolve_variants, Ty.subst_variants,
      List.map_nil, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ihV υs hυs υ hυ σ

theorem Ty.resolve_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).resolve sym = (τ.resolve sym).mapOptLifetimes g := by
  apply Ty.induct
  case lit => intros; simp [Ty.mapOptLifetimes, Ty.resolve]
  case var => intros; simp [Ty.mapOptLifetimes, Ty.resolve]
  case symbolic => intros; simp [Ty.mapOptLifetimes, Ty.resolve]
  case mutBorrow => intro _ _ _ ih₁ ih₂; simp [Ty.mapOptLifetimes, Ty.resolve, ih₁, ih₂]
  case mutLoan => intro _ _ ih; simp [Ty.mapOptLifetimes, Ty.resolve, ih]
  case shrBorrow => intro _ _ ih; simp [Ty.mapOptLifetimes, Ty.resolve, ih]
  case shrLoan => intro _ _ ih; simp [Ty.mapOptLifetimes, Ty.resolve, ih]
  case box => intro _ ih; simp [Ty.mapOptLifetimes, Ty.resolve, ih]
  case bot => intros; simp [Ty.mapOptLifetimes, Ty.resolve]
  case resBorrow => intro _ _ _ _ ih₁ ih₂; simp [Ty.mapOptLifetimes, Ty.resolve, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃; simp [Ty.mapOptLifetimes, Ty.resolve, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp only [Ty.mapOptLifetimes, Ty.resolve, ih₁, ih₂]; split <;> rfl
  case tuple => intro τs ih; simp only [Ty.mapOptLifetimes, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih
  case adt => intro _ _ τs ih; simp only [Ty.mapOptLifetimes, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left ih
  case cons =>
    intro _ _ τs υs _ ih₂; simp only [Ty.mapOptLifetimes, Ty.resolve, List.map_map, List.map_nil]; congr 1
    exact List.map_congr_left ih₂
  case fnPtr =>
    intro _ _ τs τ ihs ih; simp only [Ty.mapOptLifetimes, Ty.resolve, List.map_map, ih]; congr 1
    exact List.map_congr_left ihs
  case variants =>
    intro _ _ V _ ihV
    rw [Ty.mapOptLifetimes_variants, Ty.resolve_variants, Ty.resolve_variants, Ty.mapOptLifetimes_variants,
      List.map_nil, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)

end Resolve

private theorem subset_foldl_symbolicIds : ∀ (l : List Ty) (acc : Finset SymbolicId),
    acc ⊆ l.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc
  | [], _ => subset_rfl
  | a :: l, acc => Finset.subset_union_left.trans (subset_foldl_symbolicIds l (acc ∪ a.symbolicIds))

private theorem mem_foldl_symbolicIds {x : SymbolicId} {τ : Ty} : ∀ {τs : List Ty} (acc : Finset SymbolicId),
    τ ∈ τs → x ∈ τ.symbolicIds → x ∈ τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc
  | _ :: l, acc, .head _, h => by
    rw [List.foldl_cons]
    exact subset_foldl_symbolicIds l _ (Finset.mem_union_right _ h)
  | _ :: l, acc, .tail _ hm, h => by rw [List.foldl_cons]; exact mem_foldl_symbolicIds _ hm h

/-- `resolve` reads the symbol interpretation only at the symbols of the type. -/
theorem Ty.resolve_congr_sym {sym sym' : SymbolicId → Literal.Ty → Literal.Val} : ∀ τ : Ty,
    (∀ x ∈ τ.symbolicIds, ∀ k, sym' x k = sym x k) → τ.resolve sym' = τ.resolve sym := by
  apply Ty.induct
  case lit => intros; simp [Ty.resolve]
  case var => intros; simp [Ty.resolve]
  case symbolic => intros; simp [Ty.resolve]
  case bot => intros; simp [Ty.resolve]
  case mutBorrow => intro _ _ _ ih₁ ih₂ h; simp only [Ty.resolve, ih₁ fun x hx => h x (by simp [Ty.symbolicIds, hx]), ih₂ fun x hx => h x (by simp [Ty.symbolicIds, hx])]
  case mutLoan => intro _ _ ih h; simp only [Ty.resolve, ih fun x hx => h x (by simpa [Ty.symbolicIds] using hx)]
  case shrBorrow => intro _ _ ih h; simp only [Ty.resolve, ih fun x hx => h x (by simpa [Ty.symbolicIds] using hx)]
  case shrLoan => intro _ _ ih h; simp only [Ty.resolve, ih fun x hx => h x (by simpa [Ty.symbolicIds] using hx)]
  case box => intro _ ih h; simp only [Ty.resolve, ih fun x hx => h x (by simpa [Ty.symbolicIds] using hx)]
  case resBorrow => intro _ _ _ _ ih₁ ih₂ h; simp only [Ty.resolve, ih₁ fun x hx => h x (by simp [Ty.symbolicIds, hx]), ih₂ fun x hx => h x (by simp [Ty.symbolicIds, hx])]
  case resLoan =>
    intro _ _ _ _ _ ih₁ ih₂ ih₃ h
    simp only [Ty.resolve, ih₁ fun x hx => h x (by simp [Ty.symbolicIds, hx]), ih₂ fun x hx => h x (by simp [Ty.symbolicIds, hx]),
      ih₃ fun x hx => h x (by simp [Ty.symbolicIds, hx])]
  case ifThenElse =>
    intro s _ _ ih₁ ih₂ h
    simp only [Ty.resolve, h s (by simp [Ty.symbolicIds]), ih₁ fun x hx => h x (by simp [Ty.symbolicIds, hx]),
      ih₂ fun x hx => h x (by simp [Ty.symbolicIds, hx])]
  case tuple =>
    intro τs ih h; simp only [Ty.resolve]; congr 1
    exact List.map_congr_left fun τ hτ => ih τ hτ fun x hx => h x (by rw [Ty.symbolicIds]; exact mem_foldl_symbolicIds _ hτ hx)
  case adt =>
    intro _ _ τs ih h; simp only [Ty.resolve]; congr 1
    exact List.map_congr_left fun τ hτ => ih τ hτ fun x hx => h x (by rw [Ty.symbolicIds]; exact mem_foldl_symbolicIds _ hτ hx)
  case cons =>
    intro _ _ _ υs _ ih h; simp only [Ty.resolve]; congr 1
    exact List.map_congr_left fun τ hτ => ih τ hτ fun x hx => h x (by rw [Ty.symbolicIds]; exact mem_foldl_symbolicIds _ hτ hx)
  case fnPtr =>
    intro _ _ τs τ ihs ih h
    simp only [Ty.resolve, ih fun x hx => h x (by simp [Ty.symbolicIds, hx])]; congr 1
    exact List.map_congr_left fun τ hτ => ihs τ hτ fun x hx => h x (by
      rw [Ty.symbolicIds]; exact Finset.mem_union_left _ (mem_foldl_symbolicIds _ hτ hx))
  case variants =>
    intro _ _ V _ ihV h
    rw [Ty.resolve_variants, Ty.resolve_variants]
    congr 1
    refine Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ihV υs hυs υ hυ ?_
    intro x hx
    exact h x (Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, υ, hυ, hx⟩)

end BorrowCheck.BC
