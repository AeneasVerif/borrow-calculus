module

public import BorrowCheck.BL.Sem.Mem
public import BorrowCheck.BL.Spec.FromBC
public import BorrowCheck.PL.Logic.Heap
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.CompatClosed
public import Mathlib.Logic.Equiv.List

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

variable [Adts]

open Iris Iris.BI
open BorrowCheck.PL BorrowCheck.PL.Logic
open BorrowCheck.BC (DeclCtx Ty Compat)
open FromBC

/-- A location of PL: a path among the cells of a kind. -/
structure PLoc where
  kind : CellKind
  path : Path

namespace PLoc

def toTup (ℓ : PLoc) : (Nat × List Nat) × (Nat × List Nat) :=
  ((match ℓ.kind.area with | .stack => 0 | .heap => 1 | .tracked => 2, ℓ.kind.tags),
    (ℓ.path.id_block.id, ℓ.path.projs.map fun | .field i => i))

def ofTup (x : (Nat × List Nat) × (Nat × List Nat)) : PLoc :=
  ⟨⟨match x.1.1 with | 0 => .stack | 1 => .heap | _ => .tracked, x.1.2⟩, ⟨⟨x.2.1⟩, x.2.2.map .field⟩⟩

theorem ofTup_toTup (ℓ : PLoc) : ofTup (toTup ℓ) = ℓ := by
  obtain ⟨⟨a, tags⟩, ⟨⟨id⟩, projs⟩⟩ := ℓ
  have : (projs.map fun | .field i => i).map PathElem.field = projs := by
    induction projs with
    | nil => rfl
    | cons e es ih => cases e; simp [ih]
  cases a <;> simp [toTup, ofTup, this]

/-- An address for a location: any injection into the numbers. -/
def addr (ℓ : PLoc) : Nat := Encodable.encode ℓ.toTup

theorem addr_inj : Function.Injective addr :=
  fun ℓ ℓ' h => by
    have := congrArg ofTup (Encodable.encode_injective h)
    rwa [ofTup_toTup, ofTup_toTup] at this

end PLoc

/-- The declarations under which the memory of PL is read. -/
class PLDecls (D : outParam DeclCtx) : Prop where
  wf : D.WellFormed

/-- `v` fits a place of layout `L`: it is compatible with a well-formed type of that layout. -/
def Fits (D : DeclCtx) (v : Value) (L : Layout BC.Shape) : Prop :=
  ∃ τ, v.Compatible D τ ∧ τ.WellFormed D .empty ∧ layoutOf τ = L

section Fits

variable {D : DeclCtx} {v v' : Value} {τ : Ty} {L : Layout BC.Shape}

theorem Fits.compatible (h : Fits D v L) (hτ : τ.WellFormed D .empty) (hL : layoutOf τ = L) :
    v.Compatible D τ := by
  obtain ⟨τ₁, ⟨τ', hl, hc⟩, hw, rfl⟩ := h
  exact ⟨τ', hl, .trans hc ((BC.Compat_iff_shape hw hτ).2 (layoutOf_eq_iff.1 hL.symm))⟩

theorem Fits.valuesCompatible (h : Fits D v L) (h' : Fits D v' L) : ValuesCompatible D v v' := by
  obtain ⟨τ, ⟨τv, hl, hc⟩, hw, hL⟩ := h
  obtain ⟨τv', hl', hc'⟩ := h'.compatible hw hL
  exact ⟨τv, τv', hl, hl', .trans hc (.symm hc')⟩

theorem fits_of_hasLayout (hl : v.HasLayout D τ) (hw : τ.WellFormed D .empty) : Fits D v (layoutOf τ) :=
  ⟨τ, ⟨τ, hl, .refl⟩, hw, rfl⟩

theorem layoutOf_lit (l : BC.Literal.Val) : layoutOf l.toType = .base (.lit l.ty) := by
  cases l <;> simp [layoutOf, Layout.ofShape, Ty.shape, BC.Literal.Val.toType, BC.Literal.Val.ty,
    BC.Literal.Ty.shape]

theorem fits_lit (l : BC.Literal.Val) : Fits D (.lit l) (.base (.lit l.ty)) :=
  layoutOf_lit l ▸ fits_of_hasLayout (by simp [Value.HasLayout, Value.layout]) (.lit rfl)

theorem fits_lit_hasType {c : BC.Literal.Val} {l : BC.Literal.Ty} (h : c.HasType (.lit l)) :
    Fits D (.lit c) (layoutOf (.lit l)) := by
  rcases h with h | h
  · rw [← h, layoutOf_lit]; exact fits_lit c
  · cases h; rw [layoutOf_lit_val, ← BC.Literal.Val.toType, layoutOf_lit]; exact fits_lit c

theorem hasType_of_le {c c' : BC.Literal.Val} (h : c.HasType (.lit (.val c'))) : c = c' := by
  rcases h with h | h
  · cases c <;> simp [BC.Literal.Val.toType, BC.Literal.Val.ty] at h
  · cases h; rfl

theorem fits_tuple_aux : ∀ {vs : List Value} {Ls : List (Layout BC.Shape)}, List.Forall₂ (Fits D) vs Ls →
    ∃ τs' τs, vs.mapM (Value.layout D) = some τs' ∧ List.Forall₂ (Compat D) τs' τs ∧
      (∀ τ ∈ τs, τ.WellFormed D .empty) ∧ τs.map layoutOf = Ls
  | [], [], .nil => ⟨[], [], rfl, .nil, by simp, rfl⟩
  | _ :: _, _ :: _, .cons h t => by
    obtain ⟨τ, ⟨τv, hl, hc⟩, hw, rfl⟩ := h
    obtain ⟨τs', τs, hm, hc', hw', rfl⟩ := fits_tuple_aux t
    refine ⟨τv :: τs', τ :: τs, ?_, .cons hc hc', ?_, rfl⟩
    · simp only [Value.HasLayout] at hl
      simp [List.mapM_cons, hl, hm]
    · simpa using ⟨hw, hw'⟩

theorem Fits.tuple {vs : List Value} {Ls : List (Layout BC.Shape)} (h : List.Forall₂ (Fits D) vs Ls) :
    Fits D (.tuple vs) (.tuple Ls) := by
  obtain ⟨τs', τs, hm, hc, hw, rfl⟩ := fits_tuple_aux h
  refine ⟨.tuple τs, ⟨.tuple τs', by simp [Value.HasLayout, Value.layout, hm],
    .tuple rfl rfl hc.length_eq fun i hi => ?_⟩, .tuple rfl fun i hi => hw _ (List.getElem_mem hi), ?_⟩
  · exact (List.forall₂_iff_get.1 hc).2 i hi (hc.length_eq ▸ hi)
  · simp [layoutOf, Ty.shape]

theorem Fits.unique {L' : Layout BC.Shape} (h : Fits D v L) (h' : Fits D v L') : L = L' := by
  obtain ⟨τ, ⟨τv, hl, hc⟩, -, rfl⟩ := h
  obtain ⟨τ', ⟨τv', hl', hc'⟩, -, rfl⟩ := h'
  obtain rfl : τv = τv' := Option.some.inj (hl.symm.trans hl')
  exact (layoutOf_eq_of_compat hc).symm.trans (layoutOf_eq_of_compat hc')

theorem Fits.tuple_inv {vs : List Value} (h : Fits D (.tuple vs) L) :
    ∃ τs', vs.mapM (Value.layout D) = some τs' ∧ ∃ τ, Compat D (.tuple τs') τ ∧ τ.WellFormed D .empty ∧
      layoutOf τ = L ∧ L = .tuple (τs'.map layoutOf) := by
  obtain ⟨τ, ⟨τv, hl, hc⟩, hw, rfl⟩ := h
  simp only [Value.HasLayout, Value.layout] at hl
  cases hm : vs.mapM (Value.layout D) with
  | none => simp [hm] at hl
  | some τs' =>
    simp only [hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hl
    subst hl
    refine ⟨τs', rfl, τ, hc, hw, rfl, ?_⟩
    rw [← layoutOf_eq_of_compat hc]
    simp [layoutOf, Ty.shape]

theorem Fits.proj [PLDecls D] {vs : List Value} {Ls : List (Layout BC.Shape)} {i : Nat} (hi : i < vs.length)
    (h : Fits D (.tuple vs) (.tuple Ls)) : ∃ L, Ls[i]? = some L ∧ Fits D vs[i] L := by
  obtain ⟨τs', hm, τ, hc, hw, -, hL⟩ := h.tuple_inv
  obtain ⟨hi', hli⟩ := Value.layout_mapM_get hm hi
  have hwi : τs'[i].WellFormed D .empty :=
    Ty.WellFormed.tuple_iff.1 (Compat.wf_bwd hc PLDecls.wf hw) _ (List.getElem_mem hi')
  refine ⟨layoutOf τs'[i], ?_, fits_of_hasLayout hli hwi⟩
  cases hL
  simp [hi']

theorem Fits.adt_iff {T : String} {n : Nat} {τs : List Ty} {vs : List Value} :
    Fits D (.adt T n τs vs) L ↔ Fits D (.adt T n τs []) L := by
  simp only [Fits, Value.Compatible, Value.HasLayout, Value.layout]

theorem Fits.adt_inv [PLDecls D] {T : String} {n : Nat} {τs : List Ty} {vs : List Value}
    (h : Fits D (.adt T n τs vs) L) : ∃ αs : List (Option BC.LftVar), L = layoutOf (.adt T αs τs) ∧
      ∀ τ ∈ τs, τ.WellFormed D .empty := by
  obtain ⟨τ, ⟨τv, hl, hc⟩, hw, rfl⟩ := h
  simp only [Value.HasLayout, Value.layout, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, -, rfl⟩ := hl
  exact ⟨_, (layoutOf_eq_of_compat hc).symm, (Ty.WellFormed.adt_iff.1 (Compat.wf_bwd hc PLDecls.wf hw)).2.1⟩

/-- The layout at a field path crossing the constructors `cs`: by index through a tuple, through the field of the
    crossed constructor of a declared type. -/
inductive LaidAt (D : DeclCtx) : Layout BC.Shape → PathElems → List Nat → Layout BC.Shape → Prop
  | nil {L : Layout BC.Shape} : LaidAt D L [] [] L
  | tuple {Ls : List (Layout BC.Shape)} {L' L : Layout BC.Shape} {i : Nat} {Q : PathElems} {cs : List Nat} :
      Ls[i]? = some L' → LaidAt D L' Q cs L → LaidAt D (.tuple Ls) (.field i :: Q) cs L
  | adt {L₀ L : Layout BC.Shape} {T : String} {T_d : BC.TypeDecl} {αs : List (Option BC.LftVar)} {τs : List Ty}
      {c i : Nat} {f : BC.Field} {Q : PathElems} {cs : List Nat} :
      D.HasTypeDecl T T_d → layoutOf (.adt T αs τs) = L₀ → (T_d.ctor c).fields[i]? = some f →
      LaidAt D (layoutOf (f.type.subst (T_d.substParams T_d.emptyLftArgs τs))) Q cs L →
      LaidAt D L₀ (.field i :: Q) (c :: cs) L

theorem LaidAt.append {L₀ L₁ L : Layout BC.Shape} {P Q : PathElems} {cs cs' : List Nat}
    (h : LaidAt D L₀ P cs L₁) (h' : LaidAt D L₁ Q cs' L) : LaidAt D L₀ (P ++ Q) (cs ++ cs') L := by
  induction h with
  | nil => exact h'
  | tuple hL _ ih => exact .tuple hL (ih h')
  | adt hT hL hf _ ih => exact .adt hT hL hf (ih h')

theorem fits_field [PLDecls D] {T : String} {c : Nat} {τs : List Ty} {vs : List Value} {L₀ : Layout BC.Shape}
    {T_d : BC.TypeDecl} {τs' : List Ty} {i : Nat} {f : BC.Field}
    (hf : Fits D (.adt T c τs vs) L₀) (hl : (Value.adt T c τs vs).Laid D) (hi : i < vs.length)
    (hT : D.HasTypeDecl T T_d) (hsh : τs'.map Ty.shape = τs.map Ty.shape) (hfi : (T_d.ctor c).fields[i]? = some f) :
    Fits D vs[i] (layoutOf (f.type.subst (T_d.substParams T_d.emptyLftArgs τs'))) := by
  obtain ⟨-, -, hwf⟩ := hf.adt_inv
  cases hl with
  | adt hT' hn hlen hfields hcomp _ =>
    obtain rfl := hT.unique hT'
    have hi' : i < (T_d.ctor c).fields.length := hfields ▸ hi
    obtain rfl : (T_d.ctor c).fields[i] = f := by rw [List.getElem?_eq_getElem hi'] at hfi; exact Option.some.inj hfi
    have hk : i < (T_d.fieldTypes c T_d.emptyLftArgs τs).length := by rw [BC.TypeDecl.length_fieldTypes]; exact hi'
    have hw := BC.TypeDecl.fieldTypes_wellFormed_of_args PLDecls.wf hT hlen.symm hwf i hk
    rw [getElem_fieldTypes hk hi'] at hw
    refine ⟨_, hcomp i hi, hw, ?_⟩
    simp only [layoutOf, BC.Ty.subst_substParams]
    rw [BC.Ty.shape_substDecl hsh.symm]

theorem LaidAt.fits [PLDecls D] {L₀ L : Layout BC.Shape} {P : PathElems} {cs : List Nat}
    (h : LaidAt D L₀ P cs L) : ∀ {v₀ v : Value}, Fits D v₀ L₀ → v₀.Laid D → ReadC v₀ P cs v → Fits D v L := by
  induction h with
  | nil => intro v₀ v hf _ hr; cases hr; exact hf
  | tuple hL _ ih =>
    intro v₀ v hf hl hr
    cases hr with
    | fieldTuple hi hr =>
      obtain ⟨L'', hL'', h''⟩ := Fits.proj hi hf
      rw [hL] at hL''
      cases hL''
      cases hl with
      | tuple hs => exact ih h'' (hs _ (List.getElem_mem hi)) hr
    | fieldAdt hi hr =>
      obtain ⟨αs, he, -⟩ := hf.adt_inv
      simp [layoutOf, Ty.shape, Layout.ofShape] at he
  | adt hT hL hfi _ ih =>
    intro v₀ v hf hl hr
    subst hL
    cases hr with
    | fieldTuple hi hr =>
      obtain ⟨_, _, _, _, _, _, he⟩ := Fits.tuple_inv hf
      simp [layoutOf, Ty.shape, Layout.ofShape] at he
    | fieldAdt hi hr =>
      obtain ⟨αs', he, -⟩ := hf.adt_inv
      simp only [layoutOf, Ty.shape, Layout.ofShape, Layout.base.injEq, BC.Shape.adt.injEq] at he
      obtain ⟨rfl, hsh⟩ := he
      have hl' := hl
      cases hl' with
      | adt _ _ _ _ _ hs =>
        exact ih (fits_field hf hl hi hT hsh hfi) (hs _ (List.getElem_mem hi)) hr

theorem LaidAt.of_readC [PLDecls D] {v₀ v : Value} {P : PathElems} {cs : List Nat} (hr : ReadC v₀ P cs v) :
    ∀ {L₀ : Layout BC.Shape}, Fits D v₀ L₀ → v₀.Laid D → ∃ L, LaidAt D L₀ P cs L ∧ Fits D v L := by
  induction hr with
  | empty => intro L₀ hf _; exact ⟨L₀, .nil, hf⟩
  | fieldTuple hi _ ih =>
    intro L₀ hf hl
    obtain ⟨_, _, _, _, _, _, hL₀⟩ := Fits.tuple_inv hf
    subst hL₀
    obtain ⟨L', hL', h'⟩ := Fits.proj hi hf
    cases hl with
    | tuple hs =>
      obtain ⟨L, hL, hv⟩ := ih h' (hs _ (List.getElem_mem hi))
      exact ⟨L, .tuple hL' hL, hv⟩
  | @fieldAdt T n τs vs i _ _ _ hi _ ih =>
    intro L₀ hf hl
    obtain ⟨αs, rfl, -⟩ := hf.adt_inv
    have hl' := hl
    cases hl' with
    | @adt _ _ _ _ T_d hT _ _ hfields _ hs =>
      have hi' : i < (T_d.ctor n).fields.length := hfields ▸ hi
      have hfi : (T_d.ctor n).fields[i]? = some (T_d.ctor n).fields[i] := List.getElem?_eq_getElem hi'
      obtain ⟨L, hL, hv⟩ := ih (fits_field hf hl hi hT rfl hfi) (hs _ (List.getElem_mem hi))
      exact ⟨L, .adt hT rfl hfi hL, hv⟩

end Fits

variable {GF : BundledGFunctors} [PLHeapGS GF]

mutual
/-- `π` holds `v`; a tuple or a constructor application is split into its fields. -/
def spt (k : CellKind) : Value → Path → IProp GF
  | .tuple vs, π => iprop(shapeAt k π (.tuple vs.length) ∗ sfields k vs π 0)
  | .adt T c τs vs, π => iprop(shapeAt k π (.adt T c τs vs.length) ∗ sfields ⟨k.area, k.tags ++ [c]⟩ vs π 0)
  | v, π => pointsTo k π v
def sfields (k : CellKind) : List Value → Path → Nat → IProp GF
  | [], _, _ => iprop(emp)
  | w :: ws, π, i => iprop(spt k w (π ++ [PathElem.field i]) ∗ sfields k ws π (i + 1))
end

variable {k : CellKind}

theorem pointsTo_spt_of {π : Path} {v : Value} (hv : ∀ vs, v ≠ .tuple vs)
    (ha : ∀ T c τs vs, v ≠ .adt T c τs vs := by intro _ _ _ _ h; cases h) :
    pointsTo k π v ⊢ spt (GF := GF) k v π := by
  cases v <;> simp only [spt] <;> first | exact .rfl | exact absurd rfl (hv _) | exact absurd rfl (ha _ _ _ _)

theorem sfields_eq {vs : List Value} {π : Path} {i : Nat} :
    sfields (GF := GF) k vs π i = [∗list] j ↦ w ∈ vs, spt k w (π ++ [PathElem.field (i + j)]) := by
  induction vs generalizing i with
  | nil => rfl
  | cons w ws ih =>
    simp only [sfields, ih]
    congr 1
    refine BigSepL.bigSepL_eq_of_forall_eq fun {j _} => ?_
    rw [Nat.add_assoc, Nat.add_comm 1 j]

theorem spt_tuple {vs : List Value} {π : Path} :
    spt (GF := GF) k (.tuple vs) π =
      iprop(shapeAt k π (.tuple vs.length) ∗ [∗list] i ↦ v ∈ vs, spt k v (π ++ [PathElem.field i])) := by
  rw [spt, sfields_eq]; simp only [Nat.zero_add]

theorem spt_adt {T : String} {c : Nat} {τs : List Ty} {vs : List Value} {π : Path} :
    spt (GF := GF) k (.adt T c τs vs) π =
      iprop(shapeAt k π (.adt T c τs vs.length) ∗
        [∗list] i ↦ v ∈ vs, spt ⟨k.area, k.tags ++ [c]⟩ v (π ++ [PathElem.field i])) := by
  rw [spt, sfields_eq]; simp only [Nat.zero_add]

variable {D : DeclCtx}

/-- A constructor `n` of base layout `b`: the ADT and its type arguments, as `Fits` asks. -/
def IsConOf (D : DeclCtx) (b : BC.Shape) (n : Nat) (T : String) (τs : List Ty) : Prop :=
  Fits D (.adt T n τs []) (.base b)

theorem spt_con_split {b : BC.Shape} {ℓ : PLoc} {T : String} {n : Nat} {τs : List Ty} {vs : List Value}
    (h : IsConOf D b n T τs) :
    spt (GF := GF) ℓ.kind (.adt T n τs vs) ℓ.path ⊢
      iprop((∃ T τs, ⌜IsConOf D b n T τs⌝ ∗ shapeAt ℓ.kind ℓ.path (.adt T n τs vs.length)) ∗
        [∗list] i ↦ v ∈ vs, spt ⟨ℓ.kind.area, ℓ.kind.tags ++ [n]⟩ v (ℓ.path ++ [PathElem.field i])) := by
  rw [spt_adt]
  iintro ⟨Hs, Hf⟩
  iframe Hf
  iexists T, τs
  iframe Hs
  ipureintro
  exact h

theorem spt_con_merge {b : BC.Shape} {ℓ : PLoc} {n : Nat} {vs : List Value} :
    iprop((∃ T τs, ⌜IsConOf D b n T τs⌝ ∗ shapeAt ℓ.kind ℓ.path (.adt T n τs vs.length)) ∗
        [∗list] i ↦ v ∈ vs, spt ⟨ℓ.kind.area, ℓ.kind.tags ++ [n]⟩ v (ℓ.path ++ [PathElem.field i])) ⊢
      ∃ v, ⌜∃ T τs, v = .adt T n τs vs ∧ IsConOf D b n T τs⌝ ∗ spt (GF := GF) ℓ.kind v ℓ.path := by
  iintro ⟨⟨%T, %τs, %h, Hs⟩, Hf⟩
  iexists .adt T n τs vs
  isplitr
  · ipureintro
    exact ⟨T, τs, rfl, h⟩
  rw [spt_adt]
  iframe

/-- A box points to the root of a heap block. -/
def BoxRoot (b : BC.Shape) (ℓ' : PLoc) : Prop := ∀ sh, b = .box sh → ℓ'.kind = .tracked ∧ ℓ'.path.projs = []

theorem pointsTo_merge_build {S : State} {s : Shape} {vs : List Value} {π : Path} {F : IProp GF}
    (hlen : vs.length = s.arity)
    (hF : stateInterp D S ∗ F ⊢
      |==> (stateInterp D S ∗ [∗list] j ↦ w ∈ vs, pointsTo (childKind k s) (π ++ [PathElem.field (0 + j)]) w)) :
    stateInterp D S ∗ (shapeAt k π s ∗ F) ⊢ |==> (stateInterp D S ∗ pointsTo k π (s.build vs)) := by
  iintro ⟨HS, Hsh, Hf⟩
  imod hF $$ [HS Hf] with ⟨HS, Hf⟩
  · iframe
  simp only [Nat.zero_add]
  have hm : ⊢@{IProp GF} stateInterp D S -∗ shapeAt k π s -∗
      ([∗list] j ↦ w ∈ vs, pointsTo (childKind k s) (π ++ [PathElem.field j]) w) ==∗
      stateInterp D S ∗ pointsTo k π (s.build vs) := pointsTo_merge hlen
  iapply hm $$ HS Hsh Hf

theorem pointsTo_split_build {S : State} {s : Shape} {vs : List Value} {π : Path} {F : IProp GF}
    (hlen : vs.length = s.arity)
    (hF : stateInterp D S ∗ ([∗list] j ↦ w ∈ vs, pointsTo (childKind k s) (π ++ [PathElem.field (0 + j)]) w) ⊢
      |==> (stateInterp D S ∗ F)) :
    stateInterp D S ∗ pointsTo k π (s.build vs) ⊢ |==> (stateInterp D S ∗ (shapeAt k π s ∗ F)) := by
  iintro ⟨HS, Hpt⟩
  have hm : ⊢@{IProp GF} stateInterp D S -∗ pointsTo k π (s.build vs) ==∗
      stateInterp D S ∗ shapeAt k π s ∗
        [∗list] j ↦ w ∈ vs, pointsTo (childKind k s) (π ++ [PathElem.field j]) w :=
    pointsTo_split hlen
  imod hm $$ HS Hpt with ⟨HS, Hsh, Hf⟩
  have he : ([∗list] j ↦ w ∈ vs, pointsTo (GF := GF) (childKind k s) (π ++ [PathElem.field j]) w) ⊢
      [∗list] j ↦ w ∈ vs, pointsTo (childKind k s) (π ++ [PathElem.field (0 + j)]) w := by
    simp only [Nat.zero_add]; exact .rfl
  imod hF $$ [HS Hf] with ⟨HS, Hf⟩
  · iframe HS
    iapply he $$ Hf
  imodintro
  iframe

theorem shapeAt_readC_build {S : State} {s : Shape} {vs : List Value} {π : Path} {F : IProp GF}
    (hlen : vs.length = s.arity)
    (hF : ⊢@{IProp GF} stateInterp D S -∗ F -∗
      ⌜∀ j (hj : j < vs.length), StateReadC S (π ++ [PathElem.field (0 + j)]) (childKind k s).tags vs[j]⌝) :
    ⊢@{IProp GF} stateInterp D S -∗ shapeAt k π s ∗ F -∗ ⌜StateReadC S π k.tags (s.build vs)⌝ := by
  iintro HS ⟨Hsh, Hf⟩
  icases +keep shapeAt_readC $$ HS Hsh with %h₁
  icases hF $$ HS Hf with %h₂
  ipureintro
  obtain ⟨v', ⟨v₀, hl, hv'⟩, hs⟩ := h₁
  obtain ⟨ws, rfl, hlen'⟩ := shapeOf_eq_some hs
  have hws : ws = vs := List.ext_getElem (hlen'.trans hlen.symm) fun j hj hj' => by
    have hr : StateReadC S (π ++ [PathElem.field j]) (childKind k s).tags ws[j] := ⟨v₀, hl, hv'.build_field hj⟩
    exact (hr.deterministic (by simpa using h₂ j hj')).2
  subst hws
  exact ⟨v₀, hl, hv'⟩

mutual
/-- Under the state interpretation, a split value merges back into one points-to. -/
theorem spt_pointsTo {S : State} {k : CellKind} : ∀ (v : Value) (π : Path),
    stateInterp D S ∗ spt (GF := GF) k v π ⊢ |==> (stateInterp D S ∗ pointsTo k π v)
  | .tuple vs, π => by
    simp only [spt]
    exact pointsTo_merge_build (s := .tuple vs.length) rfl (sfields_pointsTo vs π 0)
  | .adt T c τs vs, π => by
    simp only [spt]
    exact pointsTo_merge_build (s := .adt T c τs vs.length) rfl (sfields_pointsTo vs π 0)
  | .lit _, _ | .bot _, _ | .ptr .., _ | .fnPtr .., _ => by
    simp only [spt]
    iintro H
    imodintro
    iexact H
/-- The same for the fields from `i` on. -/
theorem sfields_pointsTo {S : State} {k : CellKind} : ∀ (vs : List Value) (π : Path) (i : Nat),
    stateInterp D S ∗ sfields (GF := GF) k vs π i ⊢
      |==> (stateInterp D S ∗ [∗list] j ↦ w ∈ vs, pointsTo k (π ++ [PathElem.field (i + j)]) w)
  | [], _, _ => by
    simp only [sfields]
    iintro ⟨HS, -⟩
    imodintro
    iframe
    iempintro
  | w :: ws, π, i => by
    simp only [sfields]
    iintro ⟨HS, Ht, Hf⟩
    imod spt_pointsTo w _ $$ [HS Ht] with ⟨HS, Ht⟩
    · iframe
    imod sfields_pointsTo ws π (i + 1) $$ [HS Hf] with ⟨HS, Hf⟩
    · iframe
    have he : ([∗list] j ↦ w ∈ ws, pointsTo (GF := GF) k (π ++ [PathElem.field (i + 1 + j)]) w) ⊢
        [∗list] j ↦ w ∈ ws, pointsTo k (π ++ [PathElem.field (i + (j + 1))]) w := by
      rw [BigSepL.bigSepL_eq_of_forall_eq fun {j _} => by rw [Nat.add_assoc, Nat.add_comm 1 j]]
    imodintro
    iframe HS
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ht]
    · iexact Ht
    · iapply he $$ Hf
end

mutual
/-- Under the state interpretation, a points-to splits along the tuples and constructors of its value. -/
theorem pointsTo_spt {S : State} {k : CellKind} : ∀ (v : Value) (π : Path),
    stateInterp D S ∗ pointsTo k π v ⊢ |==> (stateInterp D S ∗ spt (GF := GF) k v π)
  | .tuple vs, π => by
    simp only [spt]
    exact pointsTo_split_build (s := .tuple vs.length) rfl (pointsTo_sfields vs π 0)
  | .adt T c τs vs, π => by
    simp only [spt]
    exact pointsTo_split_build (s := .adt T c τs vs.length) rfl (pointsTo_sfields vs π 0)
  | .lit _, _ | .bot _, _ | .ptr .., _ | .fnPtr .., _ => by
    simp only [spt]
    iintro H
    imodintro
    iexact H
/-- The same for the fields from `i` on. -/
theorem pointsTo_sfields {S : State} {k : CellKind} : ∀ (vs : List Value) (π : Path) (i : Nat),
    stateInterp D S ∗ ([∗list] j ↦ w ∈ vs, pointsTo k (π ++ [PathElem.field (i + j)]) w) ⊢
      |==> (stateInterp D S ∗ sfields (GF := GF) k vs π i)
  | [], _, _ => by
    simp only [sfields]
    iintro ⟨HS, -⟩
    imodintro
    iframe
  | w :: ws, π, i => by
    simp only [sfields]
    iintro ⟨HS, Hf⟩
    icases BigSepL.bigSepL_cons.1 $$ Hf with ⟨Ht, Hf⟩
    have he : ([∗list] j ↦ w ∈ ws, pointsTo (GF := GF) k (π ++ [PathElem.field (i + (j + 1))]) w) ⊢
        [∗list] j ↦ w ∈ ws, pointsTo k (π ++ [PathElem.field (i + 1 + j)]) w := by
      rw [BigSepL.bigSepL_eq_of_forall_eq fun {j _} => by rw [Nat.add_comm j 1, ← Nat.add_assoc]]
    imod pointsTo_spt w _ $$ [HS Ht] with ⟨HS, Ht⟩
    · iframe
    imod pointsTo_sfields ws π (i + 1) $$ [HS Hf] with ⟨HS, Hf⟩
    · iframe HS
      iapply he $$ Hf
    imodintro
    iframe
end

mutual
/-- A split value is read whole from the state. -/
theorem spt_readC {S : State} {k : CellKind} : ∀ (v : Value) (π : Path),
    ⊢@{IProp GF} stateInterp D S -∗ spt k v π -∗ ⌜StateReadC S π k.tags v⌝
  | .tuple vs, π => by
    simp only [spt]
    exact shapeAt_readC_build (s := .tuple vs.length) rfl (sfields_readC vs π 0)
  | .adt T c τs vs, π => by
    simp only [spt]
    exact shapeAt_readC_build (s := .adt T c τs vs.length) rfl (sfields_readC vs π 0)
  | .lit _, _ | .bot _, _ | .ptr .., _ | .fnPtr .., _ => by
    simp only [spt]
    exact pointsTo_readC
/-- The same for the fields from `i` on. -/
theorem sfields_readC {S : State} {k : CellKind} : ∀ (vs : List Value) (π : Path) (i : Nat),
    ⊢@{IProp GF} stateInterp D S -∗ sfields k vs π i -∗
      ⌜∀ j (hj : j < vs.length), StateReadC S (π ++ [PathElem.field (i + j)]) k.tags vs[j]⌝
  | [], _, _ => by
    iintro _ _
    ipureintro
    intro j hj
    simp at hj
  | w :: ws, π, i => by
    simp only [sfields]
    iintro HS ⟨Ht, Hf⟩
    icases +keep spt_readC w _ $$ HS Ht with %h₁
    icases sfields_readC ws π (i + 1) $$ HS Hf with %h₂
    ipureintro
    intro j hj
    cases j with
    | zero => simpa using h₁
    | succ j =>
      have := h₂ j (by simpa using hj)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this
end

theorem pl_pt_reads {S : State} {ℓ : PLoc} {v : Value} :
    stateInterp D S ∗ spt (GF := GF) ℓ.kind v ℓ.path ⊢ ⌜StateReadC S ℓ.path ℓ.kind.tags v⌝ := by
  iintro ⟨HS, Hp⟩
  icases spt_readC v ℓ.path $$ HS Hp with %h
  ipureintro; exact h

theorem pl_node_reads {S : State} {ℓ : PLoc} {n : Nat} :
    stateInterp D S ∗ shapeAt (GF := GF) ℓ.kind ℓ.path (.tuple n) ⊢
      ⌜∃ vs : List Value, vs.length = n ∧ StateReadC S ℓ.path ℓ.kind.tags (.tuple vs)⌝ := by
  iintro ⟨HS, Hs⟩
  icases shapeAt_readC $$ HS Hs with %h
  ipureintro
  obtain ⟨v, hv, hs⟩ := h
  obtain ⟨vs, rfl, hl⟩ := shapeOf_eq_some hs
  exact ⟨vs, hl, hv⟩

theorem pl_cnode_reads {S : State} {ℓ : PLoc} {b : BC.Shape} {n m : Nat} :
    stateInterp D S ∗ iprop(∃ T τs, ⌜IsConOf D b n T τs⌝ ∗ shapeAt (GF := GF) ℓ.kind ℓ.path (.adt T n τs m)) ⊢
      ⌜∃ v vs, vs.length = m ∧ (∃ T τs, v = .adt T n τs vs ∧ IsConOf D b n T τs) ∧
        StateReadC S ℓ.path ℓ.kind.tags v⌝ := by
  iintro ⟨HS, %T, %τs, %hc, Hs⟩
  icases shapeAt_readC $$ HS Hs with %h
  ipureintro
  obtain ⟨v, hv, hs⟩ := h
  obtain ⟨vs, rfl, hl⟩ := shapeOf_eq_some hs
  exact ⟨_, vs, hl, ⟨T, τs, rfl, hc⟩, hv⟩

instance plLocGeom : LocGeom PLoc where
  field ℓ i := ⟨ℓ.kind, ℓ.path ++ [PathElem.field i]⟩
  cfield ℓ n i := ⟨⟨ℓ.kind.area, ℓ.kind.tags ++ [n]⟩, ℓ.path ++ [PathElem.field i]⟩
  addr := PLoc.addr
  addr_inj := PLoc.addr_inj
  nonempty := ⟨PLoc.ofTup default⟩

/-- The memory of PL: cells of any kind, whose contents fit their layouts. -/
instance plMem [PLDecls D] : Mem GF PLoc Value BC.Shape where
  pt ℓ v := spt ℓ.kind v ℓ.path
  Fits := Fits D
  IsPtr v b ℓ' L := ∃ τ τ', v = .ptr ℓ'.path τ ∧ Fits D v (.ptr b L) ∧ IsPointerOf D τ τ' ∧
    τ'.WellFormed D .empty ∧ layoutOf τ' = L ∧ BoxRoot b ℓ'
  tup := .tuple
  node ℓ n := shapeAt ℓ.kind ℓ.path (.tuple n)
  pt_tup' := by intros; rw [spt_tuple]; exact .rfl
  fits_ptr := fun ⟨_, _, _, h, _⟩ => h
  fits_tup := Fits.tuple
  laid ℓ L := iprop(∃ τ₀, blockLayout ℓ.path.id_block τ₀ ∗ ⌜LaidAt D (layoutOf τ₀) ℓ.path.projs ℓ.kind.tags L⌝)
  laid_persistent _ _ := by infer_instance
  IsCon v b n vs := ∃ T τs, v = .adt T n τs vs ∧ IsConOf D b n T τs
  cnode ℓ b n m := iprop(∃ T τs, ⌜IsConOf D b n T τs⌝ ∗ shapeAt ℓ.kind ℓ.path (.adt T n τs m))
  pt_con' := fun ⟨_, _, he, h⟩ => he ▸ spt_con_split h
  con_pt' := spt_con_merge
  fits_con := fun ⟨_, _, he, h⟩ => he ▸ Fits.adt_iff.2 h
  St := State
  state S := stateInterp D S
  reads S ℓ v := StateReadC S ℓ.path ℓ.kind.tags v
  pt_reads := pl_pt_reads
  node_reads := pl_node_reads
  cnode_reads := pl_cnode_reads
  reads_det h h' := (StateReadC.deterministic h h').2
  isBox b := match b with | .box _ => true | _ => false
  blk ℓ := iprop(⌜ℓ.kind = .tracked ∧ ℓ.path.projs = []⌝ ∗ allocTok ℓ.path.id_block)
  blk_reads {S ℓ} := by
    iintro ⟨HS, %⟨hk, hp⟩, Ht⟩
    icases allocTok_read $$ HS Ht with %⟨v, hv⟩
    ipureintro
    refine ⟨v, v, hv, ?_⟩
    obtain ⟨⟨a, t⟩, ⟨id, P⟩⟩ := ℓ
    simp only at hk hp
    subst hp; cases hk
    exact .empty
  laid_fits {S ℓ L} := by
    iintro ⟨HS, %τ₀, Hb, %hat⟩
    icases +keep stateInterp_laid $$ HS with %hS
    iintro %v %hr
    obtain ⟨v₀, hl, hrc⟩ := hr
    icases blockLayout_compat hl $$ [HS Hb] with %⟨hw, hc⟩
    · iframe
    ipureintro
    exact hat.fits ⟨τ₀, hc, hw, rfl⟩ (hS _ _ hl) hrc
  reads_field' {S ℓ vs i} hi h := by
    show StateReadC S (ℓ.path ++ [PathElem.field i]) ℓ.kind.tags vs[i]
    simpa using h.append (.fieldTuple hi .empty)
  reads_cfield' hi hc h := by
    obtain ⟨_, _, rfl, _⟩ := hc
    exact h.append (.fieldAdt hi .empty)
  laid_field' {ℓ Ls i} hi := by
    iintro ⟨%τ₀, Hb, %hat⟩
    iexists τ₀
    iframe Hb
    ipureintro
    show LaidAt D (layoutOf τ₀) (ℓ.path.projs ++ [PathElem.field i]) ℓ.kind.tags Ls[i]
    simpa using hat.append (cs' := []) (.tuple (List.getElem?_eq_getElem hi) .nil)
  ConLay b c i L := ∃ (T : String) (T_d : BC.TypeDecl) (αs : List (Option BC.LftVar)) (τs : List Ty) (f : BC.Field),
    D.HasTypeDecl T T_d ∧ layoutOf (.adt T αs τs) = .base b ∧ (T_d.ctor c).fields[i]? = some f ∧
      L = layoutOf (f.type.subst (T_d.substParams T_d.emptyLftArgs τs))
  laid_cfield' {ℓ b c i L} h := by
    obtain ⟨T, T_d, αs, τs, f, hT, hL, hf, rfl⟩ := h
    iintro ⟨%τ₀, Hb, %hat⟩
    iexists τ₀
    iframe Hb
    ipureintro
    show LaidAt D (layoutOf τ₀) (ℓ.path.projs ++ [PathElem.field i]) (ℓ.kind.tags ++ [c]) _
    exact hat.append (.adt hT hL hf .nil)

variable [PLDecls D] {ℓ ℓ' : PLoc} {L : Layout BC.Shape} {b : BC.Shape}

theorem plMem_cell : Mem.cell (GF := GF) ℓ L = iprop(∃ v, spt ℓ.kind v ℓ.path ∗ ⌜Fits D v L⌝) := rfl
theorem plMem_ptr : Mem.ptr (GF := GF) ℓ b ℓ' L =
    iprop(∃ v, spt ℓ.kind v ℓ.path ∗ ⌜∃ τ τ', v = .ptr ℓ'.path τ ∧ Fits D v (.ptr b L) ∧
      IsPointerOf D τ τ' ∧ τ'.WellFormed D .empty ∧ layoutOf τ' = L ∧ BoxRoot b ℓ'⌝ ∗ Mem.laid ℓ' L) := rfl
theorem plMem_laid : Mem.laid (GF := GF) ℓ L = iprop(∃ τ₀, blockLayout ℓ.path.id_block τ₀ ∗
    ⌜LaidAt D (layoutOf τ₀) ℓ.path.projs ℓ.kind.tags L⌝) := rfl

theorem ptr_iff : Mem.ptr (GF := GF) ℓ b ℓ' L ⊣⊢
    ∃ τ τ', pointsTo ℓ.kind ℓ.path (.ptr ℓ'.path τ) ∗
      ⌜Fits D (.ptr ℓ'.path τ) (.ptr b L) ∧ IsPointerOf D τ τ' ∧ τ'.WellFormed D .empty ∧ layoutOf τ' = L ∧
        BoxRoot b ℓ'⌝ ∗ Mem.laid ℓ' L := by
  rw [plMem_ptr]
  constructor
  · iintro ⟨%v, Hv, %⟨τ, τ', hv, h⟩, Hl⟩
    subst hv
    iexists τ, τ'
    simp only [spt]
    iframe Hv Hl
    ipureintro
    exact h
  · iintro ⟨%τ, %τ', Hv, %h, Hl⟩
    iexists .ptr ℓ'.path τ
    simp only [spt]
    iframe Hv Hl
    ipureintro
    exact ⟨τ, τ', rfl, h⟩

/-- Under the state interpretation, a cell holds one points-to of a value that fits its layout. -/
theorem cell_pointsTo {S : State} :
    stateInterp D S ∗ Mem.cell (GF := GF) ℓ L ⊢
      |==> (stateInterp D S ∗ ∃ v, pointsTo ℓ.kind ℓ.path v ∗ ⌜Fits D v L⌝) := by
  rw [plMem_cell]
  iintro ⟨HS, %v, Ht, %hv⟩
  imod spt_pointsTo v ℓ.path $$ [HS Ht] with ⟨HS, Hpt⟩
  · iframe
  imodintro
  iframe HS
  iexists v
  iframe Hpt
  ipureintro
  exact hv

theorem pointsTo_cell {v : Value} (hv : ∀ vs, v ≠ .tuple vs) (h : Fits D v L)
    (ha : ∀ T c τs vs, v ≠ .adt T c τs vs := by intro _ _ _ _ h; cases h) :
    pointsTo ℓ.kind ℓ.path v ⊢ Mem.cell (GF := GF) ℓ L :=
  (sep_emp.mpr.trans (sep_mono (pointsTo_spt_of hv ha) (pure_intro h))).trans
    (exists_intro (Ψ := fun v => iprop(spt (GF := GF) ℓ.kind v ℓ.path ∗ ⌜Fits D v L⌝)) v)

/-- Whoever knows the layout of a place knows that its current value, read through the constructors of its
    kind, fits it. -/
theorem laid_fits {S : State} :
    ⊢@{IProp GF} stateInterp D S -∗ Mem.laid ℓ L -∗ ⌜∀ v, StateReadC S ℓ.path ℓ.kind.tags v → Fits D v L⌝ := by
  rw [plMem_laid]
  iintro HS ⟨%τ₀, Hb, %hat⟩
  icases +keep stateInterp_laid $$ HS with %hS
  iintro %v %hr
  obtain ⟨v₀, hl, hrc⟩ := hr
  icases blockLayout_compat hl $$ [HS Hb] with %⟨hw, hc⟩
  · iframe
  ipureintro
  exact hat.fits ⟨τ₀, hc, hw, rfl⟩ (hS _ _ hl) hrc

/-- A place whose value, read through the constructors of its kind, fits `L` has the layout `L`. -/
theorem laid_of_readC {S : State} {v : Value} (hr : StateReadC S ℓ.path ℓ.kind.tags v) (hv : Fits D v L) :
    stateInterp D S ⊢@{IProp GF} stateInterp D S ∗ Mem.laid ℓ L := by
  obtain ⟨v₀, hl, hrc⟩ := hr
  iintro HS
  icases +keep stateInterp_laid $$ HS with %hS
  icases +keep blockLayout_get (D := D) (Heap.mem_dom_of_lookup hl) $$ HS with ⟨%τ₀, #Hb⟩
  icases +keep blockLayout_compat (D := D) (τ := τ₀) hl $$ [HS Hb] with %⟨hw, hc⟩
  · iframe HS
    iexact Hb
  obtain ⟨L', hat, hL'⟩ := LaidAt.of_readC hrc (⟨τ₀, hc, hw, rfl⟩ : Fits D v₀ (layoutOf τ₀)) (hS _ _ hl)
  obtain rfl := Fits.unique hL' hv
  iframe HS
  rw [plMem_laid]
  iexists τ₀
  iframe Hb
  ipureintro
  exact hat

/-- A place whose value we hold has the layout that value fits. -/
theorem laid_of_pt {S : State} {v : Value} (hv : Fits D v L) :
    stateInterp D S ∗ Mem.pt ℓ v ⊢@{IProp GF} stateInterp D S ∗ Mem.pt ℓ v ∗ Mem.laid ℓ L := by
  show iprop(stateInterp D S ∗ spt ℓ.kind v ℓ.path) ⊢ iprop(stateInterp D S ∗ spt ℓ.kind v ℓ.path ∗ _)
  iintro ⟨HS, Hv⟩
  icases +keep spt_readC v ℓ.path $$ HS Hv with %hr
  icases laid_of_readC hr hv $$ HS with ⟨HS, Hl⟩
  iframe

theorem ptr_deref {S : State} {ℓ₁ : PLoc} :
    ⊢@{IProp GF} stateInterp D S -∗ Mem.ptr ℓ b ℓ₁ L -∗
      ⌜∃ τ τ', StateReadC S ℓ.path ℓ.kind.tags (.ptr ℓ₁.path τ) ∧ IsPointerOf D τ τ' ∧
        ∀ v_b, StateReadC S ℓ₁.path ℓ₁.kind.tags v_b → v_b.Compatible D τ'⌝ := by
  iintro HS Hp
  icases ptr_iff.1 $$ Hp with ⟨%τ, %τ', Hp, %⟨-, hp, hw, hL, -⟩, Hl⟩
  icases +keep pointsTo_readC $$ HS Hp with %hr
  icases laid_fits $$ HS Hl with %hf
  ipureintro
  exact ⟨τ, τ', hr, hp, fun v_b h => (hf v_b h).compatible hw hL⟩

/-- A pointer tag is a box exactly when it is not a reference kind. -/
theorem plMem_isBox (b : BC.Shape) :
    Mem.isBox (GF := GF) (Loc := PLoc) (Val := Value) b = !Leaf.isRef (K := FromBC.BCLeaf) b := by
  cases b <;> rfl

end BorrowCheck.BL

end
