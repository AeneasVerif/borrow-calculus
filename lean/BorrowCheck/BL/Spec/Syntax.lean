module

public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace BorrowCheck.BL

universe u v w

/-- The layout of a place: what kind of cells it is made of, whoever holds them. -/
inductive Layout (B : Type v) where
  | base (b : B)
  | ptr (b : B) (L : Layout B)
  | tuple (Ls : List (Layout B))

/-- A pointer node: the exact witness of a pointer value (`decl k`, the code of a function item) or a pointer type
    (`ty k`, a code); the node's atoms are those of the code. -/
inductive FnNode (K : Type w) where
  | decl (k : K)
  | ty (k : K)
  deriving DecidableEq

mutual
/-- What one party holds of a place over time. `life π a σ` is `[π]_a σ`. -/
inductive Share (A : Type u) (K : Type w) (B : Type v) where
  | val (k : K)
  | empty (L : Layout B)
  | tuple (σs : List (Share A K B))
  | variant (b : B) (alts : List (Nat × List (Share A K B)))
  | ptr (b : B) (σ : Share A K B)
  | none (L : Layout B)
  | life (π : Access A K B) (a : A) (σ : Share A K B)
  | pin (x : Nat) (σ : Share A K B)
  /-- A declared type `b` at the atoms `as` and the type arguments `σs`. -/
  | nom (b : B) (k : K) (as : List A) (σs : List (Share A K B))
  /-- A function pointer of shape `b`: the node `n` at the atoms `as`; opaque. -/
  | fn (n : FnNode K) (as : List A) (b : B)
  /-- A concrete existential packing of witness atoms `as` around `σ`. -/
  | ex (as : List A) (σ : Share A K B)

/-- What one party may do during a life. `show`: the lender's, who shows its content read-only.
    `read T`: the reader's, who may read `T`. -/
inductive Access (A : Type u) (K : Type w) (B : Type v) where
  | none
  /-- Content `C`, promise `P`; the continuation is `none L` (a mutable borrow) or a loan
      `life none b T` (the owner of a two-phase borrow). -/
  | edit (C P : Share A K B)
  | «show»
  | read (T : Share A K B)
end

section ShareMapDef
variable {A A' : Type} {K : Type w} {B : Type v} (ρ : A → A')

mutual
/-- Renaming of atoms. -/
def Share.map : Share A K B → Share A' K B
  | .val k => .val k
  | .empty L => .empty L
  | .tuple σs => .tuple (Share.maps σs)
  | .variant b alts => .variant b (Share.mapAlts alts)
  | .ptr b σ => .ptr b σ.map
  | .none L => .none L
  | .life π a σ => .life π.map (ρ a) σ.map
  | .pin x σ => .pin x σ.map
  | .nom b kc as σs => .nom b kc (as.map ρ) (Share.maps σs)
  | .fn n as b => .fn n (as.map ρ) b
  | .ex as σ => .ex (as.map ρ) σ.map

def Access.map : Access A K B → Access A' K B
  | .none => .none
  | .edit C P => .edit C.map P.map
  | .show => .show
  | .read T => .read T.map

def Share.maps : List (Share A K B) → List (Share A' K B)
  | [] => []
  | σ :: σs => σ.map :: Share.maps σs

def Share.mapAlts : List (Nat × List (Share A K B)) → List (Nat × List (Share A' K B))
  | [] => []
  | (n, σs) :: alts => (n, Share.maps σs) :: Share.mapAlts alts
end

end ShareMapDef

section ShareMapBasic
variable {A A' A'' : Type} {K : Type w} {B : Type v}

namespace Share
@[simp] theorem maps_eq (ρ : A → A') : ∀ σs : List (Share A K B), maps ρ σs = σs.map (map ρ)
  | [] => rfl
  | σ :: σs => by simp [maps, maps_eq ρ σs]

@[simp] theorem mapAlts_eq (ρ : A → A') : ∀ alts : List (Nat × List (Share A K B)),
    mapAlts ρ alts = alts.map fun a => (a.1, a.2.map (map ρ))
  | [] => rfl
  | (n, σs) :: alts => by simp [mapAlts, mapAlts_eq ρ alts]
end Share

mutual
@[simp] theorem Share.map_id : ∀ σ : Share A K B, σ.map id = σ
  | .tuple σs => by simp only [Share.map, Share.tuple.injEq]; exact Share.maps_id σs
  | .variant _ alts => by simp only [Share.map, Share.variant.injEq, true_and]; exact Share.mapAlts_id alts
  | .ptr _ σ => by simp [Share.map, σ.map_id]
  | .life π a σ => by simp [Share.map, π.map_id, σ.map_id]
  | .pin _ σ => by simp [Share.map, σ.map_id]
  | .val _ | .empty _ | .none _ | .fn _ _ _ => by simp [Share.map]
  | .nom _ _ _ σs => by simp only [Share.map, List.map_id, Share.nom.injEq, true_and]; exact Share.maps_id σs
  | .ex _ σ => by simp [Share.map, σ.map_id]

@[simp] theorem Access.map_id : ∀ π : Access A K B, π.map id = π
  | .none => by simp [Access.map]
  | .edit C P => by simp [Access.map, C.map_id, P.map_id]
  | .show => by simp [Access.map]
  | .read T => by simp [Access.map, T.map_id]

theorem Share.maps_id : ∀ σs : List (Share A K B), Share.maps id σs = σs
  | [] => rfl
  | σ :: σs => by simp only [Share.maps, σ.map_id, Share.maps_id σs]

theorem Share.mapAlts_id : ∀ alts : List (Nat × List (Share A K B)), Share.mapAlts id alts = alts
  | [] => rfl
  | (_, σs) :: alts => by simp only [Share.mapAlts, Share.maps_id σs, Share.mapAlts_id alts]
end

mutual
theorem Share.map_comp (g : A → A') (h : A' → A'') :
    ∀ σ : Share A K B, (σ.map g).map h = σ.map (h ∘ g)
  | .val _ | .empty _ | .none _ => rfl
  | .fn _ _ _ => by simp [Share.map]
  | .tuple σs => by simp only [Share.map, Share.tuple.injEq]; exact Share.maps_comp g h σs
  | .variant _ alts => by simp only [Share.map, Share.variant.injEq, true_and]; exact Share.mapAlts_comp g h alts
  | .ptr _ σ => by simp [Share.map, Share.map_comp g h σ]
  | .life π a σ => by simp [Share.map, Access.map_comp g h π, Share.map_comp g h σ]
  | .pin _ σ => by simp [Share.map, Share.map_comp g h σ]
  | .nom _ _ _ σs => by simp only [Share.map, List.map_map, Share.nom.injEq, true_and]; exact Share.maps_comp g h σs
  | .ex _ σ => by simp [Share.map, Share.map_comp g h σ]

theorem Access.map_comp (g : A → A') (h : A' → A'') :
    ∀ π : Access A K B, (π.map g).map h = π.map (h ∘ g)
  | .none | .show => rfl
  | .edit C P => by simp [Access.map, Share.map_comp g h C, Share.map_comp g h P]
  | .read T => by simp [Access.map, Share.map_comp g h T]

theorem Share.maps_comp (g : A → A') (h : A' → A'') :
    ∀ σs : List (Share A K B), Share.maps h (Share.maps g σs) = Share.maps (h ∘ g) σs
  | [] => rfl
  | σ :: σs => by simp only [Share.maps, Share.map_comp g h σ, Share.maps_comp g h σs]

theorem Share.mapAlts_comp (g : A → A') (h : A' → A'') :
    ∀ alts : List (Nat × List (Share A K B)), Share.mapAlts h (Share.mapAlts g alts) = Share.mapAlts (h ∘ g) alts
  | [] => rfl
  | (_, σs) :: alts => by simp only [Share.mapAlts, Share.maps_comp g h σs, Share.mapAlts_comp g h alts]
end

end ShareMapBasic

/-- One constructor alternative of a nominal type: constructor index `tag`, number of existential
    lifetimes `exCount`, and field shares parameterized by bound existential atoms `Fin exCount`
    and ambient atoms `A`. -/
structure NomAlt (A : Type) (K : Type w) (B : Type v) where
  tag : Nat
  exCount : Nat
  fields : List (Share (Fin exCount ⊕ A) K B)

namespace NomAlt
variable {A A' A'' : Type} {K : Type w} {B : Type v}

/-- Instantiate the `exCount` existential lifetimes of `alt` with `γs`. -/
def inst (alt : NomAlt A K B) (γs : Fin alt.exCount → A) : List (Share A K B) :=
  alt.fields.map (Share.map (Sum.elim γs id))

/-- Instantiate a non-existential (`exCount = 0`) alternative without supplying witnesses. -/
def inst0 (alt : NomAlt A K B) (h0 : alt.exCount = 0) : List (Share A K B) :=
  alt.inst fun i => (h0 ▸ i).elim0

/-- Instantiate an existential alternative with a list of atoms of length `alt.exCount`. -/
def instList (alt : NomAlt A K B) (γs : List A) (h : γs.length = alt.exCount) : List (Share A K B) :=
  alt.inst fun i => γs[i.1]'(h.symm ▸ i.2)

/-- Rename ambient atoms of a nominal alternative, leaving bound existential indices intact. -/
@[reducible] def map (ρ : A → A') (alt : NomAlt A K B) : NomAlt A' K B :=
  ⟨alt.tag, alt.exCount, alt.fields.map (Share.map (Sum.map id ρ))⟩

/-- Whether every alternative in `alts` has zero existential lifetimes. -/
def allZero (alts : List (NomAlt A K B)) : Bool :=
  alts.all fun alt => decide (alt.exCount = 0)

/-- Keep the `exCount = 0` alternatives as plain `(tag, fields)` pairs. -/
def toPlain (alts : List (NomAlt A K B)) : List (Nat × List (Share A K B)) :=
  alts.filterMap fun alt =>
    if h : alt.exCount = 0 then some (alt.tag, alt.inst0 h) else Option.none

theorem inst_eq_of_eq {alt : NomAlt A K B} {γs₁ γs₂ : Fin alt.exCount → A} (h : γs₁ = γs₂) :
    alt.inst γs₁ = alt.inst γs₂ := h ▸ rfl

theorem inst_zero {alt : NomAlt A K B} (h0 : alt.exCount = 0) (γs : Fin alt.exCount → A) :
    alt.inst γs = alt.inst0 h0 := by
  apply inst_eq_of_eq
  funext i
  exact ((h0 ▸ i) : Fin 0).elim0

@[simp] theorem tag_map (ρ : A → A') (alt : NomAlt A K B) : (alt.map ρ).tag = alt.tag := rfl
@[simp] theorem exCount_map (ρ : A → A') (alt : NomAlt A K B) : (alt.map ρ).exCount = alt.exCount := rfl

theorem inst_map (ρ : A → A') : ∀ (alt : NomAlt A K B) (γs : Fin alt.exCount → A'),
    (alt.map ρ).inst γs = alt.fields.map (Share.map (Sum.elim γs ρ))
  | ⟨_, _, _⟩, γs => by
    simp only [map, inst, List.map_map]
    refine List.map_congr_left fun σ _ => ?_
    change (σ.map (Sum.map id ρ)).map (Sum.elim γs id) = σ.map (Sum.elim γs ρ)
    rw [Share.map_comp]
    congr 1; funext x; cases x <;> rfl

theorem inst_map_comp (ρ : A → A') : ∀ (alt : NomAlt A K B) (γs : Fin alt.exCount → A),
    (alt.map ρ).inst (ρ ∘ γs) = (alt.inst γs).map (Share.map ρ)
  | ⟨t, m, fs⟩, γs => by
    rw [inst_map ρ ⟨t, m, fs⟩ (ρ ∘ γs)]
    simp only [inst, List.map_map]
    refine List.map_congr_left fun σ _ => ?_
    change σ.map (Sum.elim (ρ ∘ γs) ρ) = (σ.map (Sum.elim γs id)).map ρ
    rw [Share.map_comp]
    congr 1; funext x; cases x <;> rfl

theorem inst0_map (ρ : A → A') : ∀ (alt : NomAlt A K B) (h0 : alt.exCount = 0),
    (alt.map ρ).inst0 h0 = (alt.inst0 h0).map (Share.map ρ)
  | ⟨t, m, fs⟩, h0 => by
    cases h0
    have h1 : (map ρ ⟨t, 0, fs⟩).inst0 rfl = (map ρ ⟨t, 0, fs⟩).inst (ρ ∘ Fin.elim0) :=
      (inst_zero (alt := map ρ ⟨t, 0, fs⟩) rfl (ρ ∘ Fin.elim0)).symm
    rw [h1, inst_map_comp ρ ⟨t, 0, fs⟩ Fin.elim0]; rfl

@[simp] theorem map_id (alt : NomAlt A K B) : alt.map id = alt := by
  rcases alt with ⟨t, m, fs⟩
  refine congrArg (NomAlt.mk t m) ?_
  have hsum : (Sum.map id id : Fin m ⊕ A → Fin m ⊕ A) = id := by funext x; cases x <;> rfl
  rw [hsum, ← Share.maps_eq, Share.maps_id]

theorem map_comp (g : A → A') (h : A' → A'') (alt : NomAlt A K B) :
    (alt.map g).map h = alt.map (h ∘ g) := by
  rcases alt with ⟨t, m, fs⟩
  refine congrArg (NomAlt.mk t m) ?_
  simp only [List.map_map]
  refine List.map_congr_left fun σ _ => ?_
  change (σ.map (Sum.map id g)).map (Sum.map id h) = σ.map (Sum.map id (h ∘ g))
  rw [Share.map_comp]
  congr 1; funext x; cases x <;> rfl

@[simp] theorem allZero_map (ρ : A → A') (alts : List (NomAlt A K B)) :
    allZero (alts.map (map ρ)) = allZero alts := by
  induction alts with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, allZero, List.all_cons]
    exact congrArg _ ih

theorem allZero_iff {alts : List (NomAlt A K B)} :
    allZero alts = true ↔ ∀ alt ∈ alts, alt.exCount = 0 := by
  simp [allZero]

theorem toPlain_map (ρ : A → A') (alts : List (NomAlt A K B)) :
    toPlain (alts.map (map ρ)) = (toPlain alts).map fun a => (a.1, a.2.map (Share.map ρ)) := by
  induction alts with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, toPlain, List.filterMap_cons]
    by_cases h : a.exCount = 0
    · simp only [h, ↓reduceDIte, List.map_cons]
      exact congrArg₂ List.cons (congrArg (a.tag, ·) (inst0_map ρ a h)) ih
    · simp only [h, ↓reduceDIte]; exact ih

theorem mem_toPlain_iff {alts : List (NomAlt A K B)} {p : Nat × List (Share A K B)} :
    p ∈ toPlain alts ↔ ∃ alt ∈ alts, ∃ h0 : alt.exCount = 0, p = (alt.tag, alt.inst0 h0) := by
  induction alts with
  | nil => simp [toPlain]
  | cons a as ih =>
    simp only [toPlain, List.filterMap_cons]
    by_cases h : a.exCount = 0
    · simp only [h, ↓reduceDIte, List.mem_cons]
      rw [show List.filterMap (fun alt => if h : alt.exCount = 0 then some (alt.tag, alt.inst0 h) else Option.none) as =
        toPlain as from rfl, ih]
      constructor
      · rintro (rfl | ⟨alt, halt, h0, rfl⟩)
        · exact ⟨a, .inl rfl, h, rfl⟩
        · exact ⟨alt, .inr halt, h0, rfl⟩
      · rintro ⟨alt, rfl | halt, h0, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨alt, halt, h0, rfl⟩
    · simp only [h, ↓reduceDIte]
      rw [show List.filterMap (fun alt => if h : alt.exCount = 0 then some (alt.tag, alt.inst0 h) else Option.none) as =
        toPlain as from rfl, ih]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨alt, halt, h0, rfl⟩; exact ⟨alt, .inr halt, h0, rfl⟩
      · rintro ⟨alt, rfl | halt, h0, rfl⟩
        · exact absurd h0 h
        · exact ⟨alt, halt, h0, rfl⟩

theorem toPlain_ne_nil {alts : List (NomAlt A K B)} (hne : alts ≠ []) (hz : allZero alts = true) :
    toPlain alts ≠ [] := by
  cases alts with
  | nil => exact absurd rfl hne
  | cons a as =>
    have h0 : a.exCount = 0 := allZero_iff.1 hz a (List.mem_cons_self ..)
    simp [toPlain, h0]

end NomAlt

inductive Head (A : Type) (K : Type w) (B : Type v) where
  | val (k : K)
  | empty (L : Layout B)
  | tuple (σs : List (Share A K B))
  | variant (b : B) (alts : List (Nat × List (Share A K B)))
  | ptr (b : B) (σ : Share A K B)
  | none (L : Layout B)
  | edit (C P : Share A K B) (a : A) (σ : Share A K B) (L : Layout B)
  /-- The head of a two-phase owner whose continuation shows something while the borrow lives: nobody
      is there; the least head of its layout. -/
  | absurd (L : Layout B)
  | «show» (T : Share A K B) (L : Layout B)
  | read (T : Share A K B) (L : Layout B)
  | fn (n : FnNode K) (as : List A) (b : B)
  /-- A packed existential variant head with witness atoms `as`. -/
  | ex (as : List A) (b : B) (alts : List (Nat × List (Share A K B)))
  /-- A nominal head with at least one existential constructor alternative. -/
  | nom (b : B) (alts : List (NomAlt A K B))

variable {A : Type} {K : Type w} {B : Type v}

section MapDef
variable {A' : Type} (ρ : A → A')

def Head.map : Head A K B → Head A' K B
  | .val k => .val k
  | .empty L => .empty L
  | .tuple σs => .tuple (σs.map (Share.map ρ))
  | .variant b alts => .variant b (alts.map fun a => (a.1, a.2.map (Share.map ρ)))
  | .ptr b σ => .ptr b (σ.map ρ)
  | .none L => .none L
  | .edit C P a σ L => .edit (C.map ρ) (P.map ρ) (ρ a) (σ.map ρ) L
  | .show T L => .show (T.map ρ) L
  | .read T L => .read (T.map ρ) L
  | .absurd L => .absurd L
  | .fn n as b => .fn n (as.map ρ) b
  | .ex as b alts => .ex (as.map ρ) b (alts.map fun a => (a.1, a.2.map (Share.map ρ)))
  | .nom b alts => .nom b (alts.map (NomAlt.map ρ))

end MapDef

/-- What the specification leaves abstract: the layout of the value types it does not look into, and one
    unfolding step of the declared ones (with optional existential lifetimes on constructors). -/
class Leaf (K : Type w) (B : outParam (Type v)) where
  lay : K → Layout B
  unfoldEx : {A : Type} → B → K → List A → List (Share A K B) → List (NomAlt A K B) := fun _ _ _ _ => []
  unfoldEx_map : ∀ {A A' : Type} (ρ : A → A') (b : B) (k : K) (as : List A) (σs : List (Share A K B)),
    unfoldEx b k (as.map ρ) (σs.map (Share.map ρ)) =
      (unfoldEx b k as σs).map (NomAlt.map ρ) := by intros; rfl
  /-- The pointer kinds that are references (a box is not). -/
  isRef : B → Bool := fun _ => true

/-- Plain (`exCount = 0`) specialization of `Leaf.unfoldEx`. -/
def Leaf.unfold [Leaf K B] {A : Type} (b : B) (k : K) (as : List A) (σs : List (Share A K B)) :
    List (Nat × List (Share A K B)) :=
  NomAlt.toPlain (Leaf.unfoldEx b k as σs)

theorem Leaf.unfold_map [Leaf K B] {A A' : Type} (ρ : A → A') (b : B) (k : K) (as : List A)
    (σs : List (Share A K B)) :
    Leaf.unfold b k (as.map ρ) (σs.map (Share.map ρ)) =
      (Leaf.unfold b k as σs).map fun a => (a.1, a.2.map (Share.map ρ)) := by
  simp only [Leaf.unfold, Leaf.unfoldEx_map, NomAlt.toPlain_map]

/-- A base type is the value type of its scalars. -/
instance Leaf.base {B : Type v} : Leaf B B where
  lay := .base

/-- The constructor `n` applied to `σs`: a variant with one alternative. -/
abbrev Share.con (b : B) (n : Nat) (σs : List (Share A K B)) : Share A K B := .variant b [(n, σs)]

section DecEq
variable [DecidableEq K] [DecidableEq B]

mutual
def Layout.beq : Layout B → Layout B → Bool
  | .base b, .base b' => decide (b = b')
  | .ptr b L, .ptr b' L' => decide (b = b') && L.beq L'
  | .tuple Ls, .tuple Ls' => Layout.beqs Ls Ls'
  | _, _ => false

def Layout.beqs : List (Layout B) → List (Layout B) → Bool
  | [], [] => true
  | L :: Ls, L' :: Ls' => L.beq L' && Layout.beqs Ls Ls'
  | _, _ => false
end

mutual
theorem Layout.eq_of_beq : ∀ L L' : Layout B, L.beq L' → L = L'
  | .base _, L' => by cases L' <;> simp [beq]
  | .ptr _ L, L' => by
    cases L' <;> simp only [beq, Bool.false_eq_true, false_imp_iff, ptr.injEq, Bool.and_eq_true,
      decide_eq_true_eq]
    exact fun h => ⟨h.1, Layout.eq_of_beq L _ h.2⟩
  | .tuple Ls, L' => by
    cases L' <;> simp only [beq, Bool.false_eq_true, false_imp_iff, tuple.injEq]
    exact Layout.eq_of_beqs Ls _

theorem Layout.eq_of_beqs : ∀ Ls Ls' : List (Layout B), Layout.beqs Ls Ls' → Ls = Ls'
  | [], Ls' => by cases Ls' <;> simp [beqs]
  | L :: Ls, Ls' => by
    cases Ls' <;> simp only [beqs, Bool.false_eq_true, false_imp_iff, Bool.and_eq_true,
      List.cons.injEq]
    exact fun h => ⟨Layout.eq_of_beq L _ h.1, Layout.eq_of_beqs Ls _ h.2⟩
end

mutual
theorem Layout.beq_self : ∀ L : Layout B, L.beq L
  | .base _ => by simp [beq]
  | .ptr _ L => by simp only [beq, decide_true, Bool.true_and]; exact L.beq_self
  | .tuple Ls => by simp only [beq]; exact Layout.beqs_self Ls

theorem Layout.beqs_self : ∀ Ls : List (Layout B), Layout.beqs Ls Ls
  | [] => rfl
  | L :: Ls => by simp only [beqs, Bool.and_eq_true]; exact ⟨L.beq_self, Layout.beqs_self Ls⟩
end

instance : DecidableEq (Layout B) := fun L L' =>
  decidable_of_iff (L.beq L') ⟨L.eq_of_beq L', fun h => h ▸ L.beq_self⟩

variable [DecidableEq A]

mutual
def Share.beq : Share A K B → Share A K B → Bool
  | .val k, .val k' => decide (k = k')
  | .empty L, .empty L' => decide (L = L')
  | .tuple σs, .tuple τs => Share.beqs σs τs
  | .variant b alts, .variant b' alts' => decide (b = b') && Share.beqAlts alts alts'
  | .ptr b σ, .ptr b' τ => decide (b = b') && σ.beq τ
  | .none L, .none L' => decide (L = L')
  | .life π a σ, .life π' a' σ' => π.beq π' && decide (a = a') && σ.beq σ'
  | .pin x σ, .pin x' σ' => decide (x = x') && σ.beq σ'
  | .nom b kc as σs, .nom b' kc' as' σs' => decide (b = b') && decide (kc = kc') && decide (as = as') &&
      Share.beqs σs σs'
  | .fn n as b, .fn n' as' b' => decide (n = n') && decide (as = as') && decide (b = b')
  | .ex as σ, .ex as' σ' => decide (as = as') && σ.beq σ'
  | _, _ => false

def Access.beq : Access A K B → Access A K B → Bool
  | .none, .none => true
  | .edit C P, .edit C' P' => C.beq C' && P.beq P'
  | .show, .show => true
  | .read T, .read T' => T.beq T'
  | _, _ => false

def Share.beqs : List (Share A K B) → List (Share A K B) → Bool
  | [], [] => true
  | σ :: σs, τ :: τs => σ.beq τ && Share.beqs σs τs
  | _, _ => false

def Share.beqAlts : List (Nat × List (Share A K B)) → List (Nat × List (Share A K B)) → Bool
  | [], [] => true
  | (n, σs) :: alts, (n', σs') :: alts' => decide (n = n') && Share.beqs σs σs' && Share.beqAlts alts alts'
  | _, _ => false
end

mutual
theorem Share.eq_of_beq : ∀ σ τ : Share A K B, σ.beq τ → σ = τ
  | .val _, τ | .empty _, τ | .none _, τ => by cases τ <;> simp [Share.beq]
  | .fn _ _ _, τ => by cases τ <;> simp [Share.beq]; exact fun h₁ h₂ h₃ => ⟨h₁, h₂, h₃⟩
  | .tuple σs, τ => by
    cases τ <;> simp only [Share.beq, Bool.false_eq_true, false_imp_iff, Share.tuple.injEq]
    exact Share.eq_of_beqs σs _
  | .variant _ alts, τ => by
    cases τ <;> simp only [Share.beq, Bool.false_eq_true, false_imp_iff, Share.variant.injEq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨h.1, Share.eq_of_beqAlts alts _ h.2⟩
  | .ptr _ σ, τ => by
    cases τ <;> simp only [Share.beq, Bool.false_eq_true, false_imp_iff, Share.ptr.injEq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨h.1, Share.eq_of_beq σ _ h.2⟩
  | .life π a σ, τ => by
    cases τ <;> simp only [Share.beq, Bool.false_eq_true, false_imp_iff, Share.life.injEq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨Access.eq_of_beq π _ h.1.1, h.1.2, Share.eq_of_beq σ _ h.2⟩
  | .pin _ σ, τ => by
    cases τ <;> simp only [Share.beq, Bool.false_eq_true, false_imp_iff, Share.pin.injEq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨h.1, Share.eq_of_beq σ _ h.2⟩
  | .nom _ _ _ σs, τ => by
    cases τ <;> simp only [Share.beq, Bool.false_eq_true, false_imp_iff, Share.nom.injEq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, Share.eq_of_beqs σs _ h.2⟩
  | .ex _ σ, τ => by
    cases τ <;> simp only [Share.beq, Bool.false_eq_true, false_imp_iff, Share.ex.injEq,
      Bool.and_eq_true, decide_eq_true_eq]
    exact fun h => ⟨h.1, Share.eq_of_beq σ _ h.2⟩

theorem Access.eq_of_beq : ∀ π π' : Access A K B, π.beq π' → π = π'
  | .none, π' => by cases π' <;> simp [Access.beq]
  | .edit C P, π' => by
    cases π' <;> simp only [Access.beq, Bool.false_eq_true, false_imp_iff, Access.edit.injEq,
      Bool.and_eq_true]
    exact fun h => ⟨Share.eq_of_beq C _ h.1, Share.eq_of_beq P _ h.2⟩
  | .show, π' => by cases π' <;> simp [Access.beq]
  | .read T, π' => by
    cases π' <;> simp only [Access.beq, Bool.false_eq_true, false_imp_iff, Access.read.injEq]
    exact Share.eq_of_beq T _

theorem Share.eq_of_beqs : ∀ σs τs : List (Share A K B), Share.beqs σs τs → σs = τs
  | [], τs => by cases τs <;> simp [Share.beqs]
  | σ :: σs, τs => by
    cases τs <;> simp only [Share.beqs, Bool.false_eq_true, false_imp_iff, Bool.and_eq_true,
      List.cons.injEq]
    exact fun h => ⟨Share.eq_of_beq σ _ h.1, Share.eq_of_beqs σs _ h.2⟩

theorem Share.eq_of_beqAlts : ∀ alts alts' : List (Nat × List (Share A K B)),
    Share.beqAlts alts alts' → alts = alts'
  | [], alts' => by cases alts' <;> simp [Share.beqAlts]
  | (n, σs) :: alts, alts' => by
    cases alts' with
    | nil => simp [Share.beqAlts]
    | cons a' alts' =>
      obtain ⟨n', σs'⟩ := a'
      simp only [Share.beqAlts, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, Prod.mk.injEq]
      exact fun h => ⟨⟨h.1.1, Share.eq_of_beqs σs _ h.1.2⟩, Share.eq_of_beqAlts alts _ h.2⟩
end

mutual
theorem Share.beq_self : ∀ σ : Share A K B, σ.beq σ
  | .val _ | .empty _ | .none _ | .fn _ _ _ => by simp [Share.beq]
  | .tuple σs => by simp only [Share.beq]; exact Share.beqs_self σs
  | .variant _ alts => by simp only [Share.beq, decide_true, Bool.true_and]; exact Share.beqAlts_self alts
  | .ptr _ σ => by simp only [Share.beq, decide_true, Bool.true_and]; exact σ.beq_self
  | .life π _ σ => by
    simp only [Share.beq, Bool.and_eq_true, decide_true, and_true]
    exact ⟨π.beq_self, σ.beq_self⟩
  | .pin _ σ => by simp only [Share.beq, decide_true, Bool.true_and]; exact σ.beq_self
  | .nom _ _ _ σs => by simp only [Share.beq, decide_true, Bool.true_and]; exact Share.beqs_self σs
  | .ex _ σ => by simp only [Share.beq, decide_true, Bool.true_and]; exact σ.beq_self

theorem Access.beq_self : ∀ π : Access A K B, π.beq π
  | .none => by simp [Access.beq]
  | .edit C P => by simp only [Access.beq, Bool.and_eq_true]; exact ⟨C.beq_self, P.beq_self⟩
  | .show => by simp [Access.beq]
  | .read T => by simp only [Access.beq]; exact T.beq_self

theorem Share.beqs_self : ∀ σs : List (Share A K B), Share.beqs σs σs
  | [] => by simp [Share.beqs]
  | σ :: σs => by
    simp only [Share.beqs, Bool.and_eq_true]; exact ⟨σ.beq_self, Share.beqs_self σs⟩

theorem Share.beqAlts_self : ∀ alts : List (Nat × List (Share A K B)), Share.beqAlts alts alts
  | [] => by simp [Share.beqAlts]
  | (_, σs) :: alts => by
    simp only [Share.beqAlts, Bool.and_eq_true, decide_true, Bool.true_and]
    exact ⟨Share.beqs_self σs, Share.beqAlts_self alts⟩
end

instance : DecidableEq (Share A K B) := fun σ τ =>
  decidable_of_iff (σ.beq τ) ⟨σ.eq_of_beq τ, fun h => h ▸ σ.beq_self⟩

instance : DecidableEq (Access A K B) := fun π π' =>
  decidable_of_iff (π.beq π') ⟨π.eq_of_beq π', fun h => h ▸ π.beq_self⟩

instance : DecidableEq (NomAlt A K B) := fun a b => by
  cases a with | mk t1 m1 f1 =>
  cases b with | mk t2 m2 f2 =>
  by_cases ht : t1 = t2
  · subst ht
    by_cases hm : m1 = m2
    · subst hm
      by_cases hf : f1 = f2
      · subst hf; exact isTrue rfl
      · exact isFalse (by intro h; cases h; exact hf rfl)
    · exact isFalse (by intro h; cases h; exact hm rfl)
  · exact isFalse (by intro h; cases h; exact ht rfl)

deriving instance DecidableEq for Head

end DecEq

variable [Leaf K B] in
mutual
def Share.layout : Share A K B → Layout B
  | .val k => Leaf.lay k
  | .empty L => L
  | .tuple σs => .tuple (Share.layouts σs)
  | .variant b _ => .base b
  | .ptr b σ => .ptr b σ.layout
  | .none L => L
  | .life _ _ σ => σ.layout
  | .pin _ σ => σ.layout
  | .nom b _ _ _ => .base b
  | .fn _ _ b => .base b
  | .ex _ σ => σ.layout

def Share.layouts : List (Share A K B) → List (Layout B)
  | [] => []
  | σ :: σs => σ.layout :: Share.layouts σs
end

variable [Leaf K B] in
@[simp] theorem Share.layouts_eq : ∀ σs : List (Share A K B), Share.layouts σs = σs.map layout
  | [] => rfl
  | σ :: σs => by simp [layouts, Share.layouts_eq σs]

variable [Leaf K B] in
def Head.layout : Head A K B → Layout B
  | .val k => Leaf.lay k
  | .empty L => L
  | .tuple σs => .tuple (σs.map Share.layout)
  | .variant b _ => .base b
  | .ptr b σ => .ptr b σ.layout
  | .none L => L
  | .edit _ _ _ _ L => L
  | .show _ L => L
  | .read _ L => L
  | .absurd L => L
  | .fn _ _ b => .base b
  | .ex _ b _ => .base b
  | .nom b _ => .base b

mutual
def Share.size : Share A K B → ℕ
  | .tuple σs => Share.sizes σs + 1
  | .variant _ alts => Share.altsSize alts + 1
  | .ptr _ σ => σ.size + 1
  | .life π _ σ => π.size + σ.size + 1
  | .pin _ σ => σ.size + 1
  | .nom _ _ _ σs => Share.sizes σs + 1
  | .ex _ σ => σ.size + 1
  | _ => 1

def Access.size : Access A K B → ℕ
  | .none => 1
  | .edit C P => C.size + P.size + 1
  | .show => 1
  | .read T => T.size + 1

def Share.sizes : List (Share A K B) → ℕ
  | [] => 0
  | σ :: σs => σ.size + Share.sizes σs

def Share.altsSize : List (Nat × List (Share A K B)) → ℕ
  | [] => 0
  | (_, σs) :: alts => Share.sizes σs + Share.altsSize alts + 1
end

mutual
/-- No declared type anywhere in the share. -/
def Share.nomFree : Share A K B → Bool
  | .tuple σs => Share.nomFrees σs
  | .variant _ alts => Share.nomFreeAlts alts
  | .ptr _ σ => σ.nomFree
  | .life π _ σ => π.nomFree && σ.nomFree
  | .pin _ σ => σ.nomFree
  | .nom _ _ _ _ => false
  | .ex _ σ => σ.nomFree
  | _ => true

def Access.nomFree : Access A K B → Bool
  | .edit C P => C.nomFree && P.nomFree
  | .read T => T.nomFree
  | _ => true

def Share.nomFrees : List (Share A K B) → Bool
  | [] => true
  | σ :: σs => σ.nomFree && Share.nomFrees σs

def Share.nomFreeAlts : List (Nat × List (Share A K B)) → Bool
  | [] => true
  | (_, σs) :: alts => Share.nomFrees σs && Share.nomFreeAlts alts
end

abbrev Share.NomFree (σ : Share A K B) : Prop := σ.nomFree = true

@[simp] theorem Share.nomFrees_iff : ∀ σs : List (Share A K B), Share.nomFrees σs ↔ ∀ σ ∈ σs, σ.NomFree
  | [] => by simp [nomFrees]
  | σ :: σs => by simp [nomFrees, Share.nomFrees_iff σs]

@[simp] theorem Share.nomFreeAlts_iff : ∀ alts : List (Nat × List (Share A K B)),
    Share.nomFreeAlts alts ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.NomFree
  | [] => by simp [nomFreeAlts]
  | (n, σs) :: alts => by simp [nomFreeAlts, Share.nomFreeAlts_iff alts]

theorem Share.one_le_size : ∀ σ : Share A K B, 1 ≤ σ.size
  | .val _ | .empty _ | .none _ | .fn _ _ _ => le_rfl
  | .tuple _ | .variant _ _ | .ptr _ _ | .life _ _ _ | .pin _ _ | .nom _ _ _ _ | .ex _ _ => by simp [Share.size]

section SizeMap
variable {A' : Type} (ρ : A → A')

mutual
@[simp] theorem Share.size_map : ∀ σ : Share A K B, (σ.map ρ).size = σ.size
  | .val _ | .empty _ | .none _ | .fn _ _ _ => rfl
  | .tuple σs => by simp only [Share.map, Share.size]; rw [Share.sizes_map]
  | .variant _ alts => by simp only [Share.map, Share.size]; rw [Share.altsSize_map]
  | .ptr _ σ | .pin _ σ | .ex _ σ => by simp [Share.map, Share.size, Share.size_map σ]
  | .life π _ σ => by simp [Share.map, Share.size, Access.size_map π, Share.size_map σ]
  | .nom _ _ _ σs => by simp only [Share.map, Share.size]; rw [Share.sizes_map]

@[simp] theorem Access.size_map : ∀ π : Access A K B, (π.map ρ).size = π.size
  | .none | .show => rfl
  | .edit C P => by simp [Access.map, Access.size, Share.size_map C, Share.size_map P]
  | .read T => by simp [Access.map, Access.size, Share.size_map T]

theorem Share.sizes_map : ∀ σs : List (Share A K B), Share.sizes (Share.maps ρ σs) = Share.sizes σs
  | [] => rfl
  | σ :: σs => by simp only [Share.maps, Share.sizes, Share.size_map σ, Share.sizes_map σs]

theorem Share.altsSize_map : ∀ alts : List (Nat × List (Share A K B)),
    Share.altsSize (Share.mapAlts ρ alts) = Share.altsSize alts
  | [] => rfl
  | (_, σs) :: alts => by simp only [Share.mapAlts, Share.altsSize, Share.sizes_map σs, Share.altsSize_map alts]
end

end SizeMap

def NomAlt.altsSize : List (NomAlt A K B) → ℕ
  | [] => 0
  | alt :: alts => Share.sizes alt.fields + NomAlt.altsSize alts + 1

theorem NomAlt.sizes_lt_altsSize {alt : NomAlt A K B} :
    ∀ {alts : List (NomAlt A K B)}, alt ∈ alts → Share.sizes alt.fields < NomAlt.altsSize alts
  | a :: alts, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [altsSize]; omega
    · have := sizes_lt_altsSize h; simp only [altsSize]; omega

theorem Share.sizes_map_eq {A' : Type} (ρ : A → A') (σs : List (Share A K B)) :
    Share.sizes (σs.map (Share.map ρ)) = Share.sizes σs := by
  rw [← Share.maps_eq, Share.sizes_map]

theorem Share.size_le_sizes {σ : Share A K B} :
    ∀ {σs : List (Share A K B)}, σ ∈ σs → σ.size ≤ sizes σs
  | τ :: τs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [sizes]
    · have := size_le_sizes h; simp only [sizes]; omega

theorem Share.size_lt_of_mem {σ : Share A K B} {σs : List (Share A K B)} (h : σ ∈ σs) :
    σ.size < (tuple σs).size := by
  have := size_le_sizes h; simp only [size]; omega

theorem Share.sizes_le_altsSize {n : Nat} {σs : List (Share A K B)} :
    ∀ {alts : List (Nat × List (Share A K B))}, (n, σs) ∈ alts → sizes σs < altsSize alts
  | (_, τs) :: alts, h => by
    rcases List.mem_cons.1 h with e | h
    · cases e; simp only [altsSize]; omega
    · have := sizes_le_altsSize h; simp only [altsSize]; omega

theorem Share.size_lt_of_mem_variant {σ : Share A K B} {b : B} {n : Nat} {σs : List (Share A K B)}
    {alts : List (Nat × List (Share A K B))} (ha : (n, σs) ∈ alts) (h : σ ∈ σs) :
    σ.size < (variant b alts).size := by
  have := size_le_sizes h; have := sizes_le_altsSize ha; simp only [size]; omega

def Head.size : Head A K B → ℕ
  | .tuple σs => Share.sizes σs + 1
  | .variant _ alts => Share.altsSize alts + 1
  | .edit σ τ _ ρ _ => σ.size + τ.size + ρ.size + 1
  | .ptr _ σ => σ.size + 1
  | .show T _ => T.size + 1
  | .read T _ => T.size + 1
  | .ex _ _ alts => Share.altsSize alts + 1
  | .nom _ alts => NomAlt.altsSize alts + 1
  | _ => 1

theorem Head.size_lt_of_mem {σ : Share A K B} {σs : List (Share A K B)} (h : σ ∈ σs) :
    σ.size < (tuple σs).size := by
  have := Share.size_le_sizes h; simp only [size]; omega

theorem Head.size_lt_of_mem_variant {σ : Share A K B} {b : B} {n : Nat} {σs : List (Share A K B)}
    {alts : List (Nat × List (Share A K B))} (ha : (n, σs) ∈ alts) (h : σ ∈ σs) :
    σ.size < (variant b alts).size := by
  have := Share.size_le_sizes h; have := Share.sizes_le_altsSize ha; simp only [size]; omega

theorem Head.size_lt_of_mem_ex {σ : Share A K B} {as : List A} {b : B} {n : Nat} {σs : List (Share A K B)}
    {alts : List (Nat × List (Share A K B))} (ha : (n, σs) ∈ alts) (h : σ ∈ σs) :
    σ.size < (Head.ex as b alts).size := by
  have := Share.size_le_sizes h; have := Share.sizes_le_altsSize ha; simp only [size]; omega

theorem Head.size_lt_of_mem_nom {σ : Share A K B} {b : B} {alt : NomAlt A K B}
    {alts : List (NomAlt A K B)} {γs : Fin alt.exCount → A} (ha : alt ∈ alts) (h : σ ∈ alt.inst γs) :
    σ.size < (Head.nom b alts).size := by
  have h1 := Share.size_le_sizes h
  rw [NomAlt.inst, Share.sizes_map_eq] at h1
  have h2 := NomAlt.sizes_lt_altsSize ha
  simp only [size]; omega

/-- The outermost address recorded at the top of a share. -/
def Share.pinOf : Share A K B → Option Nat
  | .pin x _ => some x
  | _ => Option.none

/-- The share without the addresses recorded at its top. -/
def Share.unpin : Share A K B → Share A K B
  | .pin _ σ => σ.unpin
  | σ => σ

variable [Leaf K B] in
/-- Nothing can be read here when `d` holds the dead atoms: an empty or unknown cell, a lent cell, a
    dead reference, or a pointer with no address recorded to such a place. -/
def Share.hollow (d : A → Bool) : Share A K B → Bool
  | .empty _ | .none _ => true
  | .ptr b τ => Leaf.isRef (K := K) b && τ.pinOf.isNone && τ.hollow d
  | .pin _ σ => σ.hollow d
  | .life .show _ σ => σ.hollow d
  | .life .none a σ => !d a || σ.hollow d
  | .life _ a σ => d a && σ.hollow d
  | _ => false

variable [Leaf K B] in
def Head.hollow (d : A → Bool) : Head A K B → Bool
  | .empty _ | .none _ => true
  | .ptr b τ => Leaf.isRef (K := K) b && τ.pinOf.isNone && τ.hollow d
  | _ => false

variable [Leaf K B] in
/-- Nobody there for the owner when `d` holds the dead atoms: its head is `none`, or a live lender of a content
    from which nothing can be read. The owner's view of vacancy; `hollow` is the reader's. -/
def Share.silent (d : A → Bool) : Share A K B → Bool
  | .none _ => true
  | .life .none a σ => !d a || σ.silent d
  | .life .show a σ => if d a then σ.silent d else σ.hollow d
  | .life _ a σ => d a && σ.silent d
  | .pin _ σ => σ.silent d
  | _ => false

variable [Leaf K B] in
/-- Owner-vacancy of an owner's head. -/
def Head.silent (d : A → Bool) : Head A K B → Bool
  | .none _ => true
  | .show T _ => T.hollow d
  | _ => false

variable [Leaf K B] in
theorem Share.hollow_of_silent {d : A → Bool} : ∀ {σ : Share A K B}, σ.silent d → σ.hollow d
  | .none _, _ => rfl
  | .life .none a σ, h => by
    simp only [silent, hollow, Bool.or_eq_true] at h ⊢; exact h.imp_right hollow_of_silent
  | .life .show a σ, h => by
    simp only [silent, hollow] at h ⊢; split at h
    · exact hollow_of_silent h
    · exact h
  | .life (.edit _ _) a σ, h | .life (.read _) a σ, h => by
    simp only [silent, hollow, Bool.and_eq_true] at h ⊢; exact ⟨h.1, hollow_of_silent h.2⟩
  | .pin _ σ, h => by simp only [silent, hollow] at h ⊢; exact hollow_of_silent h

variable [Leaf K B] in
@[simp] def Access.head (d : A → Bool) (a : A) (σ : Share A K B) : Access A K B → Head A K B
  | .none => .none σ.layout
  | .edit C P => if σ.silent d then .edit C P a σ σ.layout else .absurd σ.layout
  | .show => .show σ σ.layout
  | .read T => .read T σ.layout

variable [Leaf K B] in
/-- The reader's head of a live access: a live `edit` over a continuation from which nothing can be read is seen. -/
@[simp] def Access.headR (d : A → Bool) (a : A) (σ : Share A K B) : Access A K B → Head A K B
  | .edit C P => if σ.hollow d then .edit C P a σ σ.layout else .absurd σ.layout
  | π => π.head d a σ

variable [Leaf K B] in
/-- The head of a variant with the alternatives `alts`; with none, the absurd head. -/
def Head.ofAlts (b : B) : List (Nat × List (Share A K B)) → Head A K B
  | [] => .absurd (.base b)
  | alts => .variant b alts

variable [Leaf K B] in
/-- The head of a nominal unfolding: absurd if empty, `.variant` if every constructor has zero
    existential lifetimes, and `.nom` otherwise. -/
def Head.ofNomAlts (b : B) : List (NomAlt A K B) → Head A K B
  | [] => .absurd (.base b)
  | alts => if NomAlt.allZero alts then .variant b (NomAlt.toPlain alts) else .nom b alts

variable [Leaf K B] in
/-- Wrap a variant head with existential witnesses `as`; non-variant heads become absurd. -/
def Head.ofEx (as : List A) : Head A K B → Head A K B
  | .variant b alts => .ex as b alts
  | h => .absurd h.layout

theorem Head.ofNomAlts_allZero {b : B} {alts : List (NomAlt A K B)} (hz : NomAlt.allZero alts = true) :
    Head.ofNomAlts b alts = Head.ofAlts b (NomAlt.toPlain alts) := by
  cases alts with
  | nil => rfl
  | cons a as =>
    have h0 : a.exCount = 0 := NomAlt.allZero_iff.1 hz a (List.mem_cons_self ..)
    simp [Head.ofNomAlts, hz, NomAlt.toPlain, h0, Head.ofAlts]

variable [Leaf K B] in
theorem Head.layout_ofNomAlts (b : B) (alts : List (NomAlt A K B)) :
    (Head.ofNomAlts b alts).layout = .base b := by
  cases alts <;> simp only [ofNomAlts] <;> (try split_ifs) <;> rfl

variable [Leaf K B] in
theorem Head.layout_ofEx (as : List A) (h : Head A K B) : (Head.ofEx as h).layout = h.layout := by
  cases h <;> rfl

variable [Leaf K B] in
theorem Head.silent_ofNomAlts (d : A → Bool) (b : B) (alts : List (NomAlt A K B)) :
    (Head.ofNomAlts b alts).silent d = false := by
  cases alts <;> simp only [ofNomAlts] <;> (try split_ifs) <;> rfl

variable [Leaf K B] in
theorem Head.silent_ofEx (d : A → Bool) (as : List A) (h : Head A K B) :
    (Head.ofEx as h).silent d = false := by
  cases h <;> rfl

variable [Leaf K B] in
theorem Head.hollow_ofNomAlts (d : A → Bool) (b : B) (alts : List (NomAlt A K B)) :
    (Head.ofNomAlts b alts).hollow d = false := by
  cases alts <;> simp only [ofNomAlts] <;> (try split_ifs) <;> rfl

variable [Leaf K B] in
theorem Head.hollow_ofEx (d : A → Bool) (as : List A) (h : Head A K B) :
    (Head.ofEx as h).hollow d = false := by
  cases h <;> rfl

theorem Head.ofNomAlts_map {A' : Type} (ρ : A → A') (b : B) (alts : List (NomAlt A K B)) :
    Head.ofNomAlts b (alts.map (NomAlt.map ρ)) = (Head.ofNomAlts b alts).map ρ := by
  cases alts with
  | nil => rfl
  | cons a as =>
    simp only [List.map_cons, Head.ofNomAlts]
    rw [← List.map_cons, NomAlt.allZero_map]
    split_ifs
    · simp only [Head.map, NomAlt.toPlain_map]
    · simp only [Head.map, List.map_cons]

variable [Leaf K B] in
def Share.hd (d : A → Bool) : Share A K B → Head A K B
  | .val k => .val k
  | .empty L => .empty L
  | .tuple σs => .tuple σs
  | .variant b [] => .absurd (.base b)
  | .variant b alts => .variant b alts
  | .ptr b σ => .ptr b σ
  | .none L => .none L
  | .life π a σ => if d a then σ.hd d else π.head d a σ
  | .pin _ σ => σ.hd d
  | .nom b kc as σs => Head.ofNomAlts b (Leaf.unfoldEx b kc as σs)
  | .fn n as b => .fn n as b
  | .ex as σ => Head.ofEx as (σ.hd d)

variable [Leaf K B] in
/-- The head a reader sees: every lender's `show` is erased, alive or dead. -/
def Share.hdR (d : A → Bool) : Share A K B → Head A K B
  | .val k => .val k
  | .empty L => .empty L
  | .tuple σs => .tuple σs
  | .variant b [] => .absurd (.base b)
  | .variant b alts => .variant b alts
  | .ptr b σ => .ptr b σ
  | .none L => .none L
  | .life .show _ σ => σ.hdR d
  | .life π a σ => if d a then σ.hdR d else π.headR d a σ
  | .pin _ σ => σ.hdR d
  | .nom b kc as σs => Head.ofNomAlts b (Leaf.unfoldEx b kc as σs)
  | .fn n as b => .fn n as b
  | .ex as σ => Head.ofEx as (σ.hdR d)

variable [Leaf K B] in
mutual
/-- Complete: no access and no `none` reachable through tuples when `d` holds the dead atoms. -/
def Share.completeB (d : A → Bool) : Share A K B → Bool
  | .tuple σs => Share.completesB d σs
  | .variant _ alts => Share.completeAltsB d alts
  | .none _ => false
  | .life (.edit _ _) a σ => (d a && σ.completeB d) || (!d a && !σ.silent d)
  | .life _ a σ => d a && σ.completeB d
  | .pin _ σ => σ.completeB d
  | .ex _ σ => match σ.hd d with
    | .variant _ _ => σ.completeB d
    | _ => true
  | _ => true

def Share.completesB (d : A → Bool) : List (Share A K B) → Bool
  | [] => true
  | σ :: σs => σ.completeB d && Share.completesB d σs

def Share.completeAltsB (d : A → Bool) : List (Nat × List (Share A K B)) → Bool
  | [] => true
  | (_, σs) :: alts => Share.completesB d σs && Share.completeAltsB d alts
end

variable [Leaf K B] in
@[simp] theorem Share.completesB_iff (d : A → Bool) :
    ∀ σs : List (Share A K B), Share.completesB d σs ↔ ∀ σ ∈ σs, σ.completeB d
  | [] => by simp [completesB]
  | σ :: σs => by simp [completesB, Share.completesB_iff d σs]

variable [Leaf K B] in
@[simp] theorem Share.completeAltsB_iff (d : A → Bool) :
    ∀ alts : List (Nat × List (Share A K B)),
      Share.completeAltsB d alts ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.completeB d
  | [] => by simp [completeAltsB]
  | (n, σs) :: alts => by simp [completeAltsB, Share.completeAltsB_iff d alts]

variable [Leaf K B] in
def Head.completeB (d : A → Bool) : Head A K B → Bool
  | .tuple σs => Share.completesB d σs
  | .variant _ alts => Share.completeAltsB d alts
  | .ex _ _ alts => Share.completeAltsB d alts
  | .none _ | .edit _ _ _ _ _ | .show _ _ | .read _ _ => false
  | _ => true

variable [Leaf K B] in
@[simp] theorem Head.completeB_ptr {d : A → Bool} {b : B} {σ : Share A K B} :
    (Head.ptr b σ).completeB d :=
  rfl

namespace Share

variable [Leaf K B] in
@[simp] theorem layout_val {k : K} : (val k : Share A K B).layout = Leaf.lay k := rfl
variable [Leaf K B] in
@[simp] theorem layout_empty {L : Layout B} : (empty L : Share A K B).layout = L := rfl
variable [Leaf K B] in
@[simp] theorem layout_none {L : Layout B} : (none L : Share A K B).layout = L := rfl
variable [Leaf K B] in
@[simp] theorem layout_tuple {σs : List (Share A K B)} :
    (tuple σs).layout = .tuple (σs.map layout) := by simp [layout]
variable [Leaf K B] in
@[simp] theorem layout_variant {b : B} {alts : List (Nat × List (Share A K B))} :
    (variant b alts).layout = .base b := rfl
variable [Leaf K B] in
@[simp] theorem layout_ptr {b : B} {σ : Share A K B} : (ptr b σ).layout = .ptr b σ.layout := rfl
variable [Leaf K B] in
@[simp] theorem layout_life {π : Access A K B} {a : A} {σ : Share A K B} :
    (life π a σ).layout = σ.layout := rfl
variable [Leaf K B] in
@[simp] theorem layout_pin {x : Nat} {σ : Share A K B} : (pin x σ).layout = σ.layout := rfl
variable [Leaf K B] in
@[simp] theorem layout_ex {as : List A} {σ : Share A K B} : (ex as σ).layout = σ.layout := rfl

variable [Leaf K B] in
@[simp] theorem completeB_tuple {d : A → Bool} {σs : List (Share A K B)} :
    (tuple σs).completeB d ↔ ∀ σ ∈ σs, σ.completeB d := by simp [completeB]

variable [Leaf K B] in
@[simp] theorem completeB_variant {d : A → Bool} {b : B} {alts : List (Nat × List (Share A K B))} :
    (variant b alts).completeB d ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.completeB d := by simp [completeB]

variable [Leaf K B] in
@[simp] theorem hd_alive {d : A → Bool} {π a σ} (h : d a = false) :
    (life π a σ : Share A K B).hd d = π.head d a σ := by
  simp [hd, h]

variable [Leaf K B] in
@[simp] theorem hd_dead {d : A → Bool} {π a σ} (h : d a) :
    (life π a σ : Share A K B).hd d = σ.hd d := by
  simp [hd, h]

variable [Leaf K B] in
theorem layout_hd (d : A → Bool) : ∀ σ : Share A K B, (σ.hd d).layout = σ.layout
  | .life π a σ => by
    by_cases h : d a
    · simp [h, layout_hd d σ]
    · rw [hd_alive (Bool.eq_false_iff.2 h)]
      cases π <;> simp only [Access.head] <;> (try split_ifs) <;> rfl
  | .pin _ σ => by simp only [hd, layout_pin]; exact layout_hd d σ
  | .val _ | .empty _ | .ptr _ _ | .none _ | .variant _ [] | .variant _ (_ :: _) | .fn _ _ _ => rfl
  | .tuple _ => by simp [hd, Head.layout]
  | .nom b kc as σs => by simp only [hd, layout]; exact Head.layout_ofNomAlts b _
  | .ex as σ => by simp only [hd, layout]; rw [Head.layout_ofEx, layout_hd d σ]

variable [Leaf K B] in
theorem size_hd (d : A → Bool) : ∀ σ : Share A K B, σ.NomFree → (σ.hd d).size ≤ σ.size
  | .life π a σ, hn => by
    have hn' : σ.NomFree := by simp only [NomFree, nomFree, Bool.and_eq_true] at hn; exact hn.2
    by_cases h : d a
    · simp only [hd_dead h]; have := size_hd d σ hn'; simp only [size]; omega
    · rw [hd_alive (Bool.eq_false_iff.2 h)]
      cases π with
      | edit C P => simp only [Access.head, size, Access.size]; split_ifs <;> simp only [Head.size] <;> omega
      | none | «show» | read _ => simp only [Access.head, Head.size, size, Access.size]; omega
  | .pin _ σ, hn => by simp only [hd, size]; have := size_hd d σ hn; omega
  | .ex as σ, hn => by
    have hσ := size_hd d σ (by simpa [NomFree, nomFree] using hn)
    simp only [hd, size]
    cases e : σ.hd d <;> rw [e] at hσ <;> simp only [Head.ofEx, Head.size] at hσ ⊢ <;> omega
  | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ [], _ | .variant _ (_ :: _), _ | .ptr _ _, _
  | .none _, _ | .fn _ _ _, _ => by simp [hd, Head.size, size]
  | .nom _ _ _ _, hn => by simp [NomFree, nomFree] at hn

variable [Leaf K B] in
theorem hd_silent (d : A → Bool) : ∀ σ : Share A K B, (σ.hd d).silent d = σ.silent d
  | .life π a σ => by
    by_cases h : d a
    · rw [hd_dead h, hd_silent d σ]; cases π <;> simp [silent, h]
    · rw [hd_alive (Bool.eq_false_iff.2 h)]
      cases π <;> simp only [Access.head, silent, Bool.eq_false_iff.2 h, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, Bool.true_or, Bool.false_and] <;> (try split_ifs) <;> simp_all [Head.silent]
  | .pin _ σ => by simp only [hd, silent]; exact hd_silent d σ
  | .val _ | .empty _ | .tuple _ | .variant _ [] | .variant _ (_ :: _) | .ptr _ _ | .none _ | .fn _ _ _ => rfl
  | .nom b kc as σs => by simp only [hd, silent]; exact Head.silent_ofNomAlts d b _
  | .ex as σ => by simp only [hd, silent]; exact Head.silent_ofEx d as _

variable [Leaf K B] in
@[simp] theorem hd_pin {d : A → Bool} {x : Nat} {σ : Share A K B} : (pin x σ).hd d = σ.hd d := by
  simp [hd]

variable [Leaf K B] in
theorem hd_nom {d : A → Bool} {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)}
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true) :
    (nom b kc ats σs).hd d = (variant b (Leaf.unfold b kc ats σs)).hd d := by
  simp only [hd, Leaf.unfold, Head.ofNomAlts_allZero hz]
  cases NomAlt.toPlain (Leaf.unfoldEx b kc ats σs) <;> rfl

variable [Leaf K B] in
theorem hdR_nom {d : A → Bool} {b : B} {kc : K} {ats : List A} {σs : List (Share A K B)}
    (hz : NomAlt.allZero (Leaf.unfoldEx b kc ats σs) = true) :
    (nom b kc ats σs).hdR d = (variant b (Leaf.unfold b kc ats σs)).hdR d := by
  simp only [hdR, Leaf.unfold, Head.ofNomAlts_allZero hz]
  cases NomAlt.toPlain (Leaf.unfoldEx b kc ats σs) <;> rfl

variable [Leaf K B] in
@[simp] theorem hdR_pin {d : A → Bool} {x : Nat} {σ : Share A K B} : (pin x σ).hdR d = σ.hdR d := by
  simp [hdR]

variable [Leaf K B] in
@[simp] theorem hdR_show {d : A → Bool} {a : A} {σ : Share A K B} : (life .show a σ).hdR d = σ.hdR d := by
  simp [hdR]

variable [Leaf K B] in
theorem hdR_life {d : A → Bool} {π : Access A K B} {a : A} {σ : Share A K B} (h : π ≠ .show) :
    (life π a σ).hdR d = if d a then σ.hdR d else π.headR d a σ := by
  cases π <;> simp_all [hdR]

variable [Leaf K B] in
theorem layout_hdR (d : A → Bool) : ∀ σ : Share A K B, (σ.hdR d).layout = σ.layout
  | .life π a σ => by
    by_cases hs : π = .show
    · subst hs; simp only [hdR_show, layout_life]; exact layout_hdR d σ
    · rw [hdR_life hs]
      by_cases h : d a
      · simp only [h, ↓reduceIte, layout_life]; exact layout_hdR d σ
      · cases π <;> simp_all [Head.layout]
        split_ifs <;> rfl
  | .pin _ σ => by simp only [hdR_pin, layout_pin]; exact layout_hdR d σ
  | .val _ | .empty _ | .ptr _ _ | .none _ | .variant _ [] | .variant _ (_ :: _) | .fn _ _ _ => rfl
  | .tuple _ => by simp [hdR, Head.layout]
  | .nom b kc as σs => by simp only [hdR, layout]; exact Head.layout_ofNomAlts b _
  | .ex as σ => by simp only [hdR, layout]; rw [Head.layout_ofEx, layout_hdR d σ]

variable [Leaf K B] in
theorem size_hdR (d : A → Bool) : ∀ σ : Share A K B, σ.NomFree → (σ.hdR d).size ≤ σ.size
  | .life π a σ, hn => by
    have := size_hdR d σ (by simp only [NomFree, nomFree, Bool.and_eq_true] at hn; exact hn.2)
    by_cases hs : π = .show
    · subst hs; simp only [hdR_show, size]; omega
    · rw [hdR_life hs]
      by_cases h : d a
      · simp only [h, ↓reduceIte, size]; omega
      · cases π with
        | edit C P => simp only [h, Bool.false_eq_true, ↓reduceIte, Access.headR, size, Access.size]; split_ifs <;> simp only [Head.size] <;> omega
        | «show» => exact absurd rfl hs
        | none | read _ => simp only [h, Bool.false_eq_true, ↓reduceIte, Access.headR, Access.head, Head.size, size, Access.size]; omega
  | .pin _ σ, hn => by simp only [hdR_pin, size]; have := size_hdR d σ hn; omega
  | .ex as σ, hn => by
    have hσ := size_hdR d σ (by simpa [NomFree, nomFree] using hn)
    simp only [hdR, size]
    cases e : σ.hdR d <;> rw [e] at hσ <;> simp only [Head.ofEx, Head.size] at hσ ⊢ <;> omega
  | .val _, _ | .empty _, _ | .tuple _, _ | .variant _ [], _ | .variant _ (_ :: _), _ | .ptr _ _, _
  | .none _, _ | .fn _ _ _, _ => by simp [hdR, Head.size, size]
  | .nom _ _ _ _, hn => by simp [NomFree, nomFree] at hn

end Share

namespace Share

variable [Leaf K B] in
theorem hollow_hdR (d : A → Bool) : ∀ σ : Share A K B, (σ.hdR d).hollow d = σ.hollow d
  | .life π a σ => by
    by_cases hs : π = .show
    · subst hs; simp only [hdR_show]; rw [hollow_hdR d σ]; simp [hollow]
    · rw [hdR_life hs]
      by_cases h : d a
      · simp only [h, ↓reduceIte]; rw [hollow_hdR d σ]; cases π <;> simp_all [hollow]
      · cases π <;> simp_all [hollow, Head.hollow]
        split_ifs <;> rfl
  | .pin _ σ => by simp only [hdR_pin, hollow]; exact hollow_hdR d σ
  | .val _ | .empty _ | .tuple _ | .variant _ [] | .variant _ (_ :: _) | .ptr _ _ | .none _ | .fn _ _ _ => by simp [hdR, hollow, Head.hollow]
  | .nom b kc as σs => by simp only [hdR, hollow]; exact Head.hollow_ofNomAlts d b _
  | .ex as σ => by simp only [hdR, hollow]; exact Head.hollow_ofEx d as _

end Share

variable [Leaf K B] in
/-- The shares a head shows. -/
def Head.Comp : Head A K B → Share A K B → Prop
  | .tuple σs, x => x ∈ σs
  | .variant _ alts, x => ∃ a ∈ alts, x ∈ a.2
  | .ex _ _ alts, x => ∃ a ∈ alts, x ∈ a.2
  | .nom _ alts, x => ∃ alt ∈ alts, ∃ γs : Fin alt.exCount → A, x ∈ alt.inst γs
  | .ptr _ σ, x => x = σ
  | .edit C P _ σ _, x => x = C ∨ x = P ∨ x = σ
  | .show T _, x | .read T _, x => x = T
  | _, _ => False

theorem Head.size_comp {h : Head A K B} {x : Share A K B} (hx : h.Comp x) : x.size < h.size := by
  cases h <;> simp only [Comp] at hx
  case tuple σs => exact size_lt_of_mem hx
  case variant b alts =>
    obtain ⟨a, ha, hx⟩ := hx
    exact size_lt_of_mem_variant (b := b) (show (a.1, a.2) ∈ alts from ha) hx
  case ex as b alts =>
    obtain ⟨a, ha, hx⟩ := hx
    exact size_lt_of_mem_ex (as := as) (b := b) (show (a.1, a.2) ∈ alts from ha) hx
  case nom b alts =>
    obtain ⟨alt, ha, γs, hx⟩ := hx
    exact size_lt_of_mem_nom ha hx
  case ptr => subst hx; simp [size]
  case edit => rcases hx with rfl | rfl | rfl <;> simp [size] <;> omega
  case «show» => subst hx; simp [size]
  case read => subst hx; simp [size]

variable [Leaf K B] in
theorem Share.comp_hd (d : A → Bool) : ∀ σ : Share A K B, σ.NomFree → ∀ x, (σ.hd d).Comp x → x.NomFree
  | .tuple σs, hn, x, hx => by
    simp only [NomFree, nomFree, nomFrees_iff] at hn; exact hn x hx
  | .variant _ [], _, _, hx => by simp [hd, Head.Comp] at hx
  | .variant _ (a :: alts), hn, x, hx => by
    simp only [NomFree, nomFree, nomFreeAlts_iff] at hn
    obtain ⟨a', ha, hx⟩ := hx; exact hn a' ha x hx
  | .ptr _ σ, hn, x, hx => by
    simp only [hd, Head.Comp] at hx; subst hx; simpa [NomFree, nomFree] using hn
  | .pin _ σ, hn, x, hx => by
    rw [hd_pin] at hx; exact comp_hd d σ (by simpa [NomFree, nomFree] using hn) x hx
  | .ex as σ, hn, x, hx => by
    simp only [hd] at hx
    cases e : σ.hd d <;> rw [e] at hx <;> simp only [Head.ofEx, Head.Comp] at hx
    exact comp_hd d σ (by simpa [NomFree, nomFree] using hn) x (by rw [e]; exact hx)
  | .life π a σ, hn, x, hx => by
    simp only [NomFree, nomFree, Bool.and_eq_true] at hn
    by_cases h : d a
    · rw [hd_dead h] at hx; exact comp_hd d σ hn.2 x hx
    · rw [hd_alive (Bool.eq_false_iff.2 h)] at hx
      cases π with
      | edit C P =>
        simp only [Access.nomFree, Bool.and_eq_true] at hn
        simp only [Access.head] at hx
        split_ifs at hx
        · rcases hx with rfl | rfl | rfl
          exacts [hn.1.1, hn.1.2, hn.2]
        · exact hx.elim
      | «show» => simp only [Access.head, Head.Comp] at hx; subst hx; exact hn.2
      | read T => simp only [Access.head, Head.Comp] at hx; subst hx; simpa [Access.nomFree] using hn.1
      | none => simp [Access.head, Head.Comp] at hx
  | .val _, _, _, hx | .empty _, _, _, hx | .none _, _, _, hx | .fn _ _ _, _, _, hx => by simp [hd, Head.Comp] at hx
  | .nom _ _ _ _, hn, _, _ => by simp [NomFree, nomFree] at hn

variable [Leaf K B] in
theorem Share.comp_hdR (d : A → Bool) : ∀ σ : Share A K B, σ.NomFree → ∀ x, (σ.hdR d).Comp x → x.NomFree
  | .tuple σs, hn, x, hx => by
    simp only [NomFree, nomFree, nomFrees_iff] at hn; exact hn x hx
  | .variant _ [], _, _, hx => by simp [hdR, Head.Comp] at hx
  | .variant _ (a :: alts), hn, x, hx => by
    simp only [NomFree, nomFree, nomFreeAlts_iff] at hn
    obtain ⟨a', ha, hx⟩ := hx; exact hn a' ha x hx
  | .ptr _ σ, hn, x, hx => by
    simp only [hdR, Head.Comp] at hx; subst hx; simpa [NomFree, nomFree] using hn
  | .pin _ σ, hn, x, hx => by
    rw [hdR_pin] at hx; exact comp_hdR d σ (by simpa [NomFree, nomFree] using hn) x hx
  | .ex as σ, hn, x, hx => by
    simp only [hdR] at hx
    cases e : σ.hdR d <;> rw [e] at hx <;> simp only [Head.ofEx, Head.Comp] at hx
    exact comp_hdR d σ (by simpa [NomFree, nomFree] using hn) x (by rw [e]; exact hx)
  | .life π a σ, hn, x, hx => by
    simp only [NomFree, nomFree, Bool.and_eq_true] at hn
    by_cases hs : π = .show
    · subst hs; rw [hdR_show] at hx; exact comp_hdR d σ hn.2 x hx
    rw [hdR_life hs] at hx
    by_cases h : d a
    · simp only [h, ↓reduceIte] at hx; exact comp_hdR d σ hn.2 x hx
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hx
      cases π with
      | edit C P =>
        simp only [Access.nomFree, Bool.and_eq_true] at hn
        simp only [Access.headR] at hx
        split_ifs at hx
        · rcases hx with rfl | rfl | rfl
          exacts [hn.1.1, hn.1.2, hn.2]
        · exact hx.elim
      | «show» => exact absurd rfl hs
      | read T => simp only [Access.headR, Access.head, Head.Comp] at hx; subst hx; simpa [Access.nomFree] using hn.1
      | none => simp [Access.headR, Access.head, Head.Comp] at hx
  | .val _, _, _, hx | .empty _, _, _, hx | .none _, _, _, hx | .fn _ _ _, _, _, hx => by simp [hdR, Head.Comp] at hx
  | .nom _ _ _ _, hn, _, _ => by simp [NomFree, nomFree] at hn

section Map
variable {A' : Type} (ρ : A → A')

variable {ρ} {σ τ C P : Share A K B} {σs : List (Share A K B)} {π : Access A K B} {a : A} {b : B}
  {L : Layout B}

namespace Share
@[simp] theorem map_val {k : K} : (val k : Share A K B).map ρ = .val k := by simp [map]
@[simp] theorem map_empty : (empty L : Share A K B).map ρ = .empty L := by simp [map]
@[simp] theorem map_none : (none L : Share A K B).map ρ = .none L := by simp [map]
@[simp] theorem map_tuple : (tuple σs).map ρ = .tuple (σs.map (map ρ)) := by simp [map]
@[simp] theorem map_variant {alts : List (Nat × List (Share A K B))} :
    (variant b alts).map ρ = .variant b (alts.map fun a => (a.1, a.2.map (map ρ))) := by simp [map]
@[simp] theorem map_ptr : (ptr b σ).map ρ = .ptr b (σ.map ρ) := by simp [map]
@[simp] theorem map_life : (life π a σ).map ρ = .life (π.map ρ) (ρ a) (σ.map ρ) := by
  simp [map]
@[simp] theorem map_pin {x : Nat} : (pin x σ).map ρ = .pin x (σ.map ρ) := by simp [map]
@[simp] theorem map_fn {n : FnNode K} {as : List A} : (fn n as b).map ρ = .fn n (as.map ρ) b := by simp [map]
@[simp] theorem map_nom {as : List A} : (nom b kc as σs).map ρ = .nom b kc (as.map ρ) (σs.map (map ρ)) := by
  simp [map]
@[simp] theorem map_ex {as : List A} : (ex as σ).map ρ = .ex (as.map ρ) (σ.map ρ) := by simp [map]
end Share

@[simp] theorem Access.map_none : (Access.none : Access A K B).map ρ = .none := by simp [Access.map]
@[simp] theorem Access.map_edit : (Access.edit C P).map ρ = .edit (C.map ρ) (P.map ρ) := by
  simp [Access.map]
@[simp] theorem Access.map_show : (Access.show : Access A K B).map ρ = .show := by simp [Access.map]
@[simp] theorem Access.map_read : (Access.read T).map ρ = .read (T.map ρ) := by simp [Access.map]

variable [Leaf K B] in
mutual
@[simp] theorem Share.layout_map : ∀ σ : Share A K B, (σ.map ρ).layout = σ.layout
  | .tuple σs => by
    simp only [Share.map, Share.layout, Layout.tuple.injEq]; exact Share.layouts_map σs
  | .variant _ _ => by simp [Share.map, Share.layout]
  | .ptr _ σ => by simp [σ.layout_map]
  | .life π a σ => by simp [σ.layout_map]
  | .pin _ σ => by simp [σ.layout_map]
  | .ex _ σ => by simp [σ.layout_map]
  | .val _ | .empty _ | .none _ => by simp
  | .nom _ _ _ _ | .fn _ _ _ => by simp [Share.map, Share.layout]

theorem Share.layouts_map : ∀ σs : List (Share A K B),
    Share.layouts (Share.maps ρ σs) = Share.layouts σs
  | [] => rfl
  | σ :: σs => by simp only [Share.maps, Share.layouts, σ.layout_map, Share.layouts_map σs]
end

variable [Leaf K B] in
theorem Head.layout_map (h : Head A K B) : (h.map ρ).layout = h.layout := by
  cases h <;> simp [map, layout, Function.comp_def]

variable [Leaf K B] in
theorem Head.ofEx_map (as : List A) (h : Head A K B) :
    Head.ofEx (as.map ρ) (h.map ρ) = (Head.ofEx as h).map ρ := by
  cases h <;> simp [Head.ofEx, Head.map, Head.layout, Function.comp_def]

@[simp] theorem Share.pinOf_map : ∀ σ : Share A K B, (σ.map ρ).pinOf = σ.pinOf
  | .pin _ _ => rfl
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .life _ _ _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => by
    simp [Share.pinOf, Share.map]

variable [Leaf K B] in
theorem Share.hollow_map (d : A' → Bool) : ∀ σ : Share A K B, (σ.map ρ).hollow d = σ.hollow (d ∘ ρ)
  | .life π a σ => by
    have := Share.hollow_map d σ
    cases π <;> simp_all [Share.hollow]
  | .pin _ σ => by simp [Share.hollow, Share.hollow_map d σ]
  | .ptr _ σ => by simp [Share.hollow, Share.hollow_map d σ]
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .none _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => by
    simp [Share.hollow, Share.map]

variable [Leaf K B] in
theorem Head.hollow_map (d : A' → Bool) (h : Head A K B) : (h.map ρ).hollow d = h.hollow (d ∘ ρ) := by
  cases h <;> simp [map, hollow, Share.hollow_map]

variable [Leaf K B] in
@[simp] theorem Share.silent_map (d : A' → Bool) : ∀ σ : Share A K B, (σ.map ρ).silent d = σ.silent (d ∘ ρ)
  | .life π a σ => by
    have := Share.silent_map d σ
    cases π <;> simp [Share.silent, this, Share.hollow_map]
  | .pin _ σ => by simp [Share.silent, Share.silent_map d σ]
  | .val _ | .empty _ | .tuple _ | .variant _ _ | .ptr _ _ | .none _ | .nom _ _ _ _ | .fn _ _ _ | .ex _ _ => by
    simp [Share.silent, Share.map]

variable [Leaf K B] in
theorem Share.hd_map (d : A' → Bool) :
    ∀ σ : Share A K B, (σ.map ρ).hd d = (σ.hd (d ∘ ρ)).map ρ
  | .life π a σ => by
    by_cases h : d (ρ a)
    · simp [hd, h, hd_map d σ]
    · cases π <;> simp [hd, h, Head.map]
      split_ifs <;> rfl
  | .pin _ σ => by simp [hd, hd_map d σ]
  | .ex as σ => by simp only [map_ex, hd, hd_map d σ, Head.ofEx_map]
  | .val _ | .empty _ | .tuple _ | .variant _ [] | .variant _ (_ :: _) | .ptr _ _ | .none _ | .fn _ _ _ =>
    by simp [hd, Head.map, Share.map, Share.mapAlts]
  | .nom b kc as σs => by
    simp only [hd, map, maps_eq, Leaf.unfoldEx_map, Head.ofNomAlts_map]

variable [Leaf K B] in
theorem Share.hdR_map (d : A' → Bool) :
    ∀ σ : Share A K B, (σ.map ρ).hdR d = (σ.hdR (d ∘ ρ)).map ρ
  | .life π a σ => by
    by_cases hs : π = .show
    · subst hs; simp [Share.hdR_map d σ]
    · rw [map_life, hdR_life (by cases π <;> simp_all), hdR_life hs]
      by_cases h : d (ρ a)
      · simp [h, Share.hdR_map d σ]
      · cases π <;> simp_all [Head.map, Share.hollow_map]
        split_ifs <;> rfl
  | .pin _ σ => by simp [Share.hdR_map d σ]
  | .ex as σ => by simp only [map_ex, hdR, hdR_map d σ, Head.ofEx_map]
  | .val _ | .empty _ | .tuple _ | .variant _ [] | .variant _ (_ :: _) | .ptr _ _ | .none _ | .fn _ _ _ =>
    by simp [hdR, Head.map, Share.map, Share.mapAlts]
  | .nom b kc as σs => by
    simp only [hdR, map, maps_eq, Leaf.unfoldEx_map, Head.ofNomAlts_map]

end Map

section Complete
variable [Leaf K B]

/-- A gap when `d` holds the dead atoms: `none`, or an access whose atom lives (an `edit` only over a silent
    continuation), reached through tuples, variants, existential packings, unfoldings, pins and dead lives. -/
inductive Share.Gap (d : A → Bool) : Share A K B → Prop
  | none {L : Layout B} : Gap d (.none L)
  | live {π : Access A K B} {a : A} {σ : Share A K B} : (∀ C P, π ≠ .edit C P) → d a = false →
      Gap d (.life π a σ)
  | liveEdit {C P : Share A K B} {a : A} {σ : Share A K B} : d a = false → σ.silent d = true →
      Gap d (.life (.edit C P) a σ)
  | dead {π : Access A K B} {a : A} {σ : Share A K B} : d a = true → Gap d σ → Gap d (.life π a σ)
  | pin {x : Nat} {σ : Share A K B} : Gap d σ → Gap d (.pin x σ)
  | tuple {σs : List (Share A K B)} {σ : Share A K B} : σ ∈ σs → Gap d σ → Gap d (.tuple σs)
  | variant {b : B} {alts : List (Nat × List (Share A K B))} {a : Nat × List (Share A K B)} {σ : Share A K B} :
      a ∈ alts → σ ∈ a.2 → Gap d σ → Gap d (.variant b alts)
  | ex {as : List A} {b : B} {alts : List (Nat × List (Share A K B))} {σ : Share A K B} :
      σ.hd d = .variant b alts → Gap d σ → Gap d (.ex as σ)
  | nom {b : B} {kc : K} {as : List A} {σs : List (Share A K B)} {alt : NomAlt A K B}
      {γs : Fin alt.exCount → A} {σ : Share A K B} :
      alt ∈ Leaf.unfoldEx b kc as σs → σ ∈ alt.inst γs → Gap d σ → Gap d (.nom b kc as σs)

/-- Complete: no gap. -/
def Share.complete (d : A → Bool) (σ : Share A K B) : Prop := ¬ σ.Gap d

def Head.Gap (d : A → Bool) : Head A K B → Prop
  | .tuple σs => ∃ σ ∈ σs, σ.Gap d
  | .variant _ alts => ∃ a ∈ alts, ∃ σ ∈ a.2, σ.Gap d
  | .ex _ _ alts => ∃ a ∈ alts, ∃ σ ∈ a.2, σ.Gap d
  | .nom _ alts => ∃ alt ∈ alts, ∃ γs : Fin alt.exCount → A, ∃ σ ∈ alt.inst γs, σ.Gap d
  | .none _ | .edit _ _ _ _ _ | .show _ _ | .read _ _ => True
  | _ => False

def Head.complete (d : A → Bool) (h : Head A K B) : Prop := ¬ h.Gap d

namespace Share
variable {d : A → Bool}

theorem completeB_eq_false_iff : ∀ σ : Share A K B, σ.NomFree → (σ.completeB d = false ↔ σ.Gap d) := by
  intro σ
  induction h : σ.size using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
  subst h
  intro hn
  cases σ with
  | val | empty | ptr | fn => simp only [completeB, Bool.true_eq_false, false_iff]; intro g; cases g
  | none => simp only [completeB, true_iff]; exact .none
  | nom => simp [NomFree, nomFree] at hn
  | tuple σs =>
    simp only [NomFree, nomFree, nomFrees_iff] at hn
    rw [← Bool.not_eq_true, completeB_tuple]
    simp only [not_forall, exists_prop]
    constructor
    · rintro ⟨τ, hτ, hc⟩
      exact .tuple hτ ((ih _ (size_lt_of_mem hτ) τ rfl (hn τ hτ)).1 (Bool.eq_false_iff.2 hc))
    · intro g; cases g with
      | tuple hτ g => exact ⟨_, hτ, Bool.eq_false_iff.1 ((ih _ (size_lt_of_mem hτ) _ rfl (hn _ hτ)).2 g)⟩
  | variant b alts =>
    simp only [NomFree, nomFree, nomFreeAlts_iff] at hn
    rw [← Bool.not_eq_true, completeB_variant]
    simp only [not_forall, exists_prop]
    constructor
    · rintro ⟨a, ha, τ, hτ, hc⟩
      exact .variant ha hτ ((ih _ (size_lt_of_mem_variant (b := b) (show (a.1, a.2) ∈ alts from ha) hτ) τ
        rfl (hn a ha τ hτ)).1 (Bool.eq_false_iff.2 hc))
    · intro g; cases g with
      | variant ha hτ g =>
        exact ⟨_, ha, _, hτ, Bool.eq_false_iff.1 ((ih _ (size_lt_of_mem_variant (b := b)
          (show (_, _) ∈ alts from ha) hτ) _ rfl (hn _ ha _ hτ)).2 g)⟩
  | pin x τ =>
    have := ih τ.size (by simp [size]) τ rfl (by simpa [NomFree, nomFree] using hn)
    simp only [completeB]
    exact ⟨fun h => .pin (this.1 h), fun g => by cases g with | pin g => exact this.2 g⟩
  | ex as τ =>
    have hτ := ih τ.size (by simp [size]) τ rfl (by simpa [NomFree, nomFree] using hn)
    simp only [completeB]
    cases eh : τ.hd d with
    | variant b alts =>
      exact ⟨fun h => .ex eh (hτ.1 h), fun g => by cases g with | ex _ g => exact hτ.2 g⟩
    | _ =>
      simp only [Bool.true_eq_false, false_iff]
      intro g; cases g with | ex eh' _ => rw [eh] at eh'; cases eh'
  | life π a τ =>
    have ht := ih τ.size (by simp only [size]; omega) τ rfl
      (by simp only [NomFree, nomFree, Bool.and_eq_true] at hn; exact hn.2)
    cases π with
    | edit C P =>
      cases hd : d a
      · simp only [completeB, hd, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          Bool.not_eq_false']
        exact ⟨fun hs => .liveEdit hd hs, fun g => by
          cases g with
          | live h _ => exact absurd rfl (h C P)
          | liveEdit _ hs => exact hs
          | dead h _ => rw [hd] at h; cases h⟩
      · simp only [completeB, hd, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
        exact ⟨fun h => .dead hd (ht.1 h), fun g => by
          cases g with
          | live _ h => rw [hd] at h; cases h
          | liveEdit h _ => rw [hd] at h; cases h
          | dead _ g => exact ht.2 g⟩
    | _ =>
      cases hd : d a
      · simp only [completeB, hd, Bool.false_and, true_iff]; exact .live (fun _ _ h => by cases h) hd
      · simp only [completeB, hd, Bool.true_and]
        exact ⟨fun h => .dead hd (ht.1 h), fun g => by
          cases g with
          | live _ h => rw [hd] at h; cases h
          | dead _ g => exact ht.2 g⟩

theorem completeB_iff {σ : Share A K B} (hn : σ.NomFree) : σ.completeB d = true ↔ σ.complete d := by
  rw [complete, ← completeB_eq_false_iff σ hn]; simp

noncomputable instance (σ : Share A K B) : Decidable (σ.complete d) :=
  if hn : σ.NomFree then decidable_of_iff _ (completeB_iff hn) else Classical.dec _

@[simp] theorem complete_tuple {σs : List (Share A K B)} :
    (tuple σs).complete d ↔ ∀ σ ∈ σs, σ.complete d :=
  ⟨fun h _ hσ g => h (.tuple hσ g), fun h g => by cases g with | tuple hσ g => exact h _ hσ g⟩

@[simp] theorem complete_variant {b : B} {alts : List (Nat × List (Share A K B))} :
    (variant b alts).complete d ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.complete d :=
  ⟨fun h _ ha _ hσ g => h (.variant ha hσ g), fun h g => by
    cases g with | variant ha hσ g => exact h _ ha _ hσ g⟩

@[simp] theorem complete_val {k : K} : (val k : Share A K B).complete d := fun g => by cases g
@[simp] theorem complete_empty {L : Layout B} : (empty L : Share A K B).complete d := fun g => by cases g
@[simp] theorem complete_ptr {b : B} {σ : Share A K B} : (ptr b σ).complete d := fun g => by cases g
@[simp] theorem complete_fn {n : FnNode K} {as : List A} {b : B} : (fn n as b : Share A K B).complete d :=
  fun g => by cases g
@[simp] theorem not_complete_none {L : Layout B} : ¬ (none L : Share A K B).complete d := fun h => h .none
@[simp] theorem complete_pin {x : Nat} {σ : Share A K B} : (pin x σ).complete d ↔ σ.complete d :=
  ⟨fun h g => h (.pin g), fun h g => by cases g with | pin g => exact h g⟩

@[simp] theorem complete_ex_variant {as : List A} {b : B} {a : Nat × List (Share A K B)}
    {alts : List (Nat × List (Share A K B))} :
    (ex as (.variant b (a :: alts))).complete d ↔ (variant b (a :: alts)).complete d :=
  ⟨fun h g => h (.ex rfl g), fun h g => by cases g with | ex _ g => exact h g⟩

/-- Completeness of a life, as the Bool reads it. -/
theorem complete_life_iff {π : Access A K B} {a : A} {σ : Share A K B} :
    (life π a σ).complete d ↔ match π with
      | .edit _ _ => (d a = true ∧ σ.complete d) ∨ (d a = false ∧ σ.silent d = false)
      | _ => d a = true ∧ σ.complete d := by
  unfold complete
  cases π with
  | edit C P =>
    cases hd : d a
    · simp only [Bool.false_eq_true, false_and, true_and, false_or]
      refine ⟨fun h => Bool.eq_false_iff.2 fun hs => h (.liveEdit hd hs), fun hs g => ?_⟩
      cases g with
      | live h _ => exact h C P rfl
      | liveEdit _ h => rw [hs] at h; cases h
      | dead h _ => rw [hd] at h; cases h
    · simp only [true_and, Bool.true_eq_false, false_and, or_false]
      refine ⟨fun h g => h (.dead hd g), fun h g => ?_⟩
      cases g with
      | live _ h => rw [hd] at h; cases h
      | liveEdit h _ => rw [hd] at h; cases h
      | dead _ g => exact h g
  | _ =>
    cases hd : d a
    · simp only [Bool.false_eq_true, false_and, iff_false, not_not]
      exact .live (fun _ _ h => by cases h) hd
    · simp only [true_and]
      refine ⟨fun h g => h (.dead hd g), fun h g => ?_⟩
      cases g with
      | live _ h => rw [hd] at h; cases h
      | dead _ g => exact h g

theorem gap_hd : ∀ σ : Share A K B, (σ.hd d).Gap d ↔ σ.Gap d
  | .val _ | .empty _ | .ptr _ _ | .fn _ _ _ => by simp only [hd, Head.Gap, false_iff]; intro g; cases g
  | .none _ => by simp only [hd, Head.Gap, true_iff]; exact .none
  | .tuple _ => ⟨fun ⟨_, h, g⟩ => .tuple h g, fun g => by cases g with | tuple h g => exact ⟨_, h, g⟩⟩
  | .variant _ [] => by simp only [hd, Head.Gap, false_iff]; intro g; cases g with | variant h _ _ => cases h
  | .variant _ (_ :: _) => ⟨fun ⟨_, ha, _, h, g⟩ => .variant ha h g, fun g => by
      cases g with | variant ha h g => exact ⟨_, ha, _, h, g⟩⟩
  | .ex as σ => by
    simp only [hd]
    cases eh : σ.hd d with
    | variant b alts =>
      simp only [Head.ofEx, Head.Gap]
      have hih := gap_hd σ
      rw [eh] at hih
      exact ⟨fun g => .ex eh (hih.1 g), fun g => by cases g with | ex _ g => exact hih.2 g⟩
    | _ =>
      simp only [Head.ofEx, Head.Gap, false_iff]
      intro g; cases g with | ex eh' _ => rw [eh] at eh'; cases eh'
  | .nom b kc as σs => by
    simp only [hd]
    cases e : Leaf.unfoldEx b kc as σs with
    | nil =>
      simp only [Head.ofNomAlts, Head.Gap, false_iff]
      intro g; cases g with | nom h _ _ => rw [e] at h; cases h
    | cons x xs =>
      simp only [Head.ofNomAlts]
      split_ifs with hz
      · simp only [Head.Gap]
        constructor
        · rintro ⟨p, hp, τ, hτ, g⟩
          obtain ⟨alt, halt, h0, rfl⟩ := NomAlt.mem_toPlain_iff.1 hp
          exact .nom (e ▸ halt) hτ g
        · intro g; cases g with
          | @nom _ _ _ _ alt γs τ ha hτ g =>
            rw [e] at ha
            have h0 : alt.exCount = 0 := NomAlt.allZero_iff.1 hz alt ha
            rw [NomAlt.inst_zero h0] at hτ
            exact ⟨(alt.tag, alt.inst0 h0), NomAlt.mem_toPlain_iff.2 ⟨alt, ha, h0, rfl⟩, τ, hτ, g⟩
      · simp only [Head.Gap]
        exact ⟨fun ⟨alt, ha, γs, τ, hτ, g⟩ => .nom (e ▸ ha) hτ g, fun g => by
          cases g with | nom ha hτ g => exact ⟨_, e ▸ ha, _, _, hτ, g⟩⟩
  | .pin _ σ => by
    rw [hd_pin, gap_hd σ]
    exact ⟨.pin, fun g => by cases g with | pin g => exact g⟩
  | .life π a σ => by
    cases hd : d a
    · rw [hd_alive hd]
      cases π with
      | edit C P =>
        simp only [Access.head]
        split_ifs with hs
        · simp only [Head.Gap, true_iff]; exact .liveEdit hd hs
        · simp only [Head.Gap, false_iff]; intro g
          cases g with
          | live h _ => exact h C P rfl
          | liveEdit _ h => exact hs h
          | dead h _ => rw [hd] at h; cases h
      | _ => simp only [Access.head, Head.Gap, true_iff]; exact .live (fun _ _ h => by cases h) hd
    · rw [hd_dead hd, gap_hd σ]
      exact ⟨.dead hd, fun g => by
        cases g with
        | live _ h => rw [hd] at h; cases h
        | liveEdit h _ => rw [hd] at h; cases h
        | dead _ g => exact g⟩

end Share

noncomputable instance {d : A → Bool} (h : Head A K B) : Decidable (h.complete d) := by
  unfold Head.complete
  cases h with
  | tuple σs => exact decidable_of_iff (∀ σ ∈ σs, σ.complete d) (by simp [Head.Gap, Share.complete])
  | variant b alts =>
    exact decidable_of_iff (∀ a ∈ alts, ∀ σ ∈ a.2, σ.complete d) (by simp [Head.Gap, Share.complete])
  | ex as b alts =>
    exact decidable_of_iff (∀ a ∈ alts, ∀ σ ∈ a.2, σ.complete d) (by simp [Head.Gap, Share.complete])
  | nom b alts => exact Classical.dec _
  | _ => simp only [Head.Gap]; infer_instance

@[simp] theorem Head.complete_ptr {d : A → Bool} {b : B} {σ : Share A K B} : (Head.ptr b σ).complete d :=
  fun h => h

section HeadComplete
variable {d : A → Bool}
@[simp] theorem Head.complete_tuple {σs : List (Share A K B)} :
    (Head.tuple σs).complete d ↔ ∀ σ ∈ σs, σ.complete d := by simp [Head.complete, Head.Gap, Share.complete]
@[simp] theorem Head.complete_variant {b : B} {alts : List (Nat × List (Share A K B))} :
    (Head.variant b alts).complete d ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.complete d := by
  simp [Head.complete, Head.Gap, Share.complete]
@[simp] theorem Head.complete_ex {as : List A} {b : B} {alts : List (Nat × List (Share A K B))} :
    (Head.ex as b alts).complete d ↔ ∀ a ∈ alts, ∀ σ ∈ a.2, σ.complete d := by
  simp [Head.complete, Head.Gap, Share.complete]
@[simp] theorem Head.complete_nom {b : B} {alts : List (NomAlt A K B)} :
    (Head.nom b alts).complete d ↔ ∀ alt ∈ alts, ∀ (γs : Fin alt.exCount → A), ∀ σ ∈ alt.inst γs, σ.complete d := by
  simp [Head.complete, Head.Gap, Share.complete]
@[simp] theorem Head.complete_absurd {L : Layout B} : (Head.absurd L : Head A K B).complete d := fun h => h
@[simp] theorem Head.complete_val {k : K} : (Head.val k : Head A K B).complete d := fun h => h
@[simp] theorem Head.complete_empty {L : Layout B} : (Head.empty L : Head A K B).complete d := fun h => h
@[simp] theorem Head.not_complete_none {L : Layout B} : ¬ (Head.none L : Head A K B).complete d :=
  fun h => h trivial
@[simp] theorem Head.not_complete_edit {C P σ : Share A K B} {a : A} {L : Layout B} :
    ¬ (Head.edit C P a σ L).complete d := fun h => h trivial
@[simp] theorem Head.not_complete_show {T : Share A K B} {L : Layout B} : ¬ (Head.show T L).complete d :=
  fun h => h trivial
@[simp] theorem Head.not_complete_read {T : Share A K B} {L : Layout B} : ¬ (Head.read T L).complete d :=
  fun h => h trivial
end HeadComplete

theorem Share.complete_hd (d : A → Bool) (σ : Share A K B) :
    (σ.hd d).complete d ↔ σ.complete d :=
  not_congr (Share.gap_hd σ)

section CompleteMap

private theorem Share.gap_map_transfer {A' : Type} {d : A' → Bool} {x : Share A' K B} (g : x.Gap d) :
    ∀ {A₀ : Type} (f₁ f₂ : A₀ → A') (σ : Share A₀ K B),
      d ∘ f₁ = d ∘ f₂ → x = σ.map f₁ → (σ.map f₂).Gap d := by
  induction g with
  | none => intro _ f₁ f₂ σ _ e; cases σ <;> simp [Share.map] at e; exact .none
  | live h hd =>
    intro _ f₁ f₂ σ ef e
    cases σ with
    | life π a τ =>
      simp only [Share.map, Share.life.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine .live (fun C P hπ => ?_) ?_
      · cases π <;> simp [Access.map] at hπ; exact h _ _ rfl
      · have ha : d (f₁ a) = d (f₂ a) := congrFun ef a
        simpa [← ha] using hd
    | _ => simp [Share.map] at e
  | liveEdit hd hs =>
    intro _ f₁ f₂ σ ef e
    cases σ with
    | life π a τ =>
      cases π with
      | edit C P =>
        simp only [Share.map, Access.map, Share.life.injEq, Access.edit.injEq] at e
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
        have ha : d (f₁ a) = d (f₂ a) := congrFun ef a
        refine .liveEdit (by simpa [← ha] using hd) ?_
        rw [Share.silent_map, ← ef, ← Share.silent_map]; exact hs
      | _ => simp [Share.map, Access.map] at e
    | _ => simp [Share.map] at e
  | dead hd _ ih =>
    intro _ f₁ f₂ σ ef e
    cases σ with
    | life π a τ =>
      simp only [Share.map, Share.life.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have ha : d (f₁ a) = d (f₂ a) := congrFun ef a
      exact .dead (by simpa [← ha] using hd) (ih f₁ f₂ τ ef rfl)
    | _ => simp [Share.map] at e
  | pin _ ih =>
    intro _ f₁ f₂ σ ef e
    cases σ with
    | pin y τ =>
      simp only [Share.map, Share.pin.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact .pin (ih f₁ f₂ τ ef rfl)
    | _ => simp [Share.map] at e
  | tuple hm _ ih =>
    intro _ f₁ f₂ σ ef e
    cases σ with
    | tuple σs =>
      simp only [Share.map, Share.tuple.injEq, Share.maps_eq] at e
      subst e
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hm
      simp only [Share.map, Share.maps_eq]
      exact .tuple (List.mem_map_of_mem hτ) (ih f₁ f₂ τ ef rfl)
    | _ => simp [Share.map] at e
  | variant ha hm _ ih =>
    intro _ f₁ f₂ σ ef e
    cases σ with
    | variant b alts =>
      simp only [Share.map, Share.variant.injEq, Share.mapAlts_eq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hm
      simp only [Share.map, Share.mapAlts_eq]
      exact .variant (a := (a.1, a.2.map (Share.map f₂)))
        (List.mem_map_of_mem (f := fun a => (a.1, a.2.map (Share.map f₂))) ha')
        (List.mem_map_of_mem hτ) (ih f₁ f₂ τ ef rfl)
    | _ => simp [Share.map] at e
  | ex eh _ ih =>
    intro _ f₁ f₂ σ ef e
    cases σ with
    | ex as₀ τ =>
      simp only [Share.map, Share.ex.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [Share.hd_map] at eh
      cases eh₀ : τ.hd (d ∘ f₁) with
      | variant b₀ alts₀ =>
        have eh' : (τ.map f₂).hd d = Head.variant b₀ (alts₀.map fun a => (a.1, a.2.map (Share.map f₂))) := by
          rw [Share.hd_map, ← ef, eh₀]; rfl
        exact .ex eh' (ih f₁ f₂ τ ef rfl)
      | _ => rw [eh₀] at eh; simp [Head.map] at eh
    | _ => simp [Share.map] at e
  | @nom b' kc' as' σs' alt' γs τ' ha hm _ ih =>
    intro A₀ f₁ f₂ σ ef e
    cases σ with
    | nom b kc as σs =>
      simp only [Share.map, Share.nom.injEq, Share.maps_eq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      rw [Leaf.unfoldEx_map] at ha
      obtain ⟨⟨tag, m, fs⟩, halt, rfl⟩ := List.mem_map.1 ha
      have hm' : τ' ∈ fs.map (Share.map (Sum.elim γs f₁)) := by
        rwa [← NomAlt.inst_map f₁ ⟨tag, m, fs⟩ γs]
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.1 hm'
      have ef' : d ∘ Sum.elim γs f₁ = d ∘ Sum.elim γs f₂ := by
        funext x; cases x with
        | inl i => rfl
        | inr a => exact congrFun ef a
      have hg := ih (Sum.elim γs f₁) (Sum.elim γs f₂) φ ef' rfl
      simp only [Share.map, Share.maps_eq]
      refine .nom (alt := (NomAlt.mk tag m fs).map f₂) (γs := γs) ?_ ?_ hg
      · rw [Leaf.unfoldEx_map]; exact List.mem_map_of_mem halt
      · change φ.map (Sum.elim γs f₂) ∈ ((NomAlt.mk tag m fs).map f₂).inst γs
        rw [NomAlt.inst_map f₂ ⟨tag, m, fs⟩ γs]; exact List.mem_map_of_mem hφ
    | _ => simp [Share.map] at e

theorem Share.gap_map_eq {A₀ A' : Type} {d : A' → Bool} {f₁ f₂ : A₀ → A'} (ef : d ∘ f₁ = d ∘ f₂)
    (σ : Share A₀ K B) : (σ.map f₁).Gap d ↔ (σ.map f₂).Gap d :=
  ⟨fun g => Share.gap_map_transfer g f₁ f₂ σ ef rfl, fun g => Share.gap_map_transfer g f₂ f₁ σ ef.symm rfl⟩

theorem Head.complete_map_eq {A₀ A' : Type} {d : A' → Bool} {f₁ f₂ : A₀ → A'} (ef : d ∘ f₁ = d ∘ f₂)
    (h : Head A₀ K B) : (h.map f₁).complete d ↔ (h.map f₂).complete d := by
  unfold Head.complete
  cases h with
  | nom b alts =>
    simp only [Head.map, Head.Gap, List.mem_map, exists_exists_and_eq_and]
    refine not_congr (exists_congr fun ⟨tag, m, fs⟩ => and_congr_right fun _ => exists_congr fun γs => ?_)
    have h1 := NomAlt.inst_map f₁ ⟨tag, m, fs⟩ γs
    have h2 := NomAlt.inst_map f₂ ⟨tag, m, fs⟩ γs
    simp only [h1, h2, List.mem_map, exists_exists_and_eq_and]
    have ef' : d ∘ Sum.elim γs f₁ = d ∘ Sum.elim γs f₂ := by
      funext x; cases x with
      | inl i => rfl
      | inr a => exact congrFun ef a
    exact exists_congr fun φ => and_congr_right fun _ => Share.gap_map_eq ef' φ
  | tuple _ | variant _ _ | ex _ _ _ => simp [Head.map, Head.Gap, Share.gap_map_eq ef]
  | val _ | empty _ | ptr _ _ | none _ | edit _ _ _ _ _ | absurd _ | «show» _ _ | read _ _ | fn _ _ _ =>
    simp [Head.map, Head.Gap]

end CompleteMap

end Complete

end BorrowCheck.BL
