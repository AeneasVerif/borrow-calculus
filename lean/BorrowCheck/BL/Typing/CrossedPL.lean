module

public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BL.Sem.Crossed
public import BorrowCheck.PL.Proofs.Determinism.Comparison

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! PL evaluates a place along what it crosses. -/

namespace BorrowCheck.BL

variable [Adts]

open BorrowCheck.BC FromBC
open BorrowCheck.PL BorrowCheck.PL.Logic
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [PLDecls D] [AdtsDecls D]

theorem read_append {v u w : Value} {P Q : PL.PathElems} (h : Read v P u) (h' : Read u Q w) :
    Read v (P ++ Q) w := by
  induction h with
  | empty hP hw => subst hP hw; simpa using h'
  | fieldTuple hv hi hP _ ih => subst hP; exact .fieldTuple hv hi rfl (ih h')
  | fieldAdt hv hi hP _ ih => subst hP; exact .fieldAdt hv hi rfl (ih h')

theorem stateRead_field {S : State} {π : PL.Path} {vs : List Value} {i : Nat}
    (h : StateRead S π (.tuple vs)) (hi : i < vs.length) : StateRead S (π ++ [PL.PathElem.field i]) vs[i] := by
  obtain ⟨hπ, hlook, hread⟩ := h
  subst hπ
  exact .base rfl hlook (read_append hread (.fieldTuple rfl hi rfl (.empty rfl rfl)))

theorem stateRead_cfield {S : State} {π : PL.Path} {T : String} {c : Nat} {τs : List Ty}
    {vs : List Value} {i : Nat} (h : StateRead S π (.adt T c τs vs)) (hi : i < vs.length) :
    StateRead S (π ++ [PL.PathElem.field i]) vs[i] := by
  obtain ⟨hπ, hlook, hread⟩ := h
  subst hπ
  exact .base rfl hlook (read_append hread (.fieldAdt rfl hi rfl (.empty rfl rfl)))

omit [PLHeapGS GF] [WpGS GF] [PLDecls D] in
/-- The head of a constructor of layout `adt T …` holds a value of the ADT `T`. -/
theorem isConOf_name {T T' : String} {ss : List BC.Shape} {n : Nat} {τs : List Ty}
    (h : IsConOf D (.adt T ss) n T' τs) : T' = T := by
  obtain ⟨τ, ⟨τ', hl, hc⟩, -, hL⟩ := h
  simp only [PL.Value.HasLayout, PL.Value.layout, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hl
  obtain ⟨_, -, rfl⟩ := hl
  rw [layoutOf, ← hc.toShape] at hL
  simp only [Ty.shape, Layout.ofShape, Layout.base.injEq, BC.Shape.adt.injEq] at hL
  exact hL.1

theorem stateReadC_field {S : State} {π : PL.Path} {cs : List Nat} {vs : List Value} {i : Nat}
    (h : StateReadC S π cs (.tuple vs)) (hi : i < vs.length) : StateReadC S (π ++ [PL.PathElem.field i]) cs vs[i] := by
  simpa using h.append (.fieldTuple hi .empty)

theorem stateReadC_cfield {S : State} {π : PL.Path} {cs : List Nat} {T : String} {c : Nat} {τs : List Ty}
    {vs : List Value} {i : Nat} (h : StateReadC S π cs (.adt T c τs vs)) (hi : i < vs.length) :
    StateReadC S (π ++ [PL.PathElem.field i]) (cs ++ [c]) vs[i] :=
  h.append (.fieldAdt hi .empty)

omit [WpGS GF] in
/-- The crossed heads, and whatever reads the state at the end, let PL evaluate the place. -/
theorem crossed_eval_with {S : State} {ℓ' : PLoc} {X : IProp GF} {φ : Value → Prop}
    (hX : ⊢@{IProp GF} stateInterp D S -∗ X -∗ ⌜∃ v, StateReadC S ℓ'.path ℓ'.kind.tags v ∧ φ v⌝) {P : List Proj} :
    ∀ {k : CellKind} {π : PL.Path},
      ⊢@{IProp GF} stateInterp D S -∗ crossed (GF := GF) (⟨k, π⟩ : PLoc) P ℓ' -∗ X -∗
        ⌜∃ v₀ v, StateReadC S π k.tags v₀ ∧ PlaceEval D S π v₀ P v ℓ'.path ∧ φ v⌝ := by
  induction P with
  | nil =>
    intro k π
    simp only [crossed]
    iintro HS %h Hpt
    subst h
    icases hX $$ HS Hpt with %hr
    ipureintro
    obtain ⟨v, hr, hφ⟩ := hr
    exact ⟨v, v, hr, .base rfl rfl rfl, hφ⟩
  | cons e P ih =>
    intro k π
    cases e with
    | deref =>
      simp only [crossed]
      iintro HS ⟨%b, %ℓ₁, %L, Hp, -, Hc⟩ Hpt
      icases +keep ptr_deref (ℓ := (⟨k, π⟩ : PLoc)) $$ HS Hp with %hptr
      icases ih (k := ℓ₁.kind) (π := ℓ₁.path) $$ HS Hc Hpt with %hih
      ipureintro
      obtain ⟨τ, τ', hr, hp, hc⟩ := hptr
      obtain ⟨v₀, v, hv₀, he, hφ⟩ := hih
      exact ⟨_, v, hr, .deref rfl rfl hv₀.read hp (hc _ hv₀) he, hφ⟩
    | tupleField i =>
      simp only [crossed]
      iintro HS ⟨%n, %hi, Hn, Hc⟩ Hpt
      icases +keep shapeAt_readC (D := D) (S := S) (k := k) (π := π) (s := .tuple n) $$ HS Hn with %hsh
      icases ih (k := k) (π := π ++ [PL.PathElem.field i]) $$ HS Hc Hpt with %hih
      ipureintro
      obtain ⟨u, hu, hs⟩ := hsh
      obtain ⟨vs, rfl, hl⟩ := shapeOf_eq_some hs
      simp only [Shape.build, Shape.arity] at hu hl
      subst hl
      obtain ⟨v₁, v, hv₁, he, hφ⟩ := hih
      obtain rfl := (StateReadC.deterministic hv₁ (stateReadC_field hu hi)).2
      exact ⟨_, v, hu, .fieldTuple rfl hi rfl he, hφ⟩
    | consField T c i =>
      simp only [crossed]
      iintro HS ⟨%ss, %m, %hi, Hn, Hc⟩ Hpt
      icases (show Mem.cnode (GF := GF) (⟨k, π⟩ : PLoc) (.adt T ss) c m ⊢
          iprop(∃ T' τs, ⌜IsConOf D (.adt T ss) c T' τs⌝ ∗ shapeAt k π (.adt T' c τs m)) from .rfl) $$ Hn
        with ⟨%T', %τs, %hcon, Hn⟩
      icases +keep shapeAt_readC (D := D) (S := S) (k := k) (π := π) (s := .adt T' c τs m) $$ HS Hn with %hsh
      icases ih (k := ⟨k.area, k.tags ++ [c]⟩) (π := π ++ [PL.PathElem.field i]) $$ HS Hc Hpt with %hih
      ipureintro
      obtain rfl := isConOf_name hcon
      obtain ⟨u, hu, hs⟩ := hsh
      obtain ⟨vs, rfl, hl⟩ := shapeOf_eq_some hs
      simp only [Shape.build, Shape.arity] at hu hl
      subst hl
      obtain ⟨v₁, v, hv₁, he, hφ⟩ := hih
      obtain rfl := (StateReadC.deterministic hv₁ (stateReadC_cfield hu hi)).2
      exact ⟨_, v, hu, .fieldAdt rfl hi rfl he, hφ⟩

omit [WpGS GF] in
theorem crossed_eval {S : State} {P : List Proj} {k : CellKind} {π : PL.Path} {ℓ' : PLoc} {v : Value} :
    ⊢@{IProp GF} stateInterp D S -∗ crossed (GF := GF) (⟨k, π⟩ : PLoc) P ℓ' -∗
      pointsTo ℓ'.kind ℓ'.path v -∗
      ⌜∃ v₀, StateRead S π v₀ ∧ PlaceEval D S π v₀ P v ℓ'.path⌝ := by
  iintro HS Hc Hpt
  icases crossed_eval_with (φ := fun u => u = v) (X := pointsTo ℓ'.kind ℓ'.path v)
    (by iintro HS Hpt; icases pointsTo_readC $$ HS Hpt with %hr; ipureintro; exact ⟨v, hr, rfl⟩)
    $$ HS Hc Hpt with %h
  ipureintro
  obtain ⟨v₀, u, hr, he, rfl⟩ := h
  exact ⟨v₀, hr.read, he⟩

set_option linter.unusedSectionVars false in
/-- The crossed heads let PL evaluate the place. -/
theorem place_crossed {S : State} {E : PL.Env} {x : String} {b : BlockId} {P : List Proj} {ℓ' : PLoc}
    {v : Value} (hb : E.lookup x = some b) :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ crossed (GF := GF) (⟨.stack, ⟨b, []⟩⟩ : PLoc) P ℓ' -∗
      pointsTo ℓ'.kind ℓ'.path v -∗ ⌜PL.Place D S ⟨x, P⟩ v ℓ'.path⌝ := by
  iintro HS Hcur Hc Hpt
  icases +keep curEnv_agree $$ HS Hcur with %henv
  icases crossed_eval $$ HS Hc Hpt with %h
  ipureintro
  obtain ⟨v₀, hr, he⟩ := h
  exact .base rfl (henv ▸ hb) hr he

theorem placeEval_read {S : State} {π π' : PL.Path} {v w : Value} {P : List Proj}
    (h : PlaceEval D S π v P w π') (hr : StateRead S π v) : StateRead S π' w := by
  induction h with
  | base _ hw hπ => subst hw hπ; exact hr
  | deref _ _ hb _ _ _ ih => exact ih hb
  | fieldTuple hv hi _ _ ih => subst hv; exact ih (stateRead_field hr hi)
  | fieldAdt hv hi _ _ ih => subst hv; exact ih (stateRead_cfield hr hi)

theorem place_read {S : State} {p : Place} {v : Value} {π : PL.Path} (h : PL.Place D S p v π) :
    StateRead S π v := by
  cases h with
  | base _ _ hr he => exact placeEval_read he hr

omit [WpGS GF] in
theorem place_crossed_with {S : State} {E : PL.Env} {x : String} {b : BlockId} {P : List Proj} {ℓ' : PLoc}
    {Z : IProp GF} (hb : E.lookup x = some b)
    (hZ : ⊢@{IProp GF} stateInterp D S -∗ Z -∗ ⌜∃ v, StateReadC S ℓ'.path ℓ'.kind.tags v⌝) :
    ⊢@{IProp GF} stateInterp D S -∗ curEnv E -∗ crossed (GF := GF) (⟨.stack, ⟨b, []⟩⟩ : PLoc) P ℓ' -∗ Z -∗
      ⌜∃ v, PL.Place D S ⟨x, P⟩ v ℓ'.path⌝ := by
  iintro HS Hcur Hc HZ
  icases +keep curEnv_agree $$ HS Hcur with %henv
  icases crossed_eval_with (φ := fun _ => True) (X := Z)
    (by iintro HS HZ; icases hZ $$ HS HZ with %⟨v, hv⟩; ipureintro; exact ⟨v, hv, trivial⟩) $$ HS Hc HZ with %h
  ipureintro
  obtain ⟨v₀, v, hr, he, -⟩ := h
  exact ⟨v, .base rfl (henv ▸ hb) hr.read he⟩

omit [WpGS GF] in
/-- A place that PL evaluates to `ℓ'`, whose value read through the constructors of `ℓ'` fits `L`, evaluates only
    to `ℓ'`, to values that fit `L`. -/
theorem place_fits {S : State} {p : Place} {ℓ' : PLoc} {L : Layout BC.Shape} {v₁ : Value}
    (hex : ∃ v, PL.Place D S p v ℓ'.path) (hr : StateReadC S ℓ'.path ℓ'.kind.tags v₁) (hf : Fits D v₁ L) :
    ∀ v π', PL.Place D S p v π' → π' = ℓ'.path ∧ Fits D v L := by
  intro v π' h
  obtain ⟨v₀, h₀⟩ := hex
  obtain ⟨rfl, rfl⟩ := PL.Place.deterministic h₀ h
  obtain rfl := StateRead.deterministic (place_read h₀) hr.read
  exact ⟨rfl, hf⟩

end BorrowCheck.BL
