module

public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.TypeDeclWellFormed

/-!
# Sets of variants: basic lemmas

Normal forms of the functions over BC types on a set of variants `T⟨τs⟩.V`
(`Ty.variants`): the definitions map the optional field types of `V` with a
`match _ : υs? with` (needed by their termination proofs); the lemmas below
restate these clauses with `Option.map (List.map f)`. Also: properties of
`Variants.lookup`.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### `Variants.lookup` -/

theorem Variants.lookup_mem {V : List (Option (List Ty))} {n : Nat} {υs : List Ty}
    (h : Variants.lookup V n = some υs) : some υs ∈ V := by
  unfold Variants.lookup at h
  cases hV : V[n]? with
  | none => simp [hV] at h
  | some υs? =>
      rw [hV] at h
      cases υs? with
      | none => simp at h
      | some υs' =>
          simp only [Option.join_some, Option.some.injEq] at h
          subst h
          exact List.mem_of_getElem? hV

theorem Variants.exists_lookup_of_mem {V : List (Option (List Ty))} {υs : List Ty}
    (h : some υs ∈ V) : ∃ n, Variants.lookup V n = some υs := by
  obtain ⟨n, hn, hV⟩ := List.getElem_of_mem h
  exact ⟨n, by simp [Variants.lookup, List.getElem?_eq_getElem hn, hV]⟩

theorem Variants.lt_length_of_lookup {V : List (Option (List Ty))} {n : Nat}
    {υs : List Ty} (h : Variants.lookup V n = some υs) : n < V.length := by
  unfold Variants.lookup at h
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at h
  simp at h

theorem Variants.lookup_map_optMap (f : Ty → Ty) (V : List (Option (List Ty))) (n : Nat) :
    Variants.lookup (V.map (Option.map (List.map f))) n =
      (Variants.lookup V n).map (List.map f) := by
  simp only [Variants.lookup, List.getElem?_map]
  cases V[n]? with
  | none => rfl
  | some υs? => cases υs? <;> rfl

theorem Variants.some_mem_map_optMap {f : Ty → Ty} {V : List (Option (List Ty))}
    {υs : List Ty} :
    some υs ∈ V.map (Option.map (List.map f)) ↔ ∃ υs₀, some υs₀ ∈ V ∧ υs₀.map f = υs := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨υs?, hmem, h⟩
    cases υs? with
    | none => simp at h
    | some υs₀ =>
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨υs₀, hmem, h⟩
  · rintro ⟨υs₀, hmem, h⟩
    exact ⟨some υs₀, hmem, by simp [h]⟩

/-- A property of every field type of the variants of a mapped set of variants. -/
theorem Variants.forall_mem_map_optMap {f : Ty → Ty} {V : List (Option (List Ty))}
    {Q : Ty → Prop} :
    (∀ υs, some υs ∈ V.map (Option.map (List.map f)) → ∀ υ ∈ υs, Q υ) ↔
      ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Q (f υ) := by
  constructor
  · intro h υs hυs υ hυ
    exact h (υs.map f) (Variants.some_mem_map_optMap.mpr ⟨υs, hυs, rfl⟩) (f υ)
      (List.mem_map_of_mem hυ)
  · intro h υs hυs υ hυ
    obtain ⟨υs₀, hυs₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
    obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
    exact h υs₀ hυs₀ υ₀ hυ₀

/-! ### Motives of `Ty.rec` on sets of variants

With `motive_3 := fun V => ∀ υs, some υs ∈ V → M υs` and
`motive_4 := fun υs? => ∀ υs, υs? = some υs → M υs` (`M` the motive on lists),
the four auxiliary cases of `Ty.rec` are closed by the lemmas below. -/

theorem Variants.forall_nil {M : List Ty → Prop} :
    ∀ υs, some υs ∈ ([] : List (Option (List Ty))) → M υs := by
  intro υs h
  simp at h

theorem Variants.forall_cons {M : List Ty → Prop} {υs? : Option (List Ty)}
    {V : List (Option (List Ty))} (h₀ : ∀ υs, υs? = some υs → M υs)
    (h : ∀ υs, some υs ∈ V → M υs) : ∀ υs, some υs ∈ υs? :: V → M υs := by
  intro υs hmem
  rcases List.mem_cons.mp hmem with he | hmem
  · exact h₀ υs he.symm
  · exact h υs hmem

theorem OptTys.forall_none {M : List Ty → Prop} :
    ∀ υs, (none : Option (List Ty)) = some υs → M υs := by
  intro υs h
  cases h

theorem OptTys.forall_some {M : List Ty → Prop} {υs : List Ty} (h : M υs) :
    ∀ υs', some υs = some υs' → M υs' := by
  intro υs' he
  cases he
  exact h

/-! ### Maps over sets of variants -/

theorem Variants.map_optMap_congr {f g : Ty → Ty} {V : List (Option (List Ty))}
    (h : ∀ υs, some υs ∈ V → υs.map f = υs.map g) :
    V.map (Option.map (List.map f)) = V.map (Option.map (List.map g)) := by
  apply List.map_congr_left
  intro υs? hmem
  cases υs? with
  | none => rfl
  | some υs => simp only [Option.map_some, h υs hmem]

theorem Variants.map_optMap_id {f : Ty → Ty} {V : List (Option (List Ty))}
    (h : ∀ υs, some υs ∈ V → υs.map f = υs) : V.map (Option.map (List.map f)) = V := by
  conv_rhs => rw [← List.map_id V]
  apply List.map_congr_left
  intro υs? hmem
  cases υs? with
  | none => rfl
  | some υs => simp only [Option.map_some, h υs hmem, id_eq]

theorem Variants.map_optMap_map (f g : Ty → Ty) (V : List (Option (List Ty))) :
    (V.map (Option.map (List.map f))).map (Option.map (List.map g)) =
      V.map (Option.map (List.map (g ∘ f))) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro υs? _
  cases υs? <;> simp

theorem Variants.map_optMap_comm {f g f' g' : Ty → Ty} {V : List (Option (List Ty))}
    (h : ∀ υs, some υs ∈ V → (υs.map f).map g = (υs.map f').map g') :
    (V.map (Option.map (List.map f))).map (Option.map (List.map g)) =
      (V.map (Option.map (List.map f'))).map (Option.map (List.map g')) := by
  rw [Variants.map_optMap_map, Variants.map_optMap_map]
  apply Variants.map_optMap_congr
  intro υs hυs
  rw [← List.map_map, ← List.map_map]
  exact h υs hυs

/-! ### Folds over sets of variants -/

/-- `⋃_(υs ∈ V) F(υs)`: the union of `F` over the field types of the variants of a set
    of variants. Proof-only normal form of the folds of `Ty.lifetimes`,
    `Ty.symbolicIds`, `Ty.typeVars`, … on a set of variants. -/
def Variants.unionMap {β : Type} [DecidableEq β] (F : List Ty → Finset β)
    (V : List (Option (List Ty))) : Finset β :=
  V.foldl (fun acc υs? => acc ∪ (υs?.map F).getD ∅) ∅

theorem Variants.mem_unionMap {β : Type} [DecidableEq β] {F : List Ty → Finset β}
    {V : List (Option (List Ty))} {b : β} :
    b ∈ Variants.unionMap F V ↔ ∃ υs, some υs ∈ V ∧ b ∈ F υs := by
  have key : ∀ (V : List (Option (List Ty))) (a : Finset β),
      b ∈ V.foldl (fun acc υs? => acc ∪ (υs?.map F).getD ∅) a ↔
        b ∈ a ∨ ∃ υs, some υs ∈ V ∧ b ∈ F υs := by
    intro V
    induction V with
    | nil => simp
    | cons υs? V ih =>
        intro a
        rw [List.foldl_cons]
        refine (ih _).trans ?_
        cases υs? with
        | none => simp
        | some υs =>
            simp only [Option.map_some, Option.getD_some, Finset.mem_union, List.mem_cons,
              Option.some.injEq]
            constructor
            · rintro ((h | h) | ⟨υs', h, h'⟩)
              · exact Or.inl h
              · exact Or.inr ⟨υs, Or.inl rfl, h⟩
              · exact Or.inr ⟨υs', Or.inr h, h'⟩
            · rintro (h | ⟨υs', (rfl | h), h'⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h')
              · exact Or.inr ⟨υs', h, h'⟩
  rw [Variants.unionMap, key]
  simp

theorem Variants.unionMap_congr {β : Type} [DecidableEq β] {F G : List Ty → Finset β}
    {V : List (Option (List Ty))} (h : ∀ υs, some υs ∈ V → F υs = G υs) :
    Variants.unionMap F V = Variants.unionMap G V := by
  ext b
  simp only [Variants.mem_unionMap]
  constructor
  · rintro ⟨υs, hυs, hb⟩
    exact ⟨υs, hυs, h υs hυs ▸ hb⟩
  · rintro ⟨υs, hυs, hb⟩
    exact ⟨υs, hυs, (h υs hυs).symm ▸ hb⟩

theorem Variants.unionMap_map_optMap {β : Type} [DecidableEq β] (F : List Ty → Finset β)
    (f : Ty → Ty) (V : List (Option (List Ty))) :
    Variants.unionMap F (V.map (Option.map (List.map f))) =
      Variants.unionMap (fun υs => F (υs.map f)) V := by
  ext b
  simp only [Variants.mem_unionMap, Variants.some_mem_map_optMap]
  constructor
  · rintro ⟨_, ⟨υs, hυs, rfl⟩, hb⟩
    exact ⟨υs, hυs, hb⟩
  · rintro ⟨υs, hυs, hb⟩
    exact ⟨_, ⟨υs, hυs, rfl⟩, hb⟩


/-- Membership in a fold over the optional field types of a set of variants. -/
theorem Variants.mem_foldl_union {β : Type} [DecidableEq β] (f : Ty → Finset β)
    (g : Option (List Ty) → Finset β)
    (hg : ∀ υs?, g υs? = (υs?.map fun υs => υs.foldl (fun acc υ => acc ∪ f υ) ∅).getD ∅)
    (V : List (Option (List Ty))) (a : Finset β) (b : β) :
    b ∈ V.foldl (fun acc υs? => acc ∪ g υs?) a ↔
      b ∈ a ∨ ∃ υs, some υs ∈ V ∧ ∃ υ ∈ υs, b ∈ f υ := by
  have hl : ∀ (υs : List Ty) (a : Finset β),
      b ∈ υs.foldl (fun acc υ => acc ∪ f υ) a ↔ b ∈ a ∨ ∃ υ ∈ υs, b ∈ f υ := by
    intro υs
    induction υs with
    | nil => simp
    | cons υ υs ih => intro a; simp [List.foldl_cons, ih, or_assoc]
  induction V generalizing a with
  | nil => simp
  | cons υs? V ih =>
      rw [List.foldl_cons]
      refine (ih (a ∪ g υs?)).trans ?_
      rw [Finset.mem_union, hg]
      cases υs? with
      | none => simp
      | some υs =>
          simp only [Option.map_some, Option.getD_some, hl, Finset.notMem_empty, false_or,
            List.mem_cons, Option.some.injEq]
          constructor
          · rintro ((h | h) | ⟨υs', h, h'⟩)
            · exact Or.inl h
            · exact Or.inr ⟨υs, Or.inl rfl, h⟩
            · exact Or.inr ⟨υs', Or.inr h, h'⟩
          · rintro (h | ⟨υs', (rfl | h), h'⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h')
            · exact Or.inr ⟨υs', h, h'⟩

theorem Variants.image_unionMap {β γ : Type} [DecidableEq β] [DecidableEq γ]
    (F : List Ty → Finset β) (V : List (Option (List Ty))) (f : β → γ) :
    (Variants.unionMap F V).image f = Variants.unionMap (fun υs => (F υs).image f) V := by
  ext c
  simp only [Finset.mem_image, Variants.mem_unionMap]
  constructor
  · rintro ⟨b, ⟨υs, hυs, hb⟩, rfl⟩
    exact ⟨υs, hυs, b, hb, rfl⟩
  · rintro ⟨υs, hυs, b, hb, rfl⟩
    exact ⟨b, ⟨υs, hυs, hb⟩, rfl⟩

theorem Ty.lifetimes_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).lifetimes =
      Variants.unionMap (fun υs => υs.foldl (fun acc υ => acc ∪ υ.lifetimes) ∅) V := by
  simp only [Ty.lifetimes, Variants.unionMap]
  congr 1
  funext acc υs?
  cases υs? <;> rfl

theorem Ty.symbolicIds_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).symbolicIds =
      Variants.unionMap (fun υs => υs.foldl (fun acc υ => acc ∪ υ.symbolicIds) ∅) V := by
  simp only [Ty.symbolicIds, Variants.unionMap]
  congr 1
  funext acc υs?
  cases υs? <;> rfl

theorem Ty.typeVars_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).typeVars =
      Variants.unionMap (fun υs => υs.foldl (fun acc υ => acc ∪ υ.typeVars) ∅) V := by
  simp only [Ty.typeVars, Variants.unionMap]
  congr 1
  funext acc υs?
  cases υs? <;> rfl

theorem Ty.allTypeVars_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).allTypeVars =
      τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ∪
        Variants.unionMap (fun υs => υs.foldl (fun acc υ => acc ∪ υ.allTypeVars) ∅) V := by
  simp only [Ty.allTypeVars, Variants.unionMap]
  congr 2
  funext acc υs?
  cases υs? <;> rfl

theorem Ty.mem_lifetimes_variants {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    {α : Lifetime} :
    α ∈ (Ty.variants T τs V).lifetimes ↔ ∃ υs, some υs ∈ V ∧ ∃ υ ∈ υs, α ∈ υ.lifetimes := by
  simp only [Ty.lifetimes]
  rw [Variants.mem_foldl_union Ty.lifetimes _ (fun υs? => by cases υs? <;> rfl)]
  simp

theorem Ty.mem_symbolicIds_variants {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {s : SymbolicId} :
    s ∈ (Ty.variants T τs V).symbolicIds ↔
      ∃ υs, some υs ∈ V ∧ ∃ υ ∈ υs, s ∈ υ.symbolicIds := by
  simp only [Ty.symbolicIds]
  rw [Variants.mem_foldl_union Ty.symbolicIds _ (fun υs? => by cases υs? <;> rfl)]
  simp

theorem Ty.mem_typeVars_variants {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    {a : String} :
    a ∈ (Ty.variants T τs V).typeVars ↔ ∃ υs, some υs ∈ V ∧ ∃ υ ∈ υs, a ∈ υ.typeVars := by
  simp only [Ty.typeVars]
  rw [Variants.mem_foldl_union Ty.typeVars _ (fun υs? => by cases υs? <;> rfl)]
  simp

theorem Ty.mem_allTypeVars_variants {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {a : String} :
    a ∈ (Ty.variants T τs V).allTypeVars ↔
      a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ∨
        ∃ υs, some υs ∈ V ∧ ∃ υ ∈ υs, a ∈ υ.allTypeVars := by
  simp only [Ty.allTypeVars, Finset.mem_union]
  rw [Variants.mem_foldl_union Ty.allTypeVars _ (fun υs? => by cases υs? <;> rfl)]
  simp

theorem Variants.lookup_map_optMap_eq_some {f : Ty → Ty} {V : List (Option (List Ty))}
    {n : Nat} {υs : List Ty} :
    Variants.lookup (V.map (Option.map (List.map f))) n = some υs ↔
      ∃ υs₀, Variants.lookup V n = some υs₀ ∧ υs₀.map f = υs := by
  rw [Variants.lookup_map_optMap, Option.map_eq_some_iff]

theorem Variants.lookup_map_optMap_eq_none {f : Ty → Ty} {V : List (Option (List Ty))}
    {n : Nat} :
    Variants.lookup (V.map (Option.map (List.map f))) n = none ↔ Variants.lookup V n = none := by
  rw [Variants.lookup_map_optMap, Option.map_eq_none_iff]

/-- A set of variants with a present variant keeps one under a map of its fields. -/
theorem Variants.exists_ne_none_map_optMap {f : Ty → Ty} {V : List (Option (List Ty))}
    (h : ∃ n, Variants.lookup V n ≠ none) :
    ∃ n, Variants.lookup (V.map (Option.map (List.map f))) n ≠ none := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun h' => hn (Variants.lookup_map_optMap_eq_none.mp h')⟩

/-- An empty set of variants is fixed by any map of its fields. -/
theorem Variants.map_optMap_eq_self_of_empty {f : Ty → Ty} {V : List (Option (List Ty))}
    (h : ¬ ∃ n, Variants.lookup V n ≠ none) :
    V.map (Option.map (List.map f)) = V := by
  conv_rhs => rw [← List.map_id V]
  apply List.map_congr_left
  intro x hx
  cases x with
  | none => rfl
  | some υs =>
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hx
      exact absurd ⟨n, by simp [hn]⟩ h

/-- Two sets of variants with the same length and the same variants are equal. -/
theorem Variants.ext_lookup {V W : List (Option (List Ty))} (hlen : V.length = W.length)
    (h : ∀ n, Variants.lookup V n = Variants.lookup W n) : V = W := by
  refine List.ext_getElem hlen fun n h₁ h₂ => ?_
  have := h n
  simpa only [Variants.lookup, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂,
    Option.join_some] using this

/-- Two empty sets of variants with the same number of entries are equal. -/
theorem Variants.eq_of_empty {V W : List (Option (List Ty))} (hlen : V.length = W.length)
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup W n = none)
    (hne : ¬ ∃ n, Variants.lookup V n ≠ none) : V = W := by
  refine Variants.ext_lookup hlen fun n => ?_
  have hV : Variants.lookup V n = none := by
    by_contra h
    exact hne ⟨n, h⟩
  rw [hV, (hnone n).mp hV]

/-- Non-emptiness transfers between sets of variants with the same absent entries. -/
theorem Variants.exists_ne_none_of_none_iff {V W : List (Option (List Ty))}
    (hnone : ∀ n, Variants.lookup V n = none ↔ Variants.lookup W n = none)
    (h : ∃ n, Variants.lookup V n ≠ none) : ∃ n, Variants.lookup W n ≠ none := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun e => hn ((hnone n).mpr e)⟩

/-- Non-emptiness transfers between two sets of variants with the same image under a map. -/
theorem Variants.exists_ne_none_of_map_eq {f : Ty → Ty} {V V' : List (Option (List Ty))}
    (h : V.map (Option.map (List.map f)) = V'.map (Option.map (List.map f)))
    (hne : ∃ n, Variants.lookup V n ≠ none) : ∃ n, Variants.lookup V' n ≠ none := by
  obtain ⟨n, hn⟩ := hne
  refine ⟨n, fun h' => hn ?_⟩
  have := congrArg (fun W => Variants.lookup W n) h
  simp only [Variants.lookup_map_optMap, h', Option.map_none] at this
  exact Option.map_eq_none_iff.mp this

/-! ### Normal forms of the clauses on sets of variants -/

theorem Ty.subst_variants (σ : Subst) (T : String) (τs : List Ty)
    (V : List (Option (List Ty))) :
    Ty.subst σ (.variants T τs V) =
      .variants T (τs.map (Ty.subst σ)) (V.map (Option.map (List.map (Ty.subst σ)))) := by
  simp only [Ty.subst, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

theorem Ty.mapOptLifetimes_variants (g : Option Lifetime → Option Lifetime) (T : String)
    (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.mapOptLifetimes g (.variants T τs V) =
      .variants T (τs.map (Ty.mapOptLifetimes g))
        (V.map (Option.map (List.map (Ty.mapOptLifetimes g)))) := by
  simp only [Ty.mapOptLifetimes, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

theorem Ty.mapOptLifetimesNoLayout_variants (g : Option Lifetime → Option Lifetime)
    (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.mapOptLifetimesNoLayout g (.variants T τs V) =
      .variants T τs (V.map (Option.map (List.map (Ty.mapOptLifetimesNoLayout g)))) := by
  simp only [Ty.mapOptLifetimesNoLayout, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

theorem Ty.substLifetimes_variants (σ : Lifetime → Lifetime) (T : String)
    (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.substLifetimes σ (.variants T τs V) =
      .variants T (τs.map (Ty.substLifetimes σ))
        (V.map (Option.map (List.map (Ty.substLifetimes σ)))) := by
  simp only [Ty.substLifetimes, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

theorem Ty.substSymbolicIds_variants (σ : SymbolicId → SymbolicId) (T : String)
    (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.substSymbolicIds σ (.variants T τs V) =
      .variants T τs (V.map (Option.map (List.map (Ty.substSymbolicIds σ)))) := by
  simp only [Ty.substSymbolicIds, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

theorem Ty.shiftLft_variants (c : Nat) (T : String) (τs : List Ty)
    (V : List (Option (List Ty))) :
    Ty.shiftLft c (.variants T τs V) =
      .variants T (τs.map (Ty.shiftLft c)) (V.map (Option.map (List.map (Ty.shiftLft c)))) := by
  simp only [Ty.shiftLft, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

theorem Ty.open_variants (βs : List (Option Lifetime)) (k : Nat) (T : String)
    (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.open βs k (.variants T τs V) =
      .variants T (τs.map (Ty.open βs k)) (V.map (Option.map (List.map (Ty.open βs k)))) := by
  simp only [Ty.open, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

theorem Ty.close_variants (βs : List Lifetime) (k : Nat) (T : String)
    (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.close βs k (.variants T τs V) =
      .variants T (τs.map (Ty.close βs k)) (V.map (Option.map (List.map (Ty.close βs k)))) := by
  simp only [Ty.close, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

end BorrowCheck.BC

end
