/-
  BorrowCheck.BC.Proofs.FnPtrRStable — derivations in the `fnptr` mode survive
  `replace_dead(Γ, γ, ·)`: a comparison in `Γ` gives one between the replaced types in
  `Γ.freshBelow γ`, for any `γ` not live in `Γ`. The rules available in the `fnptr` mode read
  lifetimes only through orderings, which `replace_dead` preserves (`LftLe.replaceDead`); a
  nested `Subtype-FnPtr` already compares replaced components, so its instance at its own
  `γ₁` is rebuilt in `Γ.freshBelow γ₁` and renamed by `swap γ₁ γ` (a collapse). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.FnPtrSame
public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.AnnotationEquivalenceCore

@[expose] public section

open scoped Classical

namespace BorrowCheck.BC

/-! ### Lifetime maps of declared field types and compatibility -/

/-- A lifetime argument at a declared binder of an instantiation with the declared arity
    commutes with any map of the arguments. -/
theorem TypeDecl.lftArg_map_of_bound {L L' : Type} {T_d : TypeDecl} {αs : List (Option L)}
    (f : Option L → Option L') (hlen : αs.length = T_d.lifetimes.length) {x : Lifetime}
    (hx : x ∈ T_d.boundLifetimes) : f (T_d.lftArg αs x) = T_d.lftArg (αs.map f) x := by
  cases hidx : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none =>
      exfalso
      rw [List.findIdx?_eq_none_iff] at hidx
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      simpa using hidx b hb
  | some i =>
      have hi : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
      have hi' : i < αs.length := hlen ▸ hi
      simp [TypeDecl.lftArg, hidx, List.getElem?_eq_getElem hi']

/-- Lifetime maps preserve well-formedness (closed world). -/
private theorem Ty.WellFormed.mapOptR {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ : Ty} (h : τ.WellFormed D Δ) (g : Option Lifetime → Option Lifetime) :
    (τ.mapOptLifetimes g).WellFormed D Δ :=
  Ty.WellFormed.iff_closed_L.mpr ⟨(Ty.closedIn_mapOptLifetimes_iff g τ).mpr h.closed,
    (Ty.WellFormedL.mapOptLifetimes_iff hD τ g h.closed).mpr h.toL⟩

/-- Mapping the lifetimes of `(T_d.fieldTypes n ᾱ τ̄)` is instantiating at the mapped
    arguments, outside the layout annotations: the declared fields only mention the
    binders and no `∅` there. (Inside the layout annotations, a lifetime of a field
    unbound by `T_d` is instantiated by `∅`, which the map may rewrite.) The constructor
    has no existential lifetime: those are instantiated by `∅` too. -/
theorem TypeDecl.fieldTypes_mapOpt_eraseLayout {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} (hex : T_d.ctorExists n = [])
    {αs : List (Option Lifetime)}
    (hlen : αs.length = T_d.lifetimes.length) (τs : List Ty)
    (g : Option Lifetime → Option Lifetime) :
    ((T_d.fieldTypes n αs τs).map (Ty.mapOptLifetimes g)).map Ty.eraseLayout =
      (T_d.fieldTypes n (αs.map g) (τs.map (Ty.mapOptLifetimes g))).map
        Ty.eraseLayout := by
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.map_map]
  refine List.map_congr_left fun τ hτ => ?_
  have hctor : T_d.ctor n ∈ T_d.constructors ∨ (T_d.ctor n).types = [] := by
    simp only [TypeDecl.ctor]
    cases hn : T_d.constructors[n]? with
    | none => exact .inr rfl
    | some Ctor => exact .inl (by simpa using List.mem_of_getElem? hn)
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    rcases hctor with h | h
    · exact h
    · rw [h] at hτ; simp at hτ
  have hcons := (hD.typeDecl hd).1
  have hbound : τ.eraseLayout.fullLifetimes ⊆ T_d.boundLifetimes := fun x hx => by
    have hx' := (hcons.1 _ hmem τ hτ).1 (Ty.fullLifetimes_eraseLayout τ x hx)
    simp only [TypeDecl.ctorExists] at hex
    simpa [hex] using hx'
  have hmap := Ty.substDecl_mapOpt (T_d := T_d) (T₁ := T_d) g τ.eraseLayout
    (Ty.noEmptyLifetime_eraseLayout τ (hcons.2.2.1 _ hmem τ hτ)) hbound
    (αs := αs.map LftVar.ofOpt) (αs₁ := (αs.map g).map LftVar.ofOpt)
    (τs := τs) (τs₁ := τs.map (Ty.mapOptLifetimes g)) (fun x hx => ?_) (fun a => ?_)
  · simp only [Function.comp_apply]
    rw [Ty.eraseLayout_mapOptLifetimes, ← Ty.eraseLayout_substDecl_eraseLayout,
      ← Ty.eraseLayout_mapOptLifetimes, hmap, Ty.eraseLayout_substDecl_eraseLayout,
      List.map_map]
  · rw [TypeDecl.lftArg_map_of_bound (LftVar.mapFree g) (by simpa using hlen) hx]
    congr 1
    simp [List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]
  · rw [TypeDecl.tyArg_map_ext]
    cases T_d.tyArg τs a with
    | none => simp [Ty.mapOptLifetimes]
    | some v => simp

/-- Mapping the free lifetime of a lifetime of a type, written with the coercion. -/
@[simp] theorem LftVar.mapFree_bind_free (g : Option Lifetime → Option Lifetime)
    (β : Option Lifetime) :
    LftVar.mapFree g (do let a ← β; pure (LftVar.free a)) =
      (do let a ← g β; pure (LftVar.free a)) := by
  rcases β with _ | b
  · show LftVar.ofOpt (g none) = _
    rcases g none with _ | c
    · rfl
    · rfl
  · show LftVar.ofOpt (g (some b)) = _
    rcases g (some b) with _ | c
    · rfl
    · rfl

@[simp] theorem Ty.mapOptLifetimes_adt_ofOpt (g : Option Lifetime → Option Lifetime)
    (T : String) (αs : List (Option Lifetime)) (τs : List Ty) :
    (Ty.adt T (αs.map LftVar.ofOpt) τs).mapOptLifetimes g =
      .adt T ((αs.map g).map LftVar.ofOpt) (τs.map (Ty.mapOptLifetimes g)) := by
  simp [Ty.mapOptLifetimes, List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]

/-- **The instantiated fields at mapped arguments are layout equivalent to the mapped
    instantiated fields**, hence subtypes of each other in both directions, in every
    context and mode, for a well-formed ADT and a constructor without existential
    lifetimes. -/
theorem TypeDecl.fieldTypes_mapOpt_subtype {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    (hex : T_d.ctorExists n = [])
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (g : Option Lifetime → Option Lifetime) {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n (αs.map g) (τs.map (Ty.mapOptLifetimes g))).length)
    (m : SubtypeMode) (Γ : LftCtx) (Α : LftSet) :
    SubtypeM D Δ Γ Α m ((T_d.fieldTypes n αs τs)[k].mapOptLifetimes g)
        (T_d.fieldTypes n (αs.map g) (τs.map (Ty.mapOptLifetimes g)))[k] ∧
      SubtypeM D Δ Γ Α m (T_d.fieldTypes n (αs.map g) (τs.map (Ty.mapOptLifetimes g)))[k]
        ((T_d.fieldTypes n αs τs)[k].mapOptLifetimes g) := by
  obtain ⟨⟨T_d', hd', hlenα, -⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd'
  have hwA := (TypeDecl.fieldTypes_wellFormed hD hd hw k hk).mapOptR hD g
  have hwg := hw.mapOptR hD g
  have hwB : (T_d.fieldTypes n (αs.map g) (τs.map (Ty.mapOptLifetimes g)))[k].WellFormed
      D Δ := by
    refine TypeDecl.fieldTypes_wellFormed hD hd ?_ k hk'
    simpa only [Ty.mapOptLifetimes_adt_ofOpt] using hwg
  have he := List.apply_getElem_eq_of_map_eq
    (TypeDecl.fieldTypes_mapOpt_eraseLayout hD hd hex (by simpa using hlenα.symm) τs g) k
    (by simpa using hk) (by simpa using hk')
  rw [List.getElem_map] at he
  have ha : ((T_d.fieldTypes n αs τs)[k].mapOptLifetimes g).eraseAllLfts =
      (T_d.fieldTypes n (αs.map g) (τs.map (Ty.mapOptLifetimes g)))[k].eraseAllLfts := by
    rw [Ty.eraseAllLfts_mapOptLifetimes]
    simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
    refine Ty.eraseAllLfts_substDecl_congr _ _ _ _ _ _ ?_
    simp only [List.map_map, Function.comp_def, Ty.eraseAllLfts_mapOptLifetimes]
  have hLE := Ty.LayoutEquivalent.of_erase hD hwA.toLayout hwB.toLayout he ha
  exact hLE.subtypeRecCS hD m Δ Γ Α hwA.closed hwB.closed hwA.toL hwB.toL

/-- **Compatibility of well-formed types survives any map of the optional free
    lifetimes**: compatibility of well-formed types is the equality of their shapes. -/
theorem Compat.mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (g : Option Lifetime → Option Lifetime) {a b : Ty} (h : Compat D a b)
    (ha : a.WellFormed D Δ) (hb : b.WellFormed D Δ) :
    Compat D (a.mapOptLifetimes g) (b.mapOptLifetimes g) := by
  have ha' := ha.mapOptR hD g
  have hb' := hb.mapOptR hD g
  refine Compat.ofShapeRec ha'.toL hb'.toL ha'.closed hb'.closed ?_
  rw [Ty.shape_mapOptLifetimes, Ty.shape_mapOptLifetimes]
  exact h.toShape

/-! ### Renaming the replacing lifetime -/

/-- `swap γ₁ γ` maps `Γ.freshBelow γ₁` to `Γ.freshBelow γ`, for `γ₁` and `γ` not live in
    `Γ`. -/
theorem LftMorph.freshBelow_swap {Γ : LftCtx} {γ₁ γ : Lifetime} (h₁ : γ₁ ∉ Γ.live)
    (h : γ ∉ Γ.live) :
    LftMorph (Option.map (Equiv.swap γ₁ γ)) (Γ.freshBelow γ₁) (Γ.freshBelow γ) := by
  have hfix : ∀ x ∈ Γ.live, Equiv.swap γ₁ γ x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun he => h₁ (he ▸ hx)) (fun he => h (he ▸ hx))
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨{γ₁, γ}, fun x hx => ?_⟩⟩
  · rcases Finset.mem_union.mp hk with hk | hk
    · have hs := Γ.liveValid k hk
      simp only [Option.map_some, hfix _ hs.1, hfix _ hs.2]
      exact .assum (Finset.mem_union_left _ hk)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      simp only [Option.map_some, Equiv.swap_apply_left, hfix l hl]
      exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))
  · refine .dead rfl fun hm => hx ?_
    rcases Finset.mem_insert.mp hm with he | hm
    · have hx₁ : x = γ₁ := by
        rw [← Equiv.swap_apply_self γ₁ γ x, he, Equiv.swap_apply_right]
      exact Finset.mem_insert.mpr (.inl hx₁)
    · have hx' := hfix _ hm
      rw [Equiv.swap_apply_self] at hx'
      rw [← hx'] at hm
      exact Finset.mem_insert_of_mem hm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hsx : Equiv.swap γ₁ γ x = x := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
    refine ⟨by simp only [Option.map_some, hsx], fun a ha => ?_⟩
    rcases a with _ | a
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      rw [← hsx] at ha
      rw [(Equiv.swap γ₁ γ).injective ha]

/-- Renaming the replacing lifetime of `replace_dead` by `swap γ₁ γ`. -/
theorem Ty.mapOpt_substDead_swap {Γ : LftCtx} {γ₁ γ : Lifetime} (h₁ : γ₁ ∉ Γ.live)
    (h : γ ∉ Γ.live) (v : Ty) :
    (v.mapOptLifetimes (Γ.replaceDead γ₁)).substLifetimes (Equiv.swap γ₁ γ) =
      v.mapOptLifetimes (Γ.replaceDead γ) := by
  rw [Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes_comp]
  refine congrArg (fun g => v.mapOptLifetimes g) (funext fun a => ?_)
  by_cases hd : LftDead Γ a
  · simp only [LftCtx.substDead_of_dead hd, Option.map_some, Equiv.swap_apply_left]
  · rw [LftCtx.substDead_of_not_dead hd, LftCtx.substDead_of_not_dead hd]
    rcases a with _ | x
    · exact absurd (.emptyDead rfl) hd
    · have hx : x ∈ Γ.live := by
        by_contra hx
        exact hd (.dead rfl hx)
      have hx₁ : x ≠ γ₁ := fun he => h₁ (he ▸ hx)
      have hxγ : x ≠ γ := fun he => h (he ▸ hx)
      simp only [Option.map_some, Equiv.swap_apply_of_ne_of_ne hx₁ hxγ]

/-- A comparison in the `fnptr` mode of types replaced at `γ₁` is one of the types replaced at
    `γ`, for `γ₁` and `γ` not live in `Γ`, at every `Α`. -/
theorem SubtypeM.fnptr_substDead_swap {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {γ₁ γ : Lifetime} {a b : Ty}
    (hab : SubtypeM D Δ (Γ.freshBelow γ₁) Α .fnptr (a.mapOptLifetimes (Γ.replaceDead γ₁))
      (b.mapOptLifetimes (Γ.replaceDead γ₁)))
    (h₁ : γ₁ ∉ Γ.live) (h : γ ∉ Γ.live) (Α' : LftSet) :
    SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (a.mapOptLifetimes (Γ.replaceDead γ))
      (b.mapOptLifetimes (Γ.replaceDead γ)) := by
  have hc := SubtypeM.collapse hab (LftMorph.freshBelow_swap h₁ h)
  rw [Ty.mapOpt_substDead_swap h₁ h, Ty.mapOpt_substDead_swap h₁ h] at hc
  exact hc.fnptr_alpha Α'

/-! ### A `Subtype-FnPtr` instance between the replaced pointers -/

/-- `Γ'''` along a weakening except on `Z` of `Γ''` that kills no live lifetime: the same
    fresh `δ` is opened below the live lifetimes on both sides. -/
theorem Ctx.LeExcept.freshBelow_both {Z : Finset Lifetime} {Γ Γ' : LftCtx}
    (h : Ctx.LeExcept Z Γ Γ') (hlive : ∀ l ∈ Γ.live, l ∈ Γ'.live) {δ : Lifetime}
    (hδΓ : δ ∉ Γ.live) :
    Ctx.LeExcept Z (Γ.freshBelow δ) (Γ'.freshBelow δ) := by
  refine ⟨fun c hc => ?_, fun x hx hl => ?_⟩
  · rcases Finset.mem_union.mp hc with hc' | hc'
    · refine (Ctx.LeExcept.freshBelow_self Γ' δ).lftLe (h.1 c hc') fun z hz he => ?_
      rw [Finset.mem_singleton] at hz
      rw [hz] at he
      exact hδΓ (by rw [← Option.some.inj he]; exact (Γ.liveValid c hc').1)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc'
      exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hlive l hl, rfl⟩))
  · have hxδ : x ≠ δ := fun he => hl (by rw [he]; exact Finset.mem_insert_self _ _)
    have hxΓ : ¬ LftLive Γ x := fun h' => hl (Finset.mem_insert_of_mem h')
    refine (Ctx.LeExcept.freshBelow_self Γ' δ).lftDead (h.2 x hx hxΓ) fun z hz he => ?_
    rw [Finset.mem_singleton] at hz
    rw [hz] at he
    exact hxδ (Option.some.inj he)

/-- **A `Subtype-FnPtr` instance compares the replaced pointers**: the premises of the rule
    at `(γ, β⃗, δ, ι⃗)` are those of the rule between `replace_dead(Γ, γ, τ_fn)` and
    `replace_dead(Γ, γ, τ'_fn)` in `Γ.freshBelow γ`, at a fresh `γ₂` and the same
    `(β⃗, δ, ι⃗)`: the second replacement is the identity on the replaced types
    (`Ty.replaceDead_freshBelow_idem`), and the premise context at `γ₂` weakens the one
    at `γ` except on `γ₂`. Every mode, every `Α`. -/
theorem SubtypeM.fnPtr_replaced {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_fn τ'_fn : Ty} {γ δ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime}
    (hv₀ : Ty.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Ty.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.lifetimes ∪
      τ'_fn.lifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C'))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hιlen : ιs.length = n)
    (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C))
    (hsat : (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      SubtypeM D Δ (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        (τs'[k].open (βs.map some)) (τs[k].open (ιs.map some)))
    (hret : SubtypeM D Δ (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        (τ.open (ιs.map some)) (τ'.open (βs.map some)))
    (Α : LftSet) (m : SubtypeMode) :
    SubtypeM D Δ (Γ.freshBelow γ) Α m (Ty.replaceDead Γ γ τ_fn)
      (Ty.replaceDead Γ γ τ'_fn) := by
  rw [hv₀, hv₁]
  -- the source constraints of the target pointer, before the replacement
  obtain ⟨C'₀, τs'₀, τ'₀, hτ'₀, hC'eq, -, -⟩ := Ty.mapOptLifetimes_eq_fnPtr hv₁
  set Γ₁ := Γ.freshBelow γ with hΓ₁
  set E := LftVarConstraint.openFree (βs.map some) C' with hE
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Ty.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Ty.fullLifetimes_fnPtr_components (n := n') (C := C')
    (τs := τs') (τ := τ')
  obtain ⟨-, hτs₀f, hτ₀f⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  -- `γ₂` also avoids the lifetimes of the layout annotations of the pointers
  obtain ⟨γ₂, hγ₂⟩ := Infinite.exists_notMem_finset (Γ₁.lifetimes ∪
    (Ty.fnPtr n C τs τ).fullLifetimes ∪
    (Ty.fnPtr n' C' τs' τ').fullLifetimes ∪ βs.toFinset ∪ {δ} ∪ ιs.toFinset)
  simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or] at hγ₂
  obtain ⟨⟨⟨⟨⟨hγ₂Γ, hγ₂v₀f⟩, hγ₂v₁⟩, hγ₂β⟩, hγ₂δ⟩, hγ₂ι⟩ := hγ₂
  have hγ₂v₀ : γ₂ ∉ (Ty.fnPtr n C τs τ).lifetimes := fun hm =>
    hγ₂v₀f (Ty.lifetimes_subset_fullLifetimes _ hm)
  have hLv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := LftCtx.live_sub_lifetimes
  have hγΓ₁ : γ ∈ Γ₁.lifetimes := LftCtx.mem_lifetimes_freshBelow Γ γ
  have hsub₀ : (Ty.fnPtr n C τs τ).lifetimes ⊆ insert γ τ_fn.lifetimes := by
    rw [← hv₀]; exact Ty.lifetimes_mapOpt_substDead_subset Γ γ τ_fn
  have hsub₁ : (Ty.fnPtr n' C' τs' τ').lifetimes ⊆ insert γ τ'_fn.lifetimes := by
    rw [← hv₁]; exact Ty.lifetimes_mapOpt_substDead_subset Γ γ τ'_fn
  have hβΓ₁ : ∀ β ∈ βs, β ∉ Γ₁.lifetimes := fun β hb hm =>
    hfr.not_mem hb (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  have hβv₀ : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C τs τ).lifetimes := fun β hb hm => by
    rcases Finset.mem_insert.mp (hsub₀ hm) with he | hm'
    · exact hβΓ₁ β hb (he ▸ hγΓ₁)
    · exact hfr.not_mem hb (Finset.mem_union_left _ (Finset.mem_union_right _ hm'))
  have hβv₁ : ∀ β ∈ βs, β ∉ (Ty.fnPtr n' C' τs' τ').lifetimes := fun β hb hm => by
    rcases Finset.mem_insert.mp (hsub₁ hm) with he | hm'
    · exact hβΓ₁ β hb (he ▸ hγΓ₁)
    · exact hfr.not_mem hb (Finset.mem_union_right _ hm')
  have hlifeFB : ∀ x, x ∈ (Γ₁.freshBelow γ₂).lifetimes → x = γ₂ ∨ x ∈ Γ₁.lifetimes := by
    intro x hx
    rcases Finset.mem_insert.mp (LftCtx.mem_live_of_mem_lifetimes hx) with h | h
    · exact .inl h
    · exact .inr (hLv _ _ h)
  have hfr₂ : Fresh n' βs ((Γ₁.freshBelow γ₂).lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes ∪
      (Ty.fnPtr n' C' τs' τ').lifetimes) := by
    refine Fresh.of_forall hfr.1 hfr.2.1 fun β hb hm => ?_
    simp only [Finset.mem_union] at hm
    rcases hm with (hm | hm) | hm
    · rcases hlifeFB β hm with he | hm'
      · exact hγ₂β (he ▸ hb)
      · exact hβΓ₁ β hb hm'
    · exact hβv₀ β hb hm
    · exact hβv₁ β hb hm
  -- the extensions kill nothing
  have hidC : LftVarConstraint.mapFree (Γ₁.replaceDead γ₂) C' = C' := by
    rw [← hC'eq, LftVarConstraint.mapFree_comp]
    exact congrArg (fun g => LftVarConstraint.mapFree g C'₀)
      (funext fun a => Γ.substDead_freshBelow_idem γ γ₂ a)
  have hcl₁ : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
      (LftVarConstraint.mapFree (Γ.replaceDead γ) C'₀)) := by rw [hC'eq]; exact hC'
  have hcl₂ : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0
      (LftVarConstraint.mapFree (Γ₁.replaceDead γ₂) C')) := by rw [hidC]; exact hC'
  have hnew : ∀ x, x ∈ (Γ₁.freshBelow γ₂).live ∨ x ∈ βs →
      x ∈ ((Γ₁.freshBelow γ₂).extend βs E).live := fun x hx => by
    have := LftCtx.mem_extend_replaced_live hcl₂ hx
    rwa [hidC] at this
  have hold : ∀ x, x ∈ Γ₁.live ∨ x ∈ βs → x ∈ (Γ₁.extend βs E).live := fun x hx => by
    have := LftCtx.mem_extend_replaced_live hcl₁ hx
    rwa [hC'eq] at this
  have hlv : ∀ x ∈ (Γ₁.extend βs E).live, x ∈ ((Γ₁.freshBelow γ₂).extend βs E).live :=
    fun x hx => by
      rcases LftCtx.mem_extend_live hx with h | h
      · exact hnew x (Or.inl (Finset.mem_insert_of_mem h))
      · exact hnew x (Or.inr h)
  -- `δ`
  simp only [Finset.mem_union, not_or] at hδ
  obtain ⟨⟨hδΓ, hδv₀⟩, hδv₁⟩ := hδ
  have hδo : δ ∉ (Γ₁.extend βs E).live := fun hm => hδΓ (hLv _ _ hm)
  have hδ₂ : δ ∉ ((Γ₁.freshBelow γ₂).extend βs E).lifetimes ∪
      (Ty.fnPtr n C τs τ).lifetimes ∪ (Ty.fnPtr n' C' τs' τ').lifetimes := by
    have hδγ : δ ≠ γ := fun he => hδo (hold δ (.inl (he ▸ Finset.mem_insert_self _ _)))
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, fun hm => ?_⟩
    · rcases LftCtx.mem_extend_live (LftCtx.mem_live_of_mem_lifetimes hm) with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · exact hγ₂δ h.symm
        · exact hδo (hold δ (.inl h))
      · exact hδo (hold δ (.inr h))
    · rcases Finset.mem_insert.mp (hsub₀ hm) with he | hm'
      · exact hδγ he
      · exact hδv₀ hm'
    · rcases Finset.mem_insert.mp (hsub₁ hm) with he | hm'
      · exact hδγ he
      · exact hδv₁ hm'
  -- the weakening by the fresh `γ₂`
  have hγ₂Γl : γ₂ ∉ Γ₁.live := fun hm => hγ₂Γ (hLv _ _ hm)
  have hβΓl : ∀ β ∈ βs, β ∉ Γ₁.live := fun β hb hm => hβΓ₁ β hb (hLv _ _ hm)
  have hle : Ctx.LeExcept {γ₂} (Γ₁.extend βs E) ((Γ₁.freshBelow γ₂).extend βs E) := by
    refine (Ctx.LeExcept.freshBelow_self _ γ₂).extend hβΓl fun c hc => ?_
    have hav : ∀ a : Option Lifetime, (c.shorter = a ∨ c.longer = a) →
        LftAvoids {γ₂} a := by
      intro a ha z hz he
      rw [Finset.mem_singleton] at hz
      subst hz he
      rcases LftVarConstraint.mem_openFree hc ha with h | h
      · exact hγ₂v₁ (hC₁ _ h)
      · exact hγ₂β h
    exact ⟨hav _ (.inl rfl), hav _ (.inr rfl)⟩
  have hle₃ := hle.freshBelow_both hlv hδo
  have hγ₂o : γ₂ ∉ ((Γ₁.extend βs E).freshBelow δ).live := fun hm => by
    rcases Finset.mem_insert.mp hm with h | h
    · exact hγ₂δ h
    · rcases LftCtx.mem_extend_live h with h | h
      · exact hγ₂Γl h
      · exact hγ₂β h
  have hopen : ∀ (x : Ty) (l : List Lifetime), γ₂ ∉ x.fullLifetimes → γ₂ ∉ l →
      γ₂ ∉ (x.open (l.map some)).fullLifetimes := fun x l hx hl hm => by
    rcases Ty.mem_fullLifetimes_openBody hm with h | h
    · exact hx h
    · exact hl h
  have hW : ∀ {a b : Ty}, SubtypeM D Δ ((Γ₁.extend βs E).freshBelow δ) ∅ .fnptr a b →
      γ₂ ∉ a.fullLifetimes → γ₂ ∉ b.fullLifetimes →
      SubtypeM D Δ (((Γ₁.freshBelow γ₂).extend βs E).freshBelow δ) ∅ .fnptr a b :=
    fun h ha hb => subtypeMBlock_leExcept.1 h _ _ hle₃
      (fun z hz => (Finset.mem_singleton.mp hz) ▸ hγ₂o)
      (fun z hz => (Finset.mem_singleton.mp hz) ▸ ha)
      (fun z hz => (Finset.mem_singleton.mp hz) ▸ hb)
      LftSet.lifetimes_empty
  refine SubtypeM.fnPtrOld (γ := γ₂) (δ := δ) (βs := βs) (ιs := ιs) ?_ rfl
    (by rw [← hv₀]; exact Ty.replaceDead_freshBelow_idem Γ γ γ₂ τ_fn)
    (by rw [← hv₁]; exact Ty.replaceDead_freshBelow_idem Γ γ γ₂ τ'_fn)
    hlen hfr₂ hC' rfl hδ₂ rfl hιlen (fun ι hι => ?_) hC (fun c hc => ?_) (fun k hk => ?_) ?_
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨hγ₂Γ, hγ₂v₀⟩, fun hm => hγ₂v₁ (Ty.lifetimes_subset_fullLifetimes _ hm)⟩
  · rcases Finset.mem_insert.mp (hιlive ι hι) with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hlv ι h)
  · refine hle₃.lftLe (hsat c hc) fun z hz he => ?_
    rw [Finset.mem_singleton] at hz
    subst hz
    rcases LftVarConstraint.mem_openFree hc (.inl he) with h | h
    · exact hγ₂v₀ (hC₀ _ h)
    · exact hγ₂ι h
  · exact hW (hargs k hk)
      (hopen _ _ (fun hm => hγ₂v₁ (hτs₁ _ (List.getElem_mem _) _ hm)) hγ₂β)
      (hopen _ _ (fun hm => hγ₂v₀f (hτs₀f _ (List.getElem_mem hk) _ hm)) hγ₂ι)
  · exact hW hret (hopen _ _ (fun hm => hγ₂v₀f (hτ₀f _ hm)) hγ₂ι)
      (hopen _ _ (fun hm => hγ₂v₁ (hτ₁ _ hm)) hγ₂β)

/-! ### R-stability -/

/-- A replacing map sends no lifetime to `∅`. -/
theorem LftCtx.substDead_some (Γ : LftCtx) (γ : Lifetime) (x : Lifetime) :
    ∃ y, Γ.replaceDead γ (some x) = some y := by
  obtain ⟨l, hl, -⟩ := Γ.substDead_live_freshBelow γ (some x)
  exact ⟨l, hl⟩

/-- **R-stability** (proof-only): a derivation in the `fnptr` mode in `Γ` gives one between
    the types replaced by `replace_dead(Γ, γ, ·)` in `Γ.freshBelow γ`, at every `Α`, for every
    `γ` not live in `Γ`. The rules of the `fnptr` mode read lifetimes only through orderings
    (`LftLe.replaceDead`, `LftComp.replaceDead`) and compatibility
    (`Compat.mapOptLifetimes`); a nested `Subtype-FnPtr` is rebuilt between the pointers
    replaced at its own `γ₁` (`SubtypeM.fnPtr_replaced`) and renamed
    (`SubtypeM.fnptr_substDead_swap`). -/
theorem subtypeBlock_fnptr_replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
      (h : SubtypeM D Δ Γ Α m τ τ'),
      (fun Γ _ m τ τ' _ => m = .fnptr → ∀ γ, γ ∉ Γ.live → ∀ Α' : LftSet,
        τ.WellFormed D Δ → τ'.WellFormed D Δ →
        SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (τ.mapOptLifetimes (Γ.replaceDead γ))
          (τ'.mapOptLifetimes (Γ.replaceDead γ))) Γ Α m τ τ' h := by
  have hR : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty},
      SubtypeM D Δ Γ Α m τ τ' → τ.WellFormed D Δ → τ'.WellFormed D Δ := fun h hw =>
    Ty.WellFormed.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hw.closed, (h.wellFormedL_iff hD hw.closed).mp hw.toL⟩
  refine @SubtypeM.recAll D Δ
      (fun Γ _ m τ τ' _ => m = .fnptr → ∀ γ, γ ∉ Γ.live → ∀ Α' : LftSet,
        τ.WellFormed D Δ → τ'.WellFormed D Δ →
        SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (τ.mapOptLifetimes (Γ.replaceDead γ))
          (τ'.mapOptLifetimes (Γ.replaceDead γ)))
      (fun Γ m p τ τ' _ => m = .fnptr → ∀ γ, γ ∉ Γ.live →
        τ.WellFormed D Δ → τ'.WellFormed D Δ →
        SubtypeMV D Δ (Γ.freshBelow γ) .fnptr p (τ.mapOptLifetimes (Γ.replaceDead γ))
          (τ'.mapOptLifetimes (Γ.replaceDead γ)))
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fsubtype ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse ?fvariants
  case refl =>
    intros
    rename_i h₀ _ _ _ _ _ _
    subst h₀
    exact .refl
  case transRule =>
    intros
    rename_i h₀ _ ih₀ ih₁ hm γ hγ Α' hw hw'
    exact SubtypeM.trans (ih₀ hm γ hγ Α' hw (hR h₀ hw)) (ih₁ hm γ hγ Α' (hR h₀ hw) hw')
  case literalValue =>
    intros
    rename_i h₀ h₁ _ γ _ Α' _ _
    subst h₀ h₁
    simpa [Ty.mapOptLifetimes, Literal.Val.toType] using
      (SubtypeM.literalValue (D := D) (Δ := Δ) (Γ := _) (Α := Α') (m := .fnptr) rfl rfl)
  case mutBorrow =>
    intros
    rename_i h₀ h₁ hle _ _ ihp ihc hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.mutBorrow_iff] at hw hw'
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .mutBorrow rfl rfl (LftLe.replaceDead hle γ) (ihp hm γ hγ ∅ hw'.2.1 hw.2.1)
      (ihc hm γ hγ _ hw.2.2.1 hw'.2.2.1)
  case shrBorrow =>
    intros
    rename_i h₀ h₁ hle _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁ hm
    rw [Ty.WellFormed.shrBorrow_iff] at hw hw'
    have hsh : SubtypeMode.share .fnptr = .fnptr := by simp [SubtypeMode.share]
    have ih := ih hsh γ hγ ∅ hw.1 hw'.1
    rw [← hsh] at ih
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .shrBorrow rfl rfl (LftLe.replaceDead hle γ) ih
  case mutLoan =>
    intros
    rename_i h₀ h₁ hle _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.mutLoan_iff] at hw hw'
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .mutLoan rfl rfl (LftLe.replaceDead hle γ) (ih hm γ hγ Α' hw.1 hw'.1)
  case shrLoan =>
    intros
    rename_i h₀ h₁ hle _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.shrLoan_iff] at hw hw'
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .shrLoanOld rfl rfl (LftLe.replaceDead hle γ) (ih hm γ hγ _ hw.1 hw'.1)
  case resBorrow =>
    intros
    rename_i h₀ h₁ hα hβ _ _ ihp ihf hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.resBorrow_iff] at hw hw'
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .resBorrow rfl rfl (LftLe.replaceDead hα γ) (LftLe.replaceDead hβ γ)
      (ihp hm γ hγ _ hw.2.1 hw'.2.1) (ihf hm γ hγ ∅ hw'.2.2.1 hw.2.2.1)
  case resBorrowActivate =>
    intros
    rename_i _ _ hne _ hm _ _ _ _ _
    exact absurd hm hne
  case resBorrowRight =>
    intros
    rename_i h₀ h₁ _ _ _ _ _ _
    subst h₀ h₁
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros
    rename_i h₀ h₁ hα hβ _ _ _ ihp ihc ihf hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.resLoan_iff] at hw hw'
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .resLoan rfl rfl (LftLe.replaceDead hα γ) (LftLe.replaceDead hβ γ)
      (ihp hm γ hγ ∅ hw'.2.2.1 hw.2.2.1) (ihc hm γ hγ _ hw.2.2.2.1 hw'.2.2.2.1)
      (ihf hm γ hγ Α' hw.2.2.2.2.1 hw'.2.2.2.2.1)
  case resLoanActivate =>
    intros
    rename_i _ _ hne _ _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case resLoanDeadRight =>
    intros
    rename_i _ _ hne _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case shrLoanSubsumed =>
    intros
    rename_i _ _ hne _ _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case box =>
    intros
    rename_i h₀ h₁ _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.box_iff] at hw hw'
    simp only [Ty.mapOptLifetimes]
    exact .box rfl rfl (ih hm γ hγ Α' hw hw')
  case tuple =>
    intros
    rename_i h₀ h₁ hlen _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.tuple_iff] at hw hw'
    simp only [Ty.mapOptLifetimes]
    refine .tuple rfl rfl (by simpa using hlen) fun i hi => ?_
    rw [List.length_map] at hi
    simpa only [List.getElem_map] using ih i hi hm γ hγ Α' (hw _ (List.getElem_mem hi))
      (hw' _ (List.getElem_mem (hlen ▸ hi)))
  case bot =>
    intros
    rename_i Γ _ _ _ _ _ _ h₀ h₁ _ hc hbot _ hm γ hγ Α' hw hw'
    subst h₀ h₁
    obtain ⟨τ'', rfl⟩ := hbot hm
    rw [Ty.WellFormed.bot_iff] at hw'
    have hc' := Compat.mapOptLifetimes hD (Γ.replaceDead γ) hc hw' hw
    simp only [Ty.mapOptLifetimes] at hc' ⊢
    exact .botOld rfl rfl (.bot rfl) hc' (fun _ => ⟨_, rfl⟩)
  case mutLoanDeadLeft =>
    intros
    rename_i _ _ hne _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case shrLoanDeadLeft =>
    intros
    rename_i _ _ hne _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case mutLoanRightForget =>
    intros
    rename_i _ _ hne _ _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case mutLoanRight =>
    intros
    rename_i h₀ h₁ _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.mutLoan_iff] at hw'
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .mutLoanRightOld rfl rfl (ih hm γ hγ Α' hw hw'.1)
  case shrLoanRight =>
    intros
    rename_i h₀ h₁ _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.shrLoan_iff] at hw'
    simp only [Ty.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .shrLoanRightOld rfl rfl (ih hm γ hγ _ hw hw'.1)
  case mutBorrowDeadRight =>
    intros
    rename_i _ _ hne _ _ _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case shrBorrowDeadRight =>
    intros
    rename_i _ _ hne _ _ _ _ hm _ _ _ _ _
    exact absurd hm hne
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' h₀ h₁ hd hlenα hlfts hlenτ _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁ hm
    rw [Ty.mapOptLifetimes_adt_ofOpt, Ty.mapOptLifetimes_adt_ofOpt]
    refine .adtOld rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
      (fun j hj => ?_)
    · simpa only [List.getElem_map] using
        LftComp.replaceDead (hlfts i (by simpa using hi)) γ
    · have hmode : T_d.adtMode j .fnptr = .fnptr := by
        unfold TypeDecl.adtMode
        split
        · rfl
        · rfl
      have hj' : j < τs.length := by simpa using hj
      have harg := ih j hj' hmode γ hγ ((Ty.WellFormed.adt_iff.mp hw).2.1 _
        (List.getElem_mem hj')) ((Ty.WellFormed.adt_iff.mp hw').2.1 _
          (List.getElem_mem (hlenτ ▸ hj')))
      rw [hmode]
      simpa only [List.getElem_map] using harg
  case cons =>
    intros
    rename_i h₀ h₁ hlenτ hargs hlenυ _ ihυ hm γ hγ Α' hw hw'
    subst h₀ h₁
    obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormed.cons_iff.mp hw
    obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormed.cons_iff.mp hw'
    simp only [Ty.mapOptLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
      (fun k hk => ?_)
    · rw [List.length_map] at hj
      simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
    · rw [List.length_map] at hk
      simpa only [List.getElem_map] using ihυ k hk hm γ hγ Α' (hwυ _ (List.getElem_mem hk))
        (hwυ' _ (List.getElem_mem (hlenυ ▸ hk)))
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf h₀ h₁ hd hα hlenτ hargs hn hfields hlenυ _ ihυ harity hex
      hm γ hγ Α' hw hw'
    subst h₀ h₁ hfields
    obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormed.cons_iff.mp hw
    have hwτ' := (Ty.WellFormed.adt_iff.mp hw').2.1
    rw [Ty.mapOptLifetimes_adt_ofOpt]
    simp only [Ty.mapOptLifetimes]
    refine .consAdtOld rfl rfl hd (by simpa using hα) (by simpa using hlenτ) (fun j hj => ?_) hn
      rfl (by simpa [TypeDecl.fieldTypes_eq_substDecl] using hlenυ) (fun k hk => ?_) (by simpa using harity) hex
    · rw [List.length_map] at hj
      simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
    · rw [List.length_map] at hk
      have hkf := hlenυ ▸ hk
      have hih := ihυ k hk hm γ hγ Α' (hwυ _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormed hD hd hw' k hkf)
      refine SubtypeM.trans (by simpa only [List.getElem_map] using hih)
        (TypeDecl.fieldTypes_mapOpt_subtype hD hd hex hw' (Γ.replaceDead γ) hkf
          (by simpa [TypeDecl.fieldTypes_eq_substDecl] using hkf) .fnptr _ Α').1
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf h₀ h₁ hd hα hone hlenτ hargs hfields hlenυ _ ihυ harity hex
      hm γ hγ Α' hw hw'
    subst h₀ h₁ hfields
    have hwτ := (Ty.WellFormed.adt_iff.mp hw).2.1
    obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormed.cons_iff.mp hw'
    rw [Ty.mapOptLifetimes_adt_ofOpt]
    simp only [Ty.mapOptLifetimes]
    refine .adtStructOld rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ)
      (fun j hj => ?_) rfl (by simpa [TypeDecl.fieldTypes_eq_substDecl] using hlenυ)
      (fun k hk => ?_) (by simpa using harity) hex
    · rw [List.length_map] at hj
      simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
    · have hkf : k < (T_d.fieldTypes 0 αs τs).length := by simpa [TypeDecl.fieldTypes_eq_substDecl] using hk
      have hih := ihυ k hkf hm γ hγ Α' (TypeDecl.fieldTypes_wellFormed hD hd hw k hkf)
        (hwυ' _ (List.getElem_mem (hlenυ ▸ hkf)))
      refine SubtypeM.trans
        (TypeDecl.fieldTypes_mapOpt_subtype hD hd hex hw (Γ.replaceDead γ) hkf hk .fnptr _ Α').2
        (by simpa only [List.getElem_map] using hih)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α _ v₀ v₁ γ₁ δ n n' C C' τs τs' τ τ' βs ιs hγ₁ hΓ_fb hv₀ hv₁ hlen
      hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hm γ hγ Α' _ _
    subst hΓ_fb hΓ' hΓ₃
    have hγ₁Γ : γ₁ ∉ Γ.live := fun hm' => hγ₁ (by
      simp only [Finset.mem_union]
      exact .inl (.inl (LftCtx.live_sub_lifetimes _ _ hm')))
    exact SubtypeM.fnptr_substDead_swap
      (SubtypeM.fnPtr_replaced hv₀ hv₁ hlen hfr hC' hδ hιlen hιlive hC hsat hargs hret ∅
        .fnptr) hγ₁Γ hγ Α'
  case symbolicElim =>
    intros
    rename_i _ _ hne hm _ _ _ _ _
    exact absurd hm hne
  case symbolicSubtype =>
    intros
    rename_i _ _ hne _ _ hm _ _ _ _ _
    exact absurd hm hne
  case ifThenElse =>
    intros
    rename_i h₀ h₁ _ _ ih₀ ih₁ hm γ hγ Α' hw hw'
    subst h₀ h₁
    rw [Ty.WellFormed.ifThenElse_iff] at hw hw'
    simp only [Ty.mapOptLifetimes]
    exact .ifThenElse rfl rfl (ih₀ hm γ hγ Α' hw.2.1 hw'.2.1) (ih₁ hm γ hγ Α' hw.2.2 hw'.2.2)
  case variants =>
    intro Γ Α m v₀ v₁ T T_d τs τs' V V' σ h₀ h₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσd
      hlen' _ ih hm γ hγ Α' hw hw'
    subst h₀ h₁ hσd hm
    obtain ⟨hwτ, hwυ⟩ := hw.variants_inv
    obtain ⟨hwτ', hwυ'⟩ := hw'.variants_inv
    have hwg := Ty.WellFormed.iff_closed_L.mp (hw'.mapOptR hD (Γ.replaceDead γ))
    rw [Ty.mapOptLifetimes_variants] at hwg
    obtain ⟨-, ⟨T_d', hd', -, -, -, hcg⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwg.2
    obtain rfl := hd.unique hd'
    rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants]
    refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
      (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
      (fun n hn => ?_)
      (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
      (fun n υs' h k hk hk' => hcg n υs' h.2 k hk hk')
    · rw [List.length_map] at hj
      simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
    · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
      exact hnone n hn
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      rw [List.length_map] at hk hk'
      simpa only [List.getElem_map] using
        ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k hk hk' rfl γ hγ Α' (hwυ n υs₀ h₀ k hk) (hwυ' n υs₀' h₀' k hk')
    · obtain ⟨hl, hl'⟩ := h
      obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
      simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
  case consVariants =>
    intro Γ Α m v₀ v₁ T T_d n τs υs V h₀ h₁ hd hV hn hnone _ γ _ _ _ _
    subst h₀ h₁
    rw [Ty.mapOptLifetimes_variants]
    simp only [Ty.mapOptLifetimes]
    refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
  case variantsCons =>
    intro Γ Α m v₀ v₁ T T_d n τs τs' υs υs' V h₀ h₁ hd hV hlenτ hargs hn hnone hlenυ _ ih
      hm γ hγ Α' hw hw'
    subst h₀ h₁
    obtain ⟨hwτ, hwυ⟩ := hw.variants_inv
    obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormed.cons_iff.mp hw'
    rw [Ty.mapOptLifetimes_variants]
    simp only [Ty.mapOptLifetimes]
    refine .variantsCons (υs := υs.map (Ty.mapOptLifetimes (Γ.replaceDead γ))) rfl rfl hd
      (by simpa using hV) (by simpa using hlenτ) (fun j hj => ?_) ?_ (fun n' hn' => ?_)
      (by simpa using hlenυ) (fun k hk => ?_)
    · rw [List.length_map] at hj
      simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
    · rw [Variants.lookup_map_optMap, hn]
      rfl
    · rw [Variants.lookup_map_optMap, hnone n' hn']
      rfl
    · rw [List.length_map] at hk
      simpa only [List.getElem_map] using ih k hk hm γ hγ Α' (hwυ n υs hn k hk)
        (hwυ' _ (List.getElem_mem (hlenυ ▸ hk)))
  case variantsAdt =>
    intro Γ Α m v₀ v₁ T T_d αs' τs τs' V σ h₀ h₁ hd hα hlenτ harity hargs hV hex hσd hlen _ ih
      hm γ hγ Α' hw hw'
    subst h₀ h₁ hσd hm
    obtain ⟨hwτ, hwυ⟩ := hw.variants_inv
    have hwτ' := (Ty.WellFormed.adt_iff.mp hw').2.1
    rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_adt_ofOpt]
    refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
      (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
      rfl (fun n υs h => ?_)
      (fun n υs h k hk hk' => ?_)
    · rw [List.length_map] at hj
      simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      exact hex n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      simpa using hlen n υs₀ h₀
    · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.length_map] at hk
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hkg : k < (T_d.fieldTypes n (αs'.map (Γ.replaceDead γ))
          (τs'.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))).length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have hwf := TypeDecl.fieldTypes_wellFormed hD hd hw' k hkf
      rw [TypeDecl.getElem_fieldTypes hkf hk'] at hwf
      have hih := ih n υs₀ h₀ k hk hk' rfl γ hγ Α' (hwυ n υs₀ h₀ k hk) hwf
      have h2 := (TypeDecl.fieldTypes_mapOpt_subtype hD hd (hex n υs₀ h₀) hw' (Γ.replaceDead γ) hkf hkg .fnptr
        (Γ.freshBelow γ) Α').1
      rw [TypeDecl.getElem_fieldTypes hkf hk', TypeDecl.getElem_fieldTypes hkg hk'] at h2
      exact SubtypeM.trans (by simpa only [List.getElem_map] using hih) h2
  case sharedShrLoanLeft =>
    intros
    rename_i hms _ _ _ _ hm _ _ _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedBot =>
    intros
    rename_i hms _ _ _ hm _ _ _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight | sharedShrBorrowDeadRight =>
    intros
    rename_i hms _ _ _ _ hm _ _ _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
    intros
    rename_i hms _ _ _ _ hm _ _ _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedResLoan =>
    intros
    rename_i hms _ _ _ _ _ _ _ _ _ hm _ _ _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
    intros
    rename_i hms _ _ _ _ _ hm _ _ _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case covariant =>
    intros
    rename_i _ ih hm γ hγ hw hw'
    exact .covariant (ih hm γ hγ ∅ hw hw')
  case contravariant =>
    intros
    rename_i _ ih hm γ hγ hw hw'
    exact .contravariant (ih hm γ hγ ∅ hw' hw)
  case invariant =>
    intros
    rename_i _ _ ih₀ ih₁ hm γ hγ hw hw'
    exact .invariant (ih₀ hm γ hγ ∅ hw hw') (ih₁ hm γ hγ ∅ hw' hw)
  case fsubtype => intros; trivial
  case fvar => intros; trivial
  case fbox => intros; trivial
  case ftuple => intros; trivial
  case flit => intros; trivial
  case fmutBorrow => intros; trivial
  case fshrBorrow => intros; trivial
  case fmutLoan => intros; trivial
  case fshrLoan => intros; trivial
  case fresBorrow => intros; trivial
  case fresLoan => intros; trivial
  case fadt => intros; trivial
  case fcons => intros; trivial
  case fstruct => intros; trivial
  case fbot => intros; trivial
  case ffnPtr => intros; trivial
  case fsymbolic => intros; trivial
  case fifThenElse => intros; trivial
  case fvariants => intros; trivial

/-- **R-stability** of a comparison in the `fnptr` mode (`subtypeBlock_fnptr_replaceDead`). -/
theorem SubtypeM.fnptr_replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty} (h : SubtypeM D Δ Γ Α .fnptr τ τ')
    (hw : τ.WellFormed D Δ) {γ : Lifetime} (hγ : γ ∉ Γ.live) (Α' : LftSet) :
    SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (τ.mapOptLifetimes (Γ.replaceDead γ))
      (τ'.mapOptLifetimes (Γ.replaceDead γ)) :=
  subtypeBlock_fnptr_replaceDead hD h rfl γ hγ Α' hw
    (Ty.WellFormed.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hw.closed, (h.wellFormedL_iff hD hw.closed).mp hw.toL⟩)

/-- **R-stability** of a variance-indexed comparison in the `fnptr` mode. -/
theorem SubtypeMV.fnptr_replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {p : Variance} {τ τ' : Ty} (h : SubtypeMV D Δ Γ .fnptr p τ τ')
    (hw : τ.WellFormed D Δ) (hw' : τ'.WellFormed D Δ)
    {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    SubtypeMV D Δ (Γ.freshBelow γ) .fnptr p (τ.mapOptLifetimes (Γ.replaceDead γ))
      (τ'.mapOptLifetimes (Γ.replaceDead γ)) := by
  cases h with
  | covariant h₀ => exact .covariant (h₀.fnptr_replaceDead hD hw hγ ∅)
  | contravariant h₀ => exact .contravariant (h₀.fnptr_replaceDead hD hw' hγ ∅)
  | invariant h₀ h₁ =>
      exact .invariant (h₀.fnptr_replaceDead hD hw hγ ∅) (h₁.fnptr_replaceDead hD hw' hγ ∅)

end BorrowCheck.BC
