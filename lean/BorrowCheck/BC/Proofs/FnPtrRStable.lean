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

/-- Mapping the lifetimes of `(T_d.fieldTypes n ᾱ τ̄ γ̄)` is instantiating at the mapped
    arguments: the declared fields only mention the binders and no `∅`. -/
theorem TypeDecl.fieldTypes_mapOpt {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} {αs γs : List (Option Lifetime)}
    (hlen : αs.length = T_d.lifetimes.length) (hγ : γs.length = (T_d.ctorExists n).length)
    (τs : List Value) (g : Option Lifetime → Option Lifetime) :
    (T_d.fieldTypes n αs τs γs).map (Value.mapOptLifetimes g) =
      T_d.fieldTypes n (αs.map g) (τs.map (Value.mapOptLifetimes g)) (γs.map g) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  rw [TypeDecl.padLftArgs_of_length hlen,
    TypeDecl.padLftArgs_of_length (by simpa using hlen)]
  refine List.map_congr_left fun τ hτ => ?_
  have hctor : T_d.ctor n ∈ T_d.constructors ∨ (T_d.ctor n).fields = [] := by
    simp only [TypeDecl.ctor]
    cases hn : T_d.constructors[n]? with
    | none => exact .inr rfl
    | some Ctor => exact .inl (by simpa using List.mem_of_getElem? hn)
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    rcases hctor with h | h
    · exact h
    · rw [h] at hτ; simp at hτ
  have hcons := (hD.1 T T_d hd).1
  have hS : τ.allLifetimes ⊆ (T_d.ctorBinders n).boundLifetimes := by
    rw [TypeDecl.boundLifetimes_ctorBinders]
    exact (hcons.1 _ hmem τ hτ).1
  have hlen' : (αs ++ γs).length = (T_d.ctorBinders n).lifetimes.length := by
    simp [TypeDecl.ctorBinders, hlen, hγ]
  refine Value.substDecl_mapOpt g τ (hcons.2.1 _ hmem τ hτ) hS
    (fun x hx => ?_) (fun a => ?_)
  · rw [TypeDecl.lftArg_map_of_bound (LftVar.mapFree g) (by simpa using hlen') hx]
    congr 1
    simp [List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]
  · rw [TypeDecl.tyArg_map_ext]
    cases (T_d.ctorBinders n).tyArg τs a with
    | none => simp [Value.mapOptLifetimes]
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

@[simp] theorem Value.mapOptLifetimes_adt_ofOpt (g : Option Lifetime → Option Lifetime)
    (T : String) (αs : List (Option Lifetime)) (τs : List Value) :
    (Value.adt T (αs.map LftVar.ofOpt) τs).mapOptLifetimes g =
      .adt T ((αs.map g).map LftVar.ofOpt) (τs.map (Value.mapOptLifetimes g)) := by
  simp [Value.mapOptLifetimes, List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]

/-- **Compatibility survives any map of the optional free lifetimes**, in a well-formed
    declaration context (the declared field types mention no `∅`) and for a map sending no
    lifetime to `∅` (the binders of function pointers are opened at the mapped lifetimes). -/
theorem Compat.mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed)
    (g : Option Lifetime → Option Lifetime) (hg : ∀ x, ∃ y, g (some x) = some y) {a b : Value}
    (h : Compat D a b) :
    Compat D (a.mapOptLifetimes g) (b.mapOptLifetimes g) := by
  induction h with
  | refl he => subst he; exact .refl rfl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | tuple h₀ h₁ hlen _ ih =>
      subst h₀ h₁
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simpa using hlen) fun i hi => ?_
      simpa only [List.getElem_map] using ih i (by simpa using hi)
  | literalValue h₀ h₁ =>
      subst h₀ h₁
      simpa [Value.mapOptLifetimes, Literal.Val.toType] using
        (Compat.literalValue (D := D) rfl rfl)
  | mutBorrow h₀ h₁ _ _ ih₁ ih₂ =>
      subst h₀ h₁
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutBorrow rfl rfl ih₁ ih₂
  | shrBorrow h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst h₀ h₁
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst h₀
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst h₀
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .shrLoan rfl ih
  | resBorrow h₀ _ ih =>
      subst h₀
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free] at ih ⊢
      exact .resBorrow rfl ih
  | resLoan h₀ _ _ _ ih₁ ih₂ ih₃ =>
      subst h₀
      simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
      exact .resLoan rfl ih₁ ih₂ ih₃
  | bot h₀ _ ih =>
      subst h₀
      simp only [Value.mapOptLifetimes]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen _ ih =>
      subst h₀ h₁
      rw [Value.mapOptLifetimes_adt_ofOpt, Value.mapOptLifetimes_adt_ofOpt]
      refine .adt rfl rfl (by simpa using hlenα) (by simpa using hlen) fun j hj => ?_
      simpa only [List.getElem_map] using ih j (by simpa using hj)
  | @consAdt _ _ T T_d n αs' τs τs' υs τf h₀ h₁ hd hα hlenτ _ hn hf hlenυ _ ihτ ihυ =>
      subst h₀ h₁ hf
      rw [Value.mapOptLifetimes_adt_ofOpt]
      simp only [Value.mapOptLifetimes]
      have hF := TypeDecl.fieldTypes_mapOpt hD hd hα (n := n)
        (γs := T_d.existsArgs n none) (by simp [TypeDecl.existsArgs]) τs' g
      have hlenF : (T_d.fieldTypes n (αs'.map g) (τs'.map (Value.mapOptLifetimes g))
          (T_d.existsArgs n none)).length = (T_d.fieldTypes n αs' τs'
          (T_d.existsArgs n none)).length := by
        simp [TypeDecl.fieldTypes]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hn rfl (by simpa [hlenF] using hlenυ) fun k hk => ?_
      · simpa only [List.getElem_map] using ihτ j (by simpa using hj)
      · have ih := ihυ k (by simpa using hk)
        by_cases hE : (T_d.existsArgs n none).map g = T_d.existsArgs n none
        · rw [hE] at hF
          simpa only [List.getElem_map, ← hF] using ih
        · -- TODO: here `T_d.C_n` has existential lifetimes and `g ∅ ≠ ∅`, so the mapped field
          -- types instantiate them with `g ∅` while `Compat-Cons-Adt` requires `∅`. Closing
          -- this case needs a lemma relating by `Compat` two instantiations of a declared field
          -- type that differ only on its existential lifetimes (kept out of function pointers
          -- and ADT lifetime arguments by `TypeDecl.WfExists`); its constructor and reserved-loan
          -- cases need `Compat` to survive the instantiation of the declaration, which needs
          -- the well-formedness of the type arguments `τs'`, not assumed by this statement.
          sorry
  | fnPtr h₀ h₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst h₀ h₁
      rename_i γs γs'
      set f : Lifetime → Lifetime := fun x => (g (some x)).getD x with hf
      have hmap : ∀ l : List Lifetime, (l.map some).map g = (l.map f).map some := by
        intro l
        simp only [List.map_map]
        refine List.map_congr_left fun x _ => ?_
        obtain ⟨y, hy⟩ := hg x
        simp [hf, hy]
      have hcl : ∀ (l : List Lifetime) (C₀ : List LftVarConstraint),
          LftVarConstraint.Closed (LftVarConstraint.openBody (l.map some) C₀) →
          LftVarConstraint.Closed (LftVarConstraint.openBody ((l.map f).map some)
            (LftVarConstraint.mapFree g C₀)) := by
        intro l C₀ h
        rw [LftVarConstraint.openBody, LftVarConstraint.closed_openLft_mapFree,
          LftVarConstraint.closed_openLft_congr (a' := l.map some) (by simp)]
        exact h
      have hopen : ∀ (l : List Lifetime) (v : Value),
          (v.openBody (l.map some)).mapOptLifetimes g =
            (v.mapOptLifetimes g).openBody ((l.map f).map some) := by
        intro l v
        rw [Value.openBody, Value.openBody, Value.mapOptLifetimes_openLft, hmap]
      simp only [Value.mapOptLifetimes]
      refine .fnPtr rfl rfl (by simpa using hγ) (by simpa using hγ') (by simpa using hlen)
        (hcl _ _ hC) (hcl _ _ hC') (fun k hk => ?_) ?_
      · have h := ihs k (by simpa using hk)
        rw [hopen, hopen] at h
        simpa only [List.getElem_map] using h
      · have h := ih
        rw [hopen, hopen] at h
        exact h
  | symbolic h₀ _ ih =>
      subst h₀
      simp only [Value.mapOptLifetimes] at ih ⊢
      exact .symbolic rfl ih
  | ifThenElse h₀ _ _ ih₀ ih₁ =>
      subst h₀
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse rfl ih₀ ih₁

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
  · refine .mem fun hm => hx ?_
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
theorem Value.mapOpt_substDead_swap {Γ : LftCtx} {γ₁ γ : Lifetime} (h₁ : γ₁ ∉ Γ.live)
    (h : γ ∉ Γ.live) (v : Value) :
    (v.mapOptLifetimes (Γ.substDead γ₁)).substLifetimes (Equiv.swap γ₁ γ) =
      v.mapOptLifetimes (Γ.substDead γ) := by
  rw [Value.substLifetimes_eq_mapOpt, Value.mapOptLifetimes_comp]
  refine congrArg (fun g => v.mapOptLifetimes g) (funext fun a => ?_)
  by_cases hd : LftDead Γ a
  · simp only [LftCtx.substDead_of_dead hd, Option.map_some, Equiv.swap_apply_left]
  · rw [LftCtx.substDead_of_not_dead hd, LftCtx.substDead_of_not_dead hd]
    rcases a with _ | x
    · exact absurd .empty hd
    · have hx : x ∈ Γ.live := by
        by_contra hx
        exact hd (.mem hx)
      have hx₁ : x ≠ γ₁ := fun he => h₁ (he ▸ hx)
      have hxγ : x ≠ γ := fun he => h (he ▸ hx)
      simp only [Option.map_some, Equiv.swap_apply_of_ne_of_ne hx₁ hxγ]

/-- A comparison in the `fnptr` mode of types replaced at `γ₁` is one of the types replaced at
    `γ`, for `γ₁` and `γ` not live in `Γ`, at every `Α`. -/
theorem SubtypeM.fnptr_substDead_swap {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {γ₁ γ : Lifetime} {a b : Value}
    (hab : SubtypeM D Δ (Γ.freshBelow γ₁) Α .fnptr (a.mapOptLifetimes (Γ.substDead γ₁))
      (b.mapOptLifetimes (Γ.substDead γ₁)))
    (h₁ : γ₁ ∉ Γ.live) (h : γ ∉ Γ.live) (Α' : LftSet) :
    SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) := by
  have hc := SubtypeM.collapse hab (LftMorph.freshBelow_swap h₁ h)
  rw [Value.mapOpt_substDead_swap h₁ h, Value.mapOpt_substDead_swap h₁ h] at hc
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
    (`Value.replaceDead_freshBelow_idem`), and the premise context at `γ₂` weakens the one
    at `γ` except on `γ₂`. Every mode, every `Α`. -/
theorem SubtypeM.fnPtr_replaced {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_fn τ'_fn : Value} {γ δ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {βs ιs : List Lifetime}
    (hv₀ : Value.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
      τ'_fn.allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hδ : δ ∉ ((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hιlen : ιs.length = n)
    (hιlive : ∀ ι ∈ ιs, LftLive (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : (((Γ.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      SubtypeM D Δ (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        (τs'[k].openBody (βs.map some)) (τs[k].openBody (ιs.map some)))
    (hret : SubtypeM D Δ (((Γ.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ∅ .fnptr
        (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some)))
    (Α : LftSet) (m : SubtypeMode) :
    SubtypeM D Δ (Γ.freshBelow γ) Α m (Value.replaceDead Γ γ τ_fn)
      (Value.replaceDead Γ γ τ'_fn) := by
  rw [hv₀, hv₁]
  -- the source constraints of the target pointer, before the replacement
  obtain ⟨C'₀, τs'₀, τ'₀, hτ'₀, hC'eq, -, -⟩ := Value.mapOptLifetimes_eq_fnPtr hv₁
  set Γ₁ := Γ.freshBelow γ with hΓ₁
  set E := LftVarConstraint.openFree (βs.map some) C' with hE
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := n') (C := C')
    (τs := τs') (τ := τ')
  obtain ⟨γ₂, hγ₂⟩ := Infinite.exists_notMem_finset (Γ₁.lifetimes ∪
    (Value.fnPtr n C τs τ).allLifetimes ∪
    (Value.fnPtr n' C' τs' τ').allLifetimes ∪ βs.toFinset ∪ {δ} ∪ ιs.toFinset)
  simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, not_or] at hγ₂
  obtain ⟨⟨⟨⟨⟨hγ₂Γ, hγ₂v₀⟩, hγ₂v₁⟩, hγ₂β⟩, hγ₂δ⟩, hγ₂ι⟩ := hγ₂
  have hLv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := LftCtx.live_sub_lifetimes
  have hγΓ₁ : γ ∈ Γ₁.lifetimes := LftCtx.mem_lifetimes_freshBelow Γ γ
  have hsub₀ : (Value.fnPtr n C τs τ).allLifetimes ⊆ insert γ τ_fn.allLifetimes := by
    rw [← hv₀]; exact Value.allLifetimes_mapOpt_substDead_subset Γ γ τ_fn
  have hsub₁ : (Value.fnPtr n' C' τs' τ').allLifetimes ⊆ insert γ τ'_fn.allLifetimes := by
    rw [← hv₁]; exact Value.allLifetimes_mapOpt_substDead_subset Γ γ τ'_fn
  have hβΓ₁ : ∀ β ∈ βs, β ∉ Γ₁.lifetimes := fun β hb hm =>
    hfr.not_mem hb (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  have hβv₀ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ).allLifetimes := fun β hb hm => by
    rcases Finset.mem_insert.mp (hsub₀ hm) with he | hm'
    · exact hβΓ₁ β hb (he ▸ hγΓ₁)
    · exact hfr.not_mem hb (Finset.mem_union_left _ (Finset.mem_union_right _ hm'))
  have hβv₁ : ∀ β ∈ βs, β ∉ (Value.fnPtr n' C' τs' τ').allLifetimes := fun β hb hm => by
    rcases Finset.mem_insert.mp (hsub₁ hm) with he | hm'
    · exact hβΓ₁ β hb (he ▸ hγΓ₁)
    · exact hfr.not_mem hb (Finset.mem_union_right _ hm')
  have hlifeFB : ∀ x, x ∈ (Γ₁.freshBelow γ₂).lifetimes → x = γ₂ ∨ x ∈ Γ₁.lifetimes := by
    intro x hx
    rcases Finset.mem_insert.mp (LftCtx.mem_live_of_mem_lifetimes hx) with h | h
    · exact .inl h
    · exact .inr (hLv _ _ h)
  have hfr₂ : Fresh n' βs ((Γ₁.freshBelow γ₂).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes) := by
    refine Fresh.of_forall hfr.1 hfr.2.1 fun β hb hm => ?_
    simp only [Finset.mem_union] at hm
    rcases hm with (hm | hm) | hm
    · rcases hlifeFB β hm with he | hm'
      · exact hγ₂β (he ▸ hb)
      · exact hβΓ₁ β hb hm'
    · exact hβv₀ β hb hm
    · exact hβv₁ β hb hm
  -- the extensions kill nothing
  have hidC : LftVarConstraint.mapFree (Γ₁.substDead γ₂) C' = C' := by
    rw [← hC'eq, LftVarConstraint.mapFree_comp]
    exact congrArg (fun g => LftVarConstraint.mapFree g C'₀)
      (funext fun a => Γ.substDead_freshBelow_idem γ γ₂ a)
  have hcl₁ : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Γ.substDead γ) C'₀)) := by rw [hC'eq]; exact hC'
  have hcl₂ : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
      (LftVarConstraint.mapFree (Γ₁.substDead γ₂) C')) := by rw [hidC]; exact hC'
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
      (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n' C' τs' τ').allLifetimes := by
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
  have hopen : ∀ (x : Value) (l : List Lifetime), γ₂ ∉ x.allLifetimes → γ₂ ∉ l →
      γ₂ ∉ (x.openBody (l.map some)).allLifetimes := fun x l hx hl hm => by
    rcases Value.mem_allLifetimes_openBody hm with h | h
    · exact hx h
    · exact hl h
  have hW : ∀ {a b : Value}, SubtypeM D Δ ((Γ₁.extend βs E).freshBelow δ) ∅ .fnptr a b →
      γ₂ ∉ a.allLifetimes → γ₂ ∉ b.allLifetimes →
      SubtypeM D Δ (((Γ₁.freshBelow γ₂).extend βs E).freshBelow δ) ∅ .fnptr a b :=
    fun h ha hb => subtypeMBlock_leExcept.1 h _ _ hle₃
      (fun z hz => (Finset.mem_singleton.mp hz) ▸ hγ₂o)
      (fun z hz => (Finset.mem_singleton.mp hz) ▸ ha)
      (fun z hz => (Finset.mem_singleton.mp hz) ▸ hb)
      LftSet.lifetimes_empty
  refine SubtypeM.fnPtr (γ := γ₂) (δ := δ) (βs := βs) (ιs := ιs) ?_ rfl
    (by rw [← hv₀]; exact Value.replaceDead_freshBelow_idem Γ γ γ₂ τ_fn)
    (by rw [← hv₁]; exact Value.replaceDead_freshBelow_idem Γ γ γ₂ τ'_fn)
    hlen hfr₂ hC' rfl hδ₂ rfl hιlen (fun ι hι => ?_) hC (fun c hc => ?_) (fun k hk => ?_) ?_
  · simp only [Finset.mem_union, not_or]
    exact ⟨⟨hγ₂Γ, hγ₂v₀⟩, hγ₂v₁⟩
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
      (hopen _ _ (fun hm => hγ₂v₀ (hτs₀ _ (List.getElem_mem hk) _ hm)) hγ₂ι)
  · exact hW hret (hopen _ _ (fun hm => hγ₂v₀ (hτ₀ _ hm)) hγ₂ι)
      (hopen _ _ (fun hm => hγ₂v₁ (hτ₁ _ hm)) hγ₂β)

/-! ### R-stability -/

/-- A replacing map sends no lifetime to `∅`. -/
theorem LftCtx.substDead_some (Γ : LftCtx) (γ : Lifetime) (x : Lifetime) :
    ∃ y, Γ.substDead γ (some x) = some y := by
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
    ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
      (h : SubtypeM D Δ Γ Α m τ τ'),
      (fun Γ _ m τ τ' _ => m = .fnptr → ∀ γ, γ ∉ Γ.live → ∀ Α' : LftSet,
        SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (τ.mapOptLifetimes (Γ.substDead γ))
          (τ'.mapOptLifetimes (Γ.substDead γ))) Γ Α m τ τ' h := by
  have hg : ∀ (Γ : LftCtx) (γ : Lifetime) (x : Lifetime),
      ∃ y, Γ.substDead γ (some x) = some y := LftCtx.substDead_some
  refine @SubtypeM.recAll D Δ
      (fun Γ _ m τ τ' _ => m = .fnptr → ∀ γ, γ ∉ Γ.live → ∀ Α' : LftSet,
        SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (τ.mapOptLifetimes (Γ.substDead γ))
          (τ'.mapOptLifetimes (Γ.substDead γ)))
      (fun Γ m p τ τ' _ => m = .fnptr → ∀ γ, γ ∉ Γ.live →
        SubtypeMV D Δ (Γ.freshBelow γ) .fnptr p (τ.mapOptLifetimes (Γ.substDead γ))
          (τ'.mapOptLifetimes (Γ.substDead γ)))
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse
  case refl =>
    intros
    rename_i h₀ _ _ _ _
    subst h₀
    exact .refl rfl
  case transRule =>
    intros
    rename_i ih₀ ih₁ hm γ hγ Α'
    exact .transRule (ih₀ hm γ hγ Α') (ih₁ hm γ hγ Α')
  case literalValue =>
    intros
    rename_i h₀ h₁ _ γ _ Α'
    subst h₀ h₁
    simpa [Value.mapOptLifetimes, Literal.Val.toType] using
      (SubtypeM.literalValue (D := D) (Δ := Δ) (Γ := _) (Α := Α') (m := .fnptr) rfl rfl)
  case mutBorrow =>
    intros
    rename_i h₀ h₁ hle _ _ ihp ihc hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .mutBorrow rfl rfl (LftLe.replaceDead hle γ) (ihp hm γ hγ ∅) (ihc hm γ hγ _)
  case shrBorrow =>
    intros
    rename_i h₀ h₁ hle _ ih hm γ hγ Α'
    subst h₀ h₁ hm
    have hsh : SubtypeMode.share .fnptr = .fnptr := by simp [SubtypeMode.share]
    have ih := ih hsh γ hγ ∅
    rw [← hsh] at ih
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .shrBorrow rfl rfl (LftLe.replaceDead hle γ) ih
  case mutLoan =>
    intros
    rename_i h₀ h₁ hle _ ih hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .mutLoan rfl rfl (LftLe.replaceDead hle γ) (ih hm γ hγ Α')
  case shrLoan =>
    intros
    rename_i h₀ h₁ hle _ ih hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .shrLoan rfl rfl (LftLe.replaceDead hle γ) (ih hm γ hγ _)
  case resBorrow =>
    intros
    rename_i h₀ h₁ hα hβ _ _ ihp ihf hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .resBorrow rfl rfl (LftLe.replaceDead hα γ) (LftLe.replaceDead hβ γ)
      (ihp hm γ hγ _) (ihf hm γ hγ ∅)
  case resBorrowActivate =>
    intros
    rename_i _ _ hne _ hm _ _ _
    exact absurd hm hne
  case resBorrowRight =>
    intros
    rename_i h₀ h₁ _ _ _ _
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .resBorrowRight rfl rfl
  case resLoan =>
    intros
    rename_i h₀ h₁ hα hβ _ _ _ ihp ihc ihf hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .resLoan rfl rfl (LftLe.replaceDead hα γ) (LftLe.replaceDead hβ γ)
      (ihp hm γ hγ ∅) (ihc hm γ hγ _) (ihf hm γ hγ Α')
  case resLoanActivate =>
    intros
    rename_i _ _ hne _ _ _ _ hm _ _ _
    exact absurd hm hne
  case resLoanDeadRight =>
    intros
    rename_i _ _ hne _ _ _ hm _ _ _
    exact absurd hm hne
  case shrLoanSubsumed =>
    intros
    rename_i _ _ hne _ _ _ _ hm _ _ _
    exact absurd hm hne
  case box =>
    intros
    rename_i h₀ h₁ _ ih hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes]
    exact .box rfl rfl (ih hm γ hγ Α')
  case tuple =>
    intros
    rename_i h₀ h₁ hlen _ ih hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes]
    refine .tuple rfl rfl (by simpa using hlen) fun i hi => ?_
    simpa only [List.getElem_map] using ih i (by simpa using hi) hm γ hγ Α'
  case bot =>
    intros
    rename_i Γ _ _ _ _ _ _ h₀ h₁ _ hc hbot _ hm γ hγ Α'
    subst h₀ h₁
    obtain ⟨τ'', rfl⟩ := hbot hm
    have hc' := Compat.mapOptLifetimes hD (Γ.substDead γ) (hg _ γ) hc
    simp only [Value.mapOptLifetimes] at hc' ⊢
    exact .bot rfl rfl (.bot rfl) hc' (fun _ => ⟨_, rfl⟩)
  case mutLoanDeadLeft =>
    intros
    rename_i _ _ hne _ _ _ hm _ _ _
    exact absurd hm hne
  case shrLoanDeadLeft =>
    intros
    rename_i _ _ hne _ _ _ hm _ _ _
    exact absurd hm hne
  case mutLoanRight =>
    intros
    rename_i _ _ hne _ _ _ _ hm _ _ _
    exact absurd hm hne
  case mutLoanSame =>
    intros
    rename_i h₀ h₁ _ ih hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .mutLoanSame rfl rfl (ih hm γ hγ Α')
  case shrLoanRight =>
    intros
    rename_i h₀ h₁ _ ih hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes, LftVar.mapFree_bind_free]
    exact .shrLoanRight rfl rfl (ih hm γ hγ _)
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' h₀ h₁ hd hlenα hlfts hlenτ _ ih hm γ hγ Α'
    subst h₀ h₁ hm
    rw [Value.mapOptLifetimes_adt_ofOpt, Value.mapOptLifetimes_adt_ofOpt]
    refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_) (by simpa using hlenτ)
      (fun j hj => ?_)
    · simpa only [List.getElem_map] using
        LftComp.replaceDead (hlfts i (by simpa using hi)) γ
    · have hmode : T_d.adtMode j .fnptr = .fnptr := by
        unfold TypeDecl.adtMode
        split
        · rfl
        · rfl
      have harg := ih j (by simpa using hj) hmode γ hγ
      rw [hmode]
      simpa only [List.getElem_map] using harg
  case cons =>
    intros
    rename_i h₀ h₁ hlenτ hargs hlenυ _ ihυ hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
      (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hg _ γ) (hargs j (by simpa using hj))
    · simpa only [List.getElem_map] using ihυ k (by simpa using hk) hm γ hγ Α'
  case consAdt =>
    intros
    rename_i h₀ h₁ hd hα hlenτ hargs hn hex hfields hlenυ _ ihυ hm γ hγ Α'
    subst h₀ h₁ hfields
    rw [Value.mapOptLifetimes_adt_ofOpt]
    simp only [Value.mapOptLifetimes]
    refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) (fun j hj => ?_) hn
      hex (TypeDecl.fieldTypes_mapOpt hD hd hα (γs := []) (by simp [hex]) _ _).symm (by simpa using hlenυ)
      (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hg _ γ) (hargs j (by simpa using hj))
    · simpa only [List.getElem_map] using ihυ k (by simpa using hk) hm γ hγ Α'
  case adtStruct =>
    intros
    rename_i h₀ h₁ hd hα hone hex hlenτ hargs hfields hlenυ _ ihυ hm γ hγ Α'
    subst h₀ h₁ hfields
    rw [Value.mapOptLifetimes_adt_ofOpt]
    simp only [Value.mapOptLifetimes]
    refine .adtStruct rfl rfl hd (by simpa using hα) hone hex (by simpa using hlenτ)
      (fun j hj => ?_) (TypeDecl.fieldTypes_mapOpt hD hd hα (γs := []) (by simp [hex]) _ _).symm
      (by simpa using hlenυ)
      (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        Compat.mapOptLifetimes hD _ (hg _ γ) (hargs j (by simpa using hj))
    · simpa only [List.getElem_map] using ihυ k (by simpa using hk) hm γ hγ Α'
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ₃ Α _ v₀ v₁ γ₁ δ n n' C C' τs τs' τ τ' βs ιs hγ₁ hΓ_fb hv₀ hv₁ hlen
      hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hm γ hγ Α'
    subst hΓ_fb hΓ' hΓ₃
    have hγ₁Γ : γ₁ ∉ Γ.live := fun hm' => hγ₁ (by
      simp only [Finset.mem_union]
      exact .inl (.inl (LftCtx.live_sub_lifetimes _ _ hm')))
    exact SubtypeM.fnptr_substDead_swap
      (SubtypeM.fnPtr_replaced hv₀ hv₁ hlen hfr hC' hδ hιlen hιlive hC hsat hargs hret ∅
        .fnptr) hγ₁Γ hγ Α'
  case symbolicElim =>
    intros
    rename_i _ _ hne hm _ _ _
    exact absurd hm hne
  case symbolicSubtype =>
    intros
    rename_i _ _ hne _ _ hm _ _ _
    exact absurd hm hne
  case ifThenElse =>
    intros
    rename_i h₀ h₁ _ _ ih₀ ih₁ hm γ hγ Α'
    subst h₀ h₁
    simp only [Value.mapOptLifetimes]
    exact .ifThenElse rfl rfl (ih₀ hm γ hγ Α') (ih₁ hm γ hγ Α')
  case sharedShrLoanLeft =>
    intros
    rename_i hms _ _ _ _ hm _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedBot =>
    intros
    rename_i hms _ _ _ hm _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
    intros
    rename_i hms _ _ _ _ hm _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedResLoan =>
    intros
    rename_i hms _ _ _ _ _ _ _ _ _ hm _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
    intros
    rename_i hms _ _ _ _ _ hm _ _ _
    exact absurd (hms.symm.trans hm) (by decide)
  case covariant =>
    intros
    rename_i _ ih hm γ hγ
    exact .covariant (ih hm γ hγ ∅)
  case contravariant =>
    intros
    rename_i _ ih hm γ hγ
    exact .contravariant (ih hm γ hγ ∅)
  case invariant =>
    intros
    rename_i _ _ ih₀ ih₁ hm γ hγ
    exact .invariant (ih₀ hm γ hγ ∅) (ih₁ hm γ hγ ∅)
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

/-- **R-stability** of a comparison in the `fnptr` mode (`subtypeBlock_fnptr_replaceDead`). -/
theorem SubtypeM.fnptr_replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {τ τ' : Value} (h : SubtypeM D Δ Γ Α .fnptr τ τ') {γ : Lifetime}
    (hγ : γ ∉ Γ.live) (Α' : LftSet) :
    SubtypeM D Δ (Γ.freshBelow γ) Α' .fnptr (τ.mapOptLifetimes (Γ.substDead γ))
      (τ'.mapOptLifetimes (Γ.substDead γ)) :=
  subtypeBlock_fnptr_replaceDead hD h rfl γ hγ Α'

/-- **R-stability** of a variance-indexed comparison in the `fnptr` mode. -/
theorem SubtypeMV.fnptr_replaceDead {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {p : Variance} {τ τ' : Value} (h : SubtypeMV D Δ Γ .fnptr p τ τ')
    {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    SubtypeMV D Δ (Γ.freshBelow γ) .fnptr p (τ.mapOptLifetimes (Γ.substDead γ))
      (τ'.mapOptLifetimes (Γ.substDead γ)) := by
  cases h with
  | covariant h₀ => exact .covariant (h₀.fnptr_replaceDead hD hγ ∅)
  | contravariant h₀ => exact .contravariant (h₀.fnptr_replaceDead hD hγ ∅)
  | invariant h₀ h₁ =>
      exact .invariant (h₀.fnptr_replaceDead hD hγ ∅) (h₁.fnptr_replaceDead hD hγ ∅)

end BorrowCheck.BC
