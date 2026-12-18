/-
  BorrowCheck.BC.Proofs.HR.CallPtrInst — instantiating a function-pointer
  subtyping at the lifetimes of a call.

  `Eval-CallPtr` calls a function pointer at live lifetimes `α⃗` satisfying its
  constraints. When the pointer type is a shared supertype of the signature of a
  function `f`, the call is a call of `f` in `Γ.freshBelow γ` (`γ` fresh): F-open
  (`SharedSubtype.fnPtr_open_at`) gives the premises of one function-pointer step at
  a fresh `γ₂` and fresh opening lifetimes `β⃗₂`, which are collapsed
  (`SharedSubtype.collapse`) along `{β⃗₂ ↦ α⃗, γ₂ ↦ γ}` into `Γ.freshBelow γ`
  (`LftMorph.extend_inst`). The collapsed components are the `replace_dead`
  instances of the visible components and the instantiated signature of `f`.
-/
module

public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.HR.LayoutMapAgree
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.OpenMap
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.AllValidLive
public import BorrowCheck.BC.Proofs.AnnotationEquivalence
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- All its lifetimes live in `Γ` (the conditions of `Eval-CallPtr` on the output type),
    and well formed. -/
abbrev CallWF (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (x : Ty) : Prop :=
  x.LiveLifetimes Γ ∧ x.WellFormed D Δ

/-! ### `replace_dead` below a fresh lifetime -/

/-- Replacing the dead lifetimes of `Γ.freshBelow γ` by `γ` is replacing those of `Γ`:
    the only lifetime live in the former and dead in the latter is `γ` itself. -/
theorem LftCtx.substDead_freshBelow_eq {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    (Γ.freshBelow γ).replaceDead γ = Γ.replaceDead γ := by
  funext a
  rcases a with _ | x
  · rw [LftCtx.substDead_of_dead (.emptyDead rfl), LftCtx.substDead_of_dead (.emptyDead rfl)]
  · by_cases hx : x = γ
    · subst hx
      rw [LftCtx.substDead_of_dead (.dead rfl hγ), LftCtx.substDead_of_not_dead]
      rw [LftDead.some_iff, not_not]
      exact Finset.mem_insert_self _ _
    · have hiff : LftDead (Γ.freshBelow γ) (some x) ↔ LftDead Γ (some x) := by
        simp only [LftDead.some_iff, LftLive, LftCtx.freshBelow, Finset.mem_insert, hx,
          false_or]
      by_cases hd : LftDead Γ (some x)
      · rw [LftCtx.substDead_of_dead hd, LftCtx.substDead_of_dead (hiff.mpr hd)]
      · rw [LftCtx.substDead_of_not_dead hd, LftCtx.substDead_of_not_dead (mt hiff.mp hd)]

open Classical in
/-- `g ↦ ∅`, the identity elsewhere. Proof-only. -/
noncomputable def Lifetime.dropOne (g : Lifetime) (a : Option Lifetime) : Option Lifetime :=
  if a = some g then none else a

/-- **Forgetting a fresh lifetime below the live ones.** Sending `g` to `∅` maps
    `Ξ.freshBelow g` into `Ξ`. -/
theorem LftMorph.freshBelow_drop {Ξ : LftCtx} {g : Lifetime} (hg : g ∉ Ξ.lifetimes) :
    LftMorph (Lifetime.dropOne g) (Ξ.freshBelow g) Ξ := by
  have hgl : g ∉ Ξ.live := fun hl => hg (by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl)
  have hne : ∀ x, x ≠ g → Lifetime.dropOne g (some x) = some x := by
    intro x hx
    simp [Lifetime.dropOne, hx]
  refine ⟨fun k hk => ?_, fun x hx => ?_, by simp [Lifetime.dropOne], ?_⟩
  · rcases Finset.mem_union.mp hk with hk | hk
    · have hv := Ξ.liveValid k hk
      rw [hne _ (fun he => hgl (he ▸ hv.1)), hne _ (fun he => hgl (he ▸ hv.2))]
      exact .assum hk
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
      simp only [Lifetime.dropOne, ite_true]
      exact .deadLe (.emptyDead rfl)
  · have hxg : x ≠ g := fun he => hx (he ▸ Finset.mem_insert_self _ _)
    rw [hne _ hxg]
    exact .dead rfl (fun hl => hx (Finset.mem_insert_of_mem hl))
  · refine ⟨{g}, fun x hx => ⟨hne _ (by simpa using hx), fun a ha => ?_⟩⟩
    by_cases hag : a = some g
    · simp [Lifetime.dropOne, hag] at ha
    · simpa [Lifetime.dropOne, hag] using ha

/-! ### The collapsed components -/

/-- Opening commutes with an arbitrary map of the free lifetimes of constraints. -/
theorem LftVarConstraint.mapFree_openLft_map (g : Option Lifetime → Option Lifetime) (k : Nat)
    (a : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.mapFree g (LftVarConstraint.open a k C) =
      LftVarConstraint.open (a.map g) k (LftVarConstraint.mapFree g C) := by
  simp only [LftVarConstraint.mapFree, LftVarConstraint.open, List.map_map,
    Function.comp_def, LftVar.mapFree_openLft]

/-- **The collapse of an opened, replaced component.** Mapping by `σ` the opening at
    `β⃗` of the image of `X` under `sd` is the opening at `σ(β⃗)` of the image of `X` under
    `σ ∘ sd`. -/
theorem Ty.substLifetimes_openBody_mapOpt {σ : Lifetime → Lifetime}
    {sd RD : Option Lifetime → Option Lifetime} (hσ : ∀ a, Option.map σ (sd a) = RD a)
    {βs αs : List Lifetime} (hβ : βs.map σ = αs) (X : Ty) :
    ((X.mapOptLifetimes sd).open (βs.map some)).substLifetimes σ =
      (X.mapOptLifetimes RD).open (αs.map some) := by
  rw [Ty.substLifetimes_eq_mapOpt, Ty.mapOptLifetimes_openLft,
    Ty.mapOptLifetimes_comp]
  have hl : (βs.map some).map (Option.map σ) = αs.map some := by
    rw [← hβ]; simp
  rw [hl]
  exact congrArg (fun g => (X.mapOptLifetimes g).open (αs.map some) 0) (funext hσ)

/-- `Ty.substLifetimes_openBody_mapOpt` for the opened constraints. -/
theorem LftVarConstraint.openFree_mapFree_collapse {σ : Lifetime → Lifetime}
    {sd RD : Option Lifetime → Option Lifetime} (hσ : ∀ a, Option.map σ (sd a) = RD a)
    {βs αs : List Lifetime} (hβ : βs.map σ = αs) (C : List LftVarConstraint) :
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree sd C)).map
        (LftMorph.optMap (Option.map σ)) =
      LftVarConstraint.openFree (αs.map some) (LftVarConstraint.mapFree RD C) := by
  have hl : (βs.map some).map (Option.map σ) = αs.map some := by
    rw [← hβ]; simp
  have hc : LftVarConstraint.mapFree (Option.map σ) (LftVarConstraint.mapFree sd C) =
      LftVarConstraint.mapFree RD C := by
    rw [LftVarConstraint.mapFree_comp]
    exact congrArg (fun g => LftVarConstraint.mapFree g C) (funext hσ)
  rw [LftVarConstraint.openFree, LftVarConstraint.openFree, ← hl, ← hc, ← LftVarConstraint.mapFree_openLft_map,
    List.map_map]
  conv_rhs => rw [LftVarConstraint.mapFree, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, LftVarConstraint.toFree, LftMorph.optMap,
    LftMorph.toFree_mapFree (g := Option.map σ) rfl]

/-- On constraints whose opening is closed, opening at lifetimes fixed by `g` commutes
    with mapping the free lifetimes by `g` (also when `g` does not fix `∅`). -/
theorem LftVarConstraint.openFree_mapFree_of_closed {g : Option Lifetime → Option Lifetime}
    {βs : List Lifetime} (hβ : (βs.map some).map g = βs.map some) {C : List LftVarConstraint}
    (hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C)) :
    LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g C) =
      (LftVarConstraint.openFree (βs.map some) C).map (LftMorph.optMap g) := by
  have hv : ∀ v : Option LftVar, LftVar.ClosedIn [] v →
      LftVar.toFree? (LftVar.mapFree g v) = g (LftVar.toFree? v) := by
    rintro (_ | (a | ⟨d, i⟩)) hv
    · simp only [LftVar.mapFree, LftVar.toFree?]
      rcases g none with _ | b
      · rfl
      · rfl
    · simp only [LftVar.mapFree, LftVar.toFree?]
      rcases g (some a) with _ | b
      · rfl
      · rfl
    · simp [LftVar.ClosedIn] at hv
  rw [LftVarConstraint.openFree, LftVarConstraint.openFree,
    ← LftVarConstraint.mapFree_openBody g hβ, LftVarConstraint.mapFree, List.map_map,
    List.map_map]
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_apply, LftVarConstraint.toFree, LftMorph.optMap,
    hv _ (hcl c hc).1, hv _ (hcl c hc).2]

/-- `{β⃗ ↦ α⃗}` after `g`, which fixes `β⃗`: the instantiation of the signature binders
    `β⃗` at `α⃗` composed with the map `g` of the other lifetimes. Proof-only. -/
noncomputable def Lifetime.instMap (βs αs : List Lifetime) (g : Option Lifetime → Option Lifetime)
    (a : Option Lifetime) : Option Lifetime :=
  (Lifetime.fixOn βs g a).map (Lifetime.instList βs αs)

theorem Lifetime.instMap_of_not_mem {βs αs : List Lifetime} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a y, g a = some y → y ∉ βs) {a : Option Lifetime} (ha : ∀ x ∈ βs, a ≠ some x) :
    Lifetime.instMap βs αs g a = g a := by
  have hfix : Lifetime.fixOn βs g a = g a := by
    rcases a with _ | x
    · rfl
    · exact Lifetime.fixOn_of_not_mem g (fun hx => ha x hx rfl)
  rw [Lifetime.instMap, hfix]
  rcases hy : g a with _ | y
  · rfl
  · simp [Lifetime.instList_of_not_mem (hg a y hy)]

theorem Lifetime.instMap_map {βs αs : List Lifetime} (hnd : βs.Nodup)
    (hlen : βs.length = αs.length) (g : Option Lifetime → Option Lifetime) :
    (βs.map some).map (Lifetime.instMap βs αs g) = αs.map some := by
  conv_rhs => rw [← Lifetime.instList_map hnd hlen, List.map_map]
  rw [List.map_map]
  refine List.map_congr_left fun β hβ => ?_
  simp [Lifetime.instMap, Lifetime.fixOn, hβ]

/-- **The signature side of the collapse.** Mapping by `g` the opening at `α⃗` of a
    component closed at the signature binders `β⃗` is mapping the component by
    `{β⃗ ↦ α⃗}` after `g`. -/
theorem Ty.mapOpt_openBody_closeBody {βs αs : List Lifetime} (hnd : βs.Nodup)
    (hlen : βs.length = αs.length) {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a y, g a = some y → y ∉ βs) (hgα : (αs.map some).map g = αs.map some)
    {Y : Ty} (hY : Y.Closed) :
    ((Y.close βs).open (αs.map some)).mapOptLifetimes g =
      Y.mapOptLifetimes (Lifetime.instMap βs αs g) := by
  conv_rhs => rw [← Ty.openBody_closeBody βs hY]
  rw [Ty.mapOptLifetimes_openLft,
    Ty.mapOptLifetimes_openLft, Lifetime.instMap_map hnd hlen, hgα]
  congr 1
  refine (Ty.mapOptLifetimes_congr (Lifetime.instMap_of_not_mem hg (fun _ _ h => by cases h))
    _ fun x hx => Lifetime.instMap_of_not_mem hg (fun β hβ he => ?_)).symm
  cases he
  exact Ty.not_mem_fullLifetimes_closeLft hβ Y 0 hx

/-- The signature side of the collapse on the constraints: the instantiated constraints
    closed at the signature binders `β⃗`, mapped by `g` and opened at `α⃗`, are the
    constraints mapped by `{β⃗ ↦ α⃗}` after `g`. -/
theorem LftOptConstraint.openFree_mapFree_closeBody {βs αs : List Lifetime} (hnd : βs.Nodup)
    (hlen : βs.length = αs.length) {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a y, g a = some y → y ∉ βs) (E : List LftOptConstraint) :
    LftVarConstraint.openFree (αs.map some)
        (LftVarConstraint.mapFree g (LftOptConstraint.close βs E)) =
      E.map (LftMorph.optMap (Lifetime.instMap βs αs g)) := by
  have hend : ∀ e : Option Lifetime,
      LftVar.toFree? ((LftVar.mapFree g ((LftVar.ofOpt e).map (LftVar.close βs 0))).bind
        (LftVar.open (αs.map some) 0)) = Lifetime.instMap βs αs g e := by
    intro e
    rcases e with _ | x
    · rw [Lifetime.instMap_of_not_mem hg (fun _ _ h => by cases h)]
      simp only [LftVar.ofOpt, Option.map_none, LftVar.mapFree]
      rcases g none with _ | y
      · rfl
      · rfl
    · by_cases hx : x ∈ βs
      · obtain ⟨i, hidx⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hx)
        obtain ⟨hiβ, hxi, -⟩ := List.idxOf?_eq_some_iff.mp hidx
        have hi : i < αs.length := hlen ▸ hiβ
        have hix : βs.idxOf x = i := by rw [← hxi]; exact hnd.idxOf_getElem i hiβ
        simp only [LftVar.ofOpt, Option.map_some, LftVar.close, hidx, LftVar.mapFree,
          Option.bind_some, LftVar.open, ite_true, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, LftVar.toFree?, Lifetime.instMap,
          Lifetime.fixOn, hx, Lifetime.instList, hix, Option.getD_some]
      · rw [Lifetime.instMap_of_not_mem hg (fun β hβ he => hx (by cases he; exact hβ))]
        have hidx : βs.idxOf? x = none := List.idxOf?_eq_none_iff.mpr hx
        simp only [LftVar.ofOpt, Option.map_some, LftVar.close, hidx, LftVar.mapFree]
        rcases g (some x) with _ | y
        · rfl
        · rfl
  rw [LftVarConstraint.openFree, LftOptConstraint.close, LftVarConstraint.mapFree, LftVarConstraint.close,
    LftVarConstraint.open]
  simp only [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, LftVarConstraint.toFree, LftOptConstraint.toVar,
    LftMorph.optMap, hend]

/-- Mapping the lifetimes of an instantiated signature type of a well-formed function is
    instantiating it at the mapped arguments, up to the lifetimes of the layout annotations:
    `FunDecl.WellFormed` only binds the lifetimes of the signature outside them, and
    instantiating sends an unbound annotation lifetime to `∅`, which the map `g` may then
    rewrite. -/
theorem FunDecl.substDecl_mapOpt_erase {D : DeclCtx} {f_d : FunDecl} (hwf : f_d.WellFormed D)
    {τ : Ty} (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) {κs : List (Option Lifetime)}
    (hκ : κs.length = f_d.lifetimes.length) (τs : List Ty)
    (g : Option Lifetime → Option Lifetime) :
    ((τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).mapOptLifetimes g).eraseLayout =
      (τ.substDecl f_d.binders ((κs.map g).map LftVar.ofOpt)
        (τs.map (Ty.mapOptLifetimes g))).eraseLayout ∧
    ((τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).mapOptLifetimes g).eraseAllLfts =
      (τ.substDecl f_d.binders ((κs.map g).map LftVar.ofOpt)
        (τs.map (Ty.mapOptLifetimes g))).eraseAllLfts := by
  obtain ⟨-, -, -, -, hsig, -, -, -, -, -, -, -, -, -, -, hne, -⟩ := hwf
  refine ⟨?_, ?_⟩
  · have hS : τ.eraseLayout.fullLifetimes ⊆ f_d.binders.boundLifetimes := fun x hx => by
      have := (hsig τ hτ).1 (Ty.fullLifetimes_eraseLayout τ x hx)
      simpa [TypeDecl.boundLifetimes, FunDecl.binders, List.map_map, Function.comp_def]
        using this
    have heq := Ty.substDecl_mapOpt (T_d := f_d.binders) (T₁ := f_d.binders) g τ.eraseLayout
      (Ty.noEmptyLifetime_eraseLayout τ (hne τ hτ)) hS
      (αs := κs.map LftVar.ofOpt) (αs₁ := (κs.map g).map LftVar.ofOpt) (τs := τs)
      (τs₁ := τs.map (Ty.mapOptLifetimes g)) (fun x hx => ?_) (fun a => ?_)
    · rw [Ty.eraseLayout_mapOptLifetimes, ← Ty.eraseLayout_substDecl_eraseLayout,
        ← Ty.eraseLayout_mapOptLifetimes, heq, Ty.eraseLayout_substDecl_eraseLayout]
    · rw [TypeDecl.lftArg_map_of_bound (LftVar.mapFree g)
        (by simpa [FunDecl.binders] using hκ) hx]
      congr 1
      simp [List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]
    · rw [TypeDecl.tyArg_map_ext]
      cases f_d.binders.tyArg τs a with
      | none => simp [Ty.mapOptLifetimes]
      | some v => simp
  · rw [Ty.eraseAllLfts_mapOptLifetimes]
    refine Ty.eraseAllLfts_substDecl_congr _ τ _ _ _ _ ?_
    simp only [List.map_map, Function.comp_def, Ty.eraseAllLfts_mapOptLifetimes]

/-! ### Components of well-formed function pointers -/

/-- Opening the constraints of a function pointer at any lifetimes of the right number,
    after mapping their free lifetimes, keeps them closed. -/
theorem LftVarConstraint.closed_openBody_mapFree {bs bs' : List Lifetime}
    (hlen : bs'.length = bs.length) (g : Option Lifetime → Option Lifetime)
    {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.open (bs.map some) 0 C)) :
    LftVarConstraint.Closed (LftVarConstraint.open (bs'.map some) 0
      (LftVarConstraint.mapFree g C)) := by
  have h₁ := (LftVarConstraint.closed_mapFree_iff g _).mpr h
  rw [LftVarConstraint.mapFree_openLft_map] at h₁
  exact (LftVarConstraint.closed_openLft_congr (by simp [hlen]) _).mp h₁

/-- The components of a well-formed function pointer, opened at lifetimes of the right
    number and mapped, are well formed. -/
theorem Ty.WellFormed.fnPtr_components {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (hw : (Ty.fnPtr n C τs τ).WellFormed D Δ) {αs : List Lifetime} (hαlen : αs.length = n)
    (g : Option Lifetime → Option Lifetime) :
    (∀ k (hk : k < τs.length),
      ((τs[k].open (αs.map some)).mapOptLifetimes g).WellFormed D Δ) ∧
      ((τ.open (αs.map some)).mapOptLifetimes g).WellFormed D Δ := by
  obtain ⟨-, hwτs, hwτ⟩ := hw.fnPtr_at hD hαlen
  exact ⟨fun k hk => Ty.wellFormed_mapOptLifetimes hD g (hwτs _ (List.getElem_mem hk)),
    Ty.wellFormed_mapOptLifetimes hD g hwτ⟩

/-- A type with all its lifetimes live in `Γ` is layout equivalent to (hence a subtype and
    a supertype of) its `replace_dead` instance in `Γ.freshBelow γ`. -/
theorem Ty.subtype_replaceDead_of_allLive {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {τ : Ty} (hw : τ.WellFormed D Δ)
    (hl : τ.LiveLifetimes Γ) (Ξ : LftCtx) (Α : LftSet) :
    Subtype D Δ Ξ Α τ (τ.mapOptLifetimes ((Γ.freshBelow γ).replaceDead γ)) ∧
      Subtype D Δ Ξ Α (τ.mapOptLifetimes ((Γ.freshBelow γ).replaceDead γ)) τ := by
  have hagree : ∀ x ∈ τ.lifetimes,
      (fun a => a) (some x) = (Γ.freshBelow γ).replaceDead γ (some x) := by
    intro x hx
    have hxl := Ty.lifetimes_allLive (Ty.LiveLifetimes.allValid τ hl) x hx
    rw [LftCtx.substDead_of_not_dead]
    rw [LftDead.some_iff, not_not]
    exact Finset.mem_insert_of_mem hxl
  have he := Ty.layoutEquivalent_mapOptLifetimes_agree hD τ (fun a => a)
    ((Γ.freshBelow γ).replaceDead γ) Γ hw.toL hw.closed hagree (Or.inr hl)
  rw [Ty.mapOptLifetimes_id'] at he
  exact he.subtype hD Δ Ξ Α hw (Ty.wellFormed_mapOptLifetimes hD _ hw)

/-- `Ty.subtype_replaceDead_of_allLive`, in every subtyping mode. -/
theorem Ty.subtypeM_replaceDead_of_allLive {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {τ : Ty} (hw : τ.WellFormed D Δ)
    (hl : τ.LiveLifetimes Γ) (m : SubtypeMode) (Ξ : LftCtx) (Α : LftSet) :
    SubtypeM D Δ Ξ Α m (τ.mapOptLifetimes ((Γ.freshBelow γ).replaceDead γ)) τ := by
  have hagree : ∀ x ∈ τ.lifetimes,
      (fun a => a) (some x) = (Γ.freshBelow γ).replaceDead γ (some x) := by
    intro x hx
    have hxl := Ty.lifetimes_allLive (Ty.LiveLifetimes.allValid τ hl) x hx
    rw [LftCtx.substDead_of_not_dead]
    rw [LftDead.some_iff, not_not]
    exact Finset.mem_insert_of_mem hxl
  have he := Ty.layoutEquivalent_mapOptLifetimes_agree hD τ (fun a => a)
    ((Γ.freshBelow γ).replaceDead γ) Γ hw.toL hw.closed hagree (Or.inr hl)
  rw [Ty.mapOptLifetimes_id'] at he
  have hw' := Ty.wellFormed_mapOptLifetimes hD ((Γ.freshBelow γ).replaceDead γ) hw
  exact (he.subtypeRecCS hD m Δ Ξ Α hw.closed hw'.closed hw.toL hw'.toL).2

/-- **F-open, both cases.** A shared subtyping between two function pointers, the target
    well formed, gives the opened premises of a function-pointer step at every fresh `γ₂`
    and opening lifetimes `β⃗₂`, and some fresh `δ`: when it is reflexive, they hold by
    reflexivity (at `ι⃗ := β⃗₂`). -/
theorem SharedSubtype.fnPremAt_of {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Ty}
    {τ τ' : Ty} (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ'))
    (hw' : (Ty.fnPtr n' C' τs' τ').WellFormed D Δ) {γ₂ : Lifetime}
    (hγ₂ : γ₂ ∉ Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
      (Ty.fnPtr n' C' τs' τ').fullLifetimes) {βs₂ : List Lifetime}
    (hβ₂ : Fresh n' βs₂ ((Γ.freshBelow γ₂).lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
      (Ty.fnPtr n' C' τs' τ').fullLifetimes)) :
    ∃ δ, δ ∉ ((Γ.freshBelow γ₂).extend βs₂ (LftVarConstraint.openFree (βs₂.map some)
        (LftVarConstraint.mapFree (Γ.replaceDead γ₂) C'))).lifetimes ∪
        (Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n' C' τs' τ').fullLifetimes ∧
      FnPremAt (ModeR D Δ .fnptr) (Γ.freshBelow γ₂) n βs₂ δ
        (LftVarConstraint.mapFree (Γ.replaceDead γ₂) C)
        (τs.map (Ty.mapOptLifetimes (Γ.replaceDead γ₂))) (τ.mapOptLifetimes (Γ.replaceDead γ₂))
        (LftVarConstraint.mapFree (Γ.replaceDead γ₂) C')
        (τs'.map (Ty.mapOptLifetimes (Γ.replaceDead γ₂)))
        (τ'.mapOptLifetimes (Γ.replaceDead γ₂)) := by
  rcases SharedSubtype.fnPtr_open_at h with heq | hall
  · simp only [Ty.fnPtr.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs₂.map some) 0
        (LftVarConstraint.mapFree (Γ.replaceDead γ₂) C)) := by
      obtain ⟨βs, hlen, hC, -⟩ := Ty.WellFormed.fnPtr_iff.mp hw'
      exact LftVarConstraint.closed_openBody_mapFree (hβ₂.1.trans hlen.symm) _ hC
    obtain ⟨δ, hδ, hlive, hsat, hargs, hret⟩ := fnPtr_same_setup (R := ModeR D Δ .fnptr)
      (τ_fn := Ty.fnPtr n C τs τ) (τ'_fn := Ty.fnPtr n C τs τ)
      (τs := τs.map (Ty.mapOptLifetimes (Γ.replaceDead γ₂)))
      (τ := τ.mapOptLifetimes (Γ.replaceDead γ₂))
      (fun h hδ ha hb => SubtypeM.weaken_freshBelow h hδ ha hb)
      (by simp only [Ty.replaceDead, Ty.mapOptLifetimes]) rfl hβ₂ hcl
      (LftCtx.extend_satisfiesList_self _ _ _) (fun _ _ => .refl) (.refl)
    exact ⟨δ, hδ, rfl, hcl, βs₂, by simpa using hβ₂.1, hlive, hcl, hsat, hargs, hret⟩
  · obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ₂).extend βs₂
      (LftVarConstraint.openFree (βs₂.map some)
        (LftVarConstraint.mapFree (Γ.replaceDead γ₂) C'))).lifetimes ∪
        (Ty.fnPtr n C τs τ).fullLifetimes ∪ (Ty.fnPtr n' C' τs' τ').fullLifetimes)
    exact ⟨δ, hδ, hall γ₂ hγ₂ βs₂ hβ₂ δ hδ⟩

/-! ### The collapse at the lifetimes of a call -/

/-- **A call through a function pointer above a signature is a call of the function.**
    Let the function-pointer type `fn<n>(τ⃗) → τ_out where C` be a shared supertype, in
    `Γ_0 = Γ.freshBelow γ`, of the signature of `f` at the arguments `κ^?⃗`, `τ⃗_v`, the
    binders `β⃗`, and let it be called at live lifetimes `α⃗` of `Γ` satisfying `open(α⃗, C)`,
    the opened components `τ'_k`, `τ'_out` having all their lifetimes live. Then, in `Γ_0`,
    with `lγ = κ^?⃗` instantiated by `{β⃗ ↦ α⃗}` after `replace_dead(Γ_0, γ, ·)` and
    `τs_i = replace_dead(Γ_0, γ, τ⃗_v)`: the constraints of `f` hold at `lγ`, each `τ'_k` is a
    subtype of the instantiated input and the instantiated output a subtype of `τ'_out`, in
    the regular mode and, before the weakening, in the `fnptr` mode of the pin. -/
theorem FunDecl.callPtr_collapse {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {βs : List Lifetime} {κs : List (Option Lifetime)} {τs_v : List Ty} {n₀ : Nat}
    (hβ : Fresh n₀ βs ((Γ.freshBelow γ).lifetimes ∪ Tys.fullLifetimes τs_v))
    (hκ : κs.length = f_d.lifetimes.length) (hτlen : τs_v.length = f_d.typeVars.length)
    (hwτs : ∀ τ ∈ τs_v, τ.WellFormed D Δ)
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ_out : Ty}
    (hpin : SharedSubtype D Δ (Γ.freshBelow γ) (f_d.sig βs κs τs_v) (.fnPtr n C τs τ_out))
    (hwV : (Ty.fnPtr n C τs τ_out).WellFormed D Δ)
    {αs : List Lifetime} (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.open (αs.map some) 0 C))
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.open (αs.map some)).LiveLifetimes Γ)
    (hliveout : (τ_out.open (αs.map some)).LiveLifetimes Γ) :
    ∃ lγ : List Lifetime, lγ.length = f_d.lifetimes.length ∧
      (∀ α ∈ lγ, LftLive (Γ.freshBelow γ) α) ∧
      f_d.inputs.length = τs.length ∧
      (∀ c ∈ f_d.lifetimeConstraints, LftLe (Γ.freshBelow γ)
        (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) ∧
      (∀ k (hk : k < τs.length) x τ_k, f_d.inputs[k]? = some (x, τ_k) →
        Subtype D Δ (Γ.freshBelow γ) ∅ (τs[k].open (αs.map some))
          (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead (Γ.freshBelow γ) γ)) τ_k)) ∧
      (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead (Γ.freshBelow γ) γ))
        f_d.output).WellFormed D Δ ∧
      Subtype D Δ (Γ.freshBelow γ) ∅
        (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead (Γ.freshBelow γ) γ))
          f_d.output)
        (τ_out.open (αs.map some)) ∧
      SubtypeM D Δ (Γ.freshBelow γ) ∅ .fnptr
        (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead (Γ.freshBelow γ) γ))
          f_d.output)
        (τ_out.open (αs.map some)) := by
  set Γ₀ := Γ.freshBelow γ with hΓ₀
  set RD := Γ₀.replaceDead γ with hRD
  have hwf := hD.funDecl hf
  -- `replace_dead(Γ_0, γ, ·)`
  have hRDΓ : Γ.replaceDead γ = RD := (LftCtx.substDead_freshBelow_eq hγ).symm
  have hRDlive : ∀ a y, RD a = some y → y ∈ Γ₀.live := by
    intro a y hy
    obtain ⟨l, hl, hlive⟩ := Γ.substDead_live_freshBelow γ a
    rw [hRDΓ, hy] at hl
    cases hl
    exact hlive
  have hΓ₀lt : ∀ y ∈ Γ₀.live, y ∈ Γ₀.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl hy
  have hβnd : βs.Nodup := hβ.2.1
  have hRDβ : ∀ a y, RD a = some y → y ∉ βs := fun a y hy hyβ =>
    hβ.not_mem hyβ (Finset.mem_union_left _ (hΓ₀lt y (hRDlive a y hy)))
  have hαΓ₀ : ∀ α ∈ αs, α ∈ Γ₀.live := fun α hα => Finset.mem_insert_of_mem (hαlive α hα)
  have hRDfix : ∀ y ∈ Γ₀.live, RD (some y) = some y := fun y hy =>
    LftCtx.substDead_of_not_dead (by rw [LftDead.some_iff, not_not]; exact hy)
  have hRDα : (αs.map some).map RD = αs.map some := by
    simp only [List.map_map]
    exact List.map_congr_left fun α hα => hRDfix α (hαΓ₀ α hα)
  -- the signature, as a function-pointer type
  set ins := f_d.inputs.map (fun p =>
    (p.2.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).close βs) with hins
  set out := (f_d.output.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).close βs
    with hout
  set Csig := LftOptConstraint.close βs (f_d.instConstraintsOld κs) with hCsig
  have hsigeq : f_d.sig βs κs τs_v = .fnPtr βs.length Csig ins out := by rw [FunDecl.sig_eq]
  have hwsig := FunDecl.sig_wellFormed hD hf βs κs hτlen hwτs
  rw [hsigeq] at hpin hwsig
  -- F-open at fresh `γ₂`, `β⃗₂`
  set V := Ty.fnPtr n C τs τ_out with hV
  set sig := Ty.fnPtr βs.length Csig ins out with hsig
  obtain ⟨γ₂, hγ₂⟩ := Lifetime.exists_fresh
    (Γ₀.lifetimes ∪ sig.fullLifetimes ∪ V.fullLifetimes ∪ αs.toFinset)
  obtain ⟨βs₂, hβs₂⟩ := Fresh.exists
    ((Γ₀.freshBelow γ₂).lifetimes ∪ sig.fullLifetimes ∪ V.fullLifetimes ∪ αs.toFinset) n
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂
  obtain ⟨⟨⟨hγ₂Γ₀, hγ₂sig⟩, hγ₂V⟩, hγ₂α⟩ := hγ₂
  obtain ⟨δ₂, hδ₂, hlen, hcl', ιs, hιlen, hιlive, -, hsatsig, hargs, hret⟩ :=
    SharedSubtype.fnPremAt_of hpin hwV
    (γ₂ := γ₂) (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ₂Γ₀, hγ₂sig⟩, hγ₂V⟩)
    (βs₂ := βs₂) (hβs₂.mono (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto))
  -- the collapse `σ = {β⃗₂ ↦ α⃗, γ₂ ↦ γ}`
  have hβ₂lt : ∀ b ∈ βs₂, b ∉ Γ₀.lifetimes ∧ b ≠ γ₂ ∧ b ∉ αs := by
    intro b hb
    have hb' := hβs₂.not_mem hb
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hb'
    obtain ⟨⟨⟨hbΓ, -⟩, -⟩, hbα⟩ := hb'
    exact ⟨fun h => hbΓ (LftCtx.lifetimes_subset_freshBelow Γ₀ γ₂ h),
      fun h => hbΓ (h ▸ LftCtx.mem_lifetimes_freshBelow Γ₀ γ₂), hbα⟩
  set sd₂ := Γ₀.replaceDead γ₂ with hsd₂
  set σ : Lifetime → Lifetime := fun x => if x = γ₂ then γ else Lifetime.instList βs₂ αs x
    with hσ
  have hσfix : ∀ y ∈ Γ₀.live, σ y = y := by
    intro y hy
    have hyγ₂ : y ≠ γ₂ := fun h => hγ₂Γ₀ (h ▸ hΓ₀lt y hy)
    have hyβ : y ∉ βs₂ := fun h => (hβ₂lt y h).1 (hΓ₀lt y hy)
    simp only [σ, hyγ₂, ite_false, Lifetime.instList_of_not_mem hyβ]
  have hσsd : ∀ a, Option.map σ (sd₂ a) = RD a := by
    intro a
    show Option.map σ (Γ₀.replaceDead γ₂ a) = Γ₀.replaceDead γ a
    by_cases hd : LftDead Γ₀ a
    · rw [LftCtx.substDead_of_dead hd, LftCtx.substDead_of_dead hd]
      simp [σ]
    · rw [LftCtx.substDead_of_not_dead hd, LftCtx.substDead_of_not_dead hd]
      rcases a with _ | y
      · exact absurd (.emptyDead rfl) hd
      · rw [LftDead.some_iff, not_not] at hd
        simp only [Option.map_some, hσfix y hd]
  have hσβ : βs₂.map σ = αs := by
    rw [← Lifetime.instList_map hβs₂.2.1 (hβs₂.1.trans hαlen.symm)]
    exact List.map_congr_left fun b hb => by simp [σ, (hβ₂lt b hb).2.1]
  set Γext := (Γ₀.freshBelow γ₂).extend βs₂
    (LftVarConstraint.openFree (βs₂.map some) (LftVarConstraint.mapFree sd₂ C)) with hΓext
  have hmorph : LftMorph (Option.map σ) Γext Γ₀ := by
    refine LftMorph.extend_inst (fun k hk => ?_) (fun x hx hxβ => ?_) rfl ?_ ?_
    · rcases Finset.mem_union.mp hk with hk | hk
      · have hv := Γ₀.liveValid k hk
        simp only [Option.map_some, hσfix _ hv.1, hσfix _ hv.2]
        exact .assum hk
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
        simp only [Option.map_some, hσfix l hl, σ, ite_true]
        exact LftCtx.freshBelow_le_live Γ γ hl
    · have hxγ₂ : x ≠ γ₂ := fun h => hx (h ▸ Finset.mem_insert_self _ _)
      have hxΓ₀ : x ∉ Γ₀.live := fun h => hx (Finset.mem_insert_of_mem h)
      simp only [Option.map_some, σ, hxγ₂, ite_false, Lifetime.instList_of_not_mem hxβ]
      exact .dead rfl hxΓ₀
    · refine ⟨insert γ₂ (insert γ (βs₂.toFinset ∪ αs.toFinset)), fun x hx => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or] at hx
      obtain ⟨hxγ₂, hxγ, hxβ, hxα⟩ := hx
      have hσx : σ x = x := by simp [σ, hxγ₂, Lifetime.instList_of_not_mem hxβ]
      refine ⟨by simp [hσx], fun a ha => ?_⟩
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hyγ₂ : y = γ₂
        · simp only [σ, hyγ₂, ite_true] at ha
          exact absurd ha.symm hxγ
        · by_cases hyβ : y ∈ βs₂
          · simp only [σ, hyγ₂, ite_false] at ha
            exact absurd (ha ▸ Lifetime.instList_mem (hβs₂.1.trans hαlen.symm) hyβ) hxα
          · simp only [σ, hyγ₂, ite_false, Lifetime.instList_of_not_mem hyβ] at ha
            rw [ha]
    · rw [LftVarConstraint.openFree_mapFree_collapse hσsd hσβ,
        LftVarConstraint.openFree_mapFree_of_closed hRDα hclosed]
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have h := LftMorph.lftLe_substDead (Ξ' := Γ) (Ξ'' := Γ₀) (γ := γ) (subset_refl _)
        (hsat e₀ he₀)
      rw [hRDΓ] at h
      exact h
  -- `δ₂ ↦ γ`
  have hlv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx
  have hδ₂Γext : δ₂ ∉ Γext.lifetimes := fun hm => hδ₂ (by
    simp only [Finset.mem_union]; exact Or.inl (Or.inl hm))
  have hδ₂fr := fnPrem_δ_fresh hcl' hδ₂Γext
  have hσlive : ∀ l ∈ Γext.live, σ l ∈ Γ₀.live := by
    intro l hl
    rcases LftCtx.mem_extend_live hl with hl | hl
    · rcases Finset.mem_insert.mp hl with rfl | hl
      · simp only [σ, ite_true]; exact Finset.mem_insert_self _ _
      · rw [hσfix l hl]; exact hl
    · have hlγ₂ : l ≠ γ₂ := (hβ₂lt l hl).2.1
      simp only [σ, hlγ₂, ite_false]
      exact hαΓ₀ _ (Lifetime.instList_mem (hβs₂.1.trans hαlen.symm) hl)
  have hm := LftMorph.freshBelow_update hmorph hδ₂Γext
    (fun l hl => LftCtx.freshBelow_le_live Γ γ (hσlive l hl))
  set σ' := Function.update σ δ₂ γ with hσ'
  have hσ'ne : ∀ x, x ≠ δ₂ → σ' x = σ x := fun x hx => Function.update_of_ne hx _ _
  have hσ'sd : ∀ a, Option.map σ' (sd₂ a) = RD a := by
    intro a
    obtain ⟨l, hl, hll⟩ := Γ₀.substDead_live_freshBelow γ₂ a
    have hl' : sd₂ a = some l := hl
    rw [← hσsd a, hl', Option.map_some, Option.map_some,
      hσ'ne l (fun he => hδ₂fr.1 (he ▸ hlv _ _ hll))]
  have hσ'β : βs₂.map σ' = αs := by
    rw [← hσβ]
    exact List.map_congr_left fun b hb => hσ'ne b (fun he => hδ₂fr.2 (he ▸ hb))
  set ζs := ιs.map σ' with hζs
  have hζlive : ∀ ζ ∈ ζs, ζ ∈ Γ₀.live := by
    intro ζ hζ
    obtain ⟨ι, hι, rfl⟩ := List.mem_map.mp hζ
    rcases Finset.mem_insert.mp (hιlive ι hι) with rfl | hι'
    · rw [hσ', Function.update_self]; exact Finset.mem_insert_self _ _
    · rw [hσ'ne ι (fun he => hδ₂Γext (he ▸ hlv _ _ hι'))]
      exact hσlive ι hι'
  have hlenβζ : βs.length = ζs.length := by rw [hζs, List.length_map, hιlen]
  have hRDζ : (ζs.map some).map RD = ζs.map some := by
    simp only [List.map_map]
    exact List.map_congr_left fun ζ hζ => hRDfix ζ (hζlive ζ hζ)
  -- the collapsed components
  have hcol : ∀ X : Ty, ((X.mapOptLifetimes sd₂).open (βs₂.map some)).substLifetimes σ' =
      (X.open (αs.map some)).mapOptLifetimes RD := by
    intro X
    rw [Ty.substLifetimes_openBody_mapOpt hσ'sd hσ'β,
      Ty.mapOptLifetimes_openLft, hRDα]
  have hcolζ : ∀ X : Ty, ((X.mapOptLifetimes sd₂).open (ιs.map some)).substLifetimes σ' =
      (X.open (ζs.map some)).mapOptLifetimes RD := by
    intro X
    rw [Ty.substLifetimes_openBody_mapOpt hσ'sd hζs.symm,
      Ty.mapOptLifetimes_openLft, hRDζ]
  -- the instantiation `{β⃗ ↦ α⃗}` after `replace_dead(Γ_0, γ, ·)`, and `lγ`
  have hRDsome : ∀ a, ∃ y, RD a = some y := by
    intro a
    by_cases hd : LftDead Γ₀ a
    · exact ⟨γ, LftCtx.substDead_of_dead hd⟩
    · rcases a with _ | y
      · exact absurd (.emptyDead rfl) hd
      · exact ⟨y, LftCtx.substDead_of_not_dead hd⟩
  set hI := Lifetime.instMap βs ζs RD with hhI
  have hIlive : ∀ κ y, hI κ = some y → y ∈ Γ₀.live := by
    have hout : ∀ a y, (RD a).map (Lifetime.instList βs ζs) = some y → y ∈ Γ₀.live := by
      intro a y hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      rw [Lifetime.instList_of_not_mem (hRDβ a z hz)]
      exact hRDlive a z hz
    intro κ y hy
    simp only [hI, Lifetime.instMap] at hy
    rcases κ with _ | b
    · exact hout _ y hy
    · by_cases hb : b ∈ βs
      · simp only [Lifetime.fixOn, hb, ite_true, Option.map_some, Option.some.injEq] at hy
        rw [← hy]
        exact hζlive _ (Lifetime.instList_mem hlenβζ hb)
      · rw [Lifetime.fixOn_of_not_mem RD hb] at hy
        exact hout _ y hy
  have hIsome : ∀ κ, ∃ y, hI κ = some y := by
    intro κ
    simp only [hI, Lifetime.instMap]
    rcases κ with _ | b
    · obtain ⟨y, hy⟩ := hRDsome none
      exact ⟨_, by rw [Lifetime.fixOn_none, hy, Option.map_some]⟩
    · by_cases hb : b ∈ βs
      · exact ⟨_, by simp only [Lifetime.fixOn, hb, ite_true, Option.map_some]; rfl⟩
      · obtain ⟨y, hy⟩ := hRDsome (some b)
        exact ⟨_, by rw [Lifetime.fixOn_of_not_mem RD hb, hy, Option.map_some]⟩
  set lγ := κs.map (fun κ => (hI κ).getD γ) with hlγdef
  have hlγ : κs.map hI = lγ.map some := by
    rw [hlγdef, List.map_map]
    refine List.map_congr_left fun κ _ => ?_
    obtain ⟨y, hy⟩ := hIsome κ
    simp [hy]
  have hτsi : τs_v.map (Ty.mapOptLifetimes hI) = τs_v.map (Ty.replaceDead Γ₀ γ) := by
    refine List.map_congr_left fun τ hτ => ?_
    refine Ty.mapOptLifetimes_congr (Lifetime.instMap_of_not_mem hRDβ (fun _ _ h => by cases h))
      τ fun x hx => Lifetime.instMap_of_not_mem hRDβ (fun β hβ' he => ?_)
    cases he
    exact hβ.not_mem hβ' (Finset.mem_union_right _ (Tys.mem_foldl_fullLifetimes hτ hx))
  -- the components of the signature, collapsed, are the instantiation at `lγ` up to the
  -- lifetimes of their layout annotations (`FunDecl.substDecl_mapOpt_erase`)
  have hwτsRD : ∀ τ ∈ τs_v.map (Ty.replaceDead Γ₀ γ), τ.WellFormed D Δ := by
    intro τ hτ
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
    exact Ty.wellFormed_mapOptLifetimes hD _ (hwτs v hv)
  have hsigLE : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      Ty.LayoutEquivalent D
        ((((τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).close βs).open
          (ζs.map some)).mapOptLifetimes RD)
        (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead Γ₀ γ)) τ) ∧
      ((((τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).close βs).open
          (ζs.map some)).mapOptLifetimes RD).WellFormed D Δ ∧
      (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead Γ₀ γ)) τ).WellFormed D Δ := by
    intro τ hτ
    have hwfτ : τ.WellFormed D f_d.tyVarCtx := by
      refine FunDecl.WellFormed.typesWf hwf τ ?_
      simp only [List.map_append, List.mem_append, List.mem_singleton] at hτ ⊢
      tauto
    have hY : (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).Closed :=
      Ty.LC_substDecl τ [] _ _ hwfτ.closed (by simp)
        (Tys.LC_iff.mpr fun v hv => (hwτs v hv).closed)
    have hconv : Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead Γ₀ γ)) τ =
        τ.substDecl f_d.binders ((lγ.map some).map LftVar.ofOpt)
          (τs_v.map (Ty.replaceDead Γ₀ γ)) := by
      simp only [Ty.substFunDecl, List.map_map]
      rfl
    have hwY := FunDecl.substDecl_sig_wellFormed hD hf κs hτlen hwτs hwfτ
    have hwR : (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead Γ₀ γ)) τ).WellFormed
        D Δ := by
      rw [hconv]
      exact FunDecl.substDecl_sig_wellFormed hD hf (lγ.map some) (by simpa using hτlen)
        hwτsRD hwfτ
    rw [Ty.mapOpt_openBody_closeBody hβnd hlenβζ hRDβ hRDζ hY]
    have hwL := Ty.wellFormed_mapOptLifetimes hD hI hwY
    obtain ⟨he, ha⟩ := FunDecl.substDecl_mapOpt_erase hwf hτ hκ τs_v hI
    rw [hlγ, hτsi, ← hconv] at he ha
    exact ⟨Ty.LayoutEquivalent.of_erase hD hwL.toLayout hwR.toLayout he ha, hwL, hwR⟩
  -- the conclusions
  have hwVc := Ty.WellFormed.fnPtr_components hD hwV hαlen RD
  obtain ⟨-, hwτs', hwτout'⟩ := hwV.fnPtr_at hD hαlen
  have hinlen : f_d.inputs.length = τs.length := by simpa [hins] using hlen
  have hmemsig : ∀ x τ_k, (x, τ_k) ∈ f_d.inputs →
      τ_k ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
    fun x τ_k h => List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ_k), h, rfl⟩)
  have houtsig : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hwout : (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead Γ₀ γ))
      f_d.output).WellFormed D Δ := (hsigLE _ houtsig).2.2
  have hcollF : SubtypeM D Δ Γ₀ ∅ .fnptr
      (Ty.substFunDecl f_d lγ (τs_v.map (Ty.replaceDead Γ₀ γ)) f_d.output)
      ((τ_out.open (αs.map some)).mapOptLifetimes RD) := by
    have hcoll : SubtypeM D Δ Γ₀ ∅ .fnptr
        (((out.mapOptLifetimes sd₂).open (ιs.map some)).substLifetimes σ')
        (((τ_out.mapOptLifetimes sd₂).open (βs₂.map some)).substLifetimes σ') := by
      simpa only [Finset.image_empty] using hret.collapse hm
    rw [hcolζ, hcol, hout] at hcoll
    obtain ⟨hLE, hwL, hwR⟩ := hsigLE _ houtsig
    exact SubtypeM.trans (hLE.subtypeRecCS hD .fnptr Δ Γ₀ ∅ hwL.closed
      hwR.closed hwL.toL hwR.toL).2 hcoll
  refine ⟨lγ, by simp [hlγdef, hκ], fun α hα => ?_, hinlen, fun c hc => ?_,
    fun k hk x τ_k hget => ?_, hwout, ?_, ?_⟩
  · obtain ⟨κ, -, rfl⟩ := List.mem_map.mp hα
    obtain ⟨y, hy⟩ := hIsome κ
    rw [hy, Option.getD_some]
    exact hIlive κ y hy
  · have hsatΓ₀ : Γ₀.SatisfiesList ((LftVarConstraint.openFree (ιs.map some)
        (LftVarConstraint.mapFree sd₂ Csig)).map (LftMorph.optMap (Option.map σ'))) := by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hm.lftLe (hsatsig e' he')
    rw [LftVarConstraint.openFree_mapFree_collapse hσ'sd hζs.symm, hCsig,
      LftOptConstraint.openFree_mapFree_closeBody hβnd hlenβζ hRDβ] at hsatΓ₀
    have h := hsatΓ₀ _ (List.mem_map_of_mem (List.mem_map_of_mem (f := fun c₀ =>
      (⟨f_d.binders.lftArg κs c₀.shorter, f_d.binders.lftArg κs c₀.longer⟩ :
        LftOptConstraint)) hc))
    have hlenb : κs.length = f_d.binders.lifetimes.length := by simp [FunDecl.binders, hκ]
    have hbound : ∀ x ∈ f_d.lifetimes, x ∈ f_d.binders.boundLifetimes := fun x hx => by
      simpa [TypeDecl.boundLifetimes, FunDecl.binders, List.map_map, Function.comp_def] using hx
    obtain ⟨hcs, hcl⟩ := hwf.validLftCtx c hc
    simp only [LftMorph.optMap] at h
    change LftLe Γ₀ (hI (f_d.binders.lftArg κs c.shorter))
      (hI (f_d.binders.lftArg κs c.longer)) at h
    rw [TypeDecl.lftArg_map_of_bound hI hlenb (hbound _ hcs),
      TypeDecl.lftArg_map_of_bound hI hlenb (hbound _ hcl), hlγ,
      ← FunDecl.lftSubst_eq_lftArg, ← FunDecl.lftSubst_eq_lftArg] at h
    exact h
  · have hk' : k < ins.length := by rw [hins, List.length_map]; omega
    have hinsk : ins[k] = (τ_k.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).close βs := by
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [hins, List.getElem_map, heq]
    have hmem := hmemsig x τ_k (List.mem_of_getElem? hget)
    have hcoll : SubtypeM D Δ Γ₀ ∅ .fnptr
        (((τs.map (Ty.mapOptLifetimes sd₂))[k]'(by simpa using hk)).open
          (βs₂.map some) |>.substLifetimes σ')
        (((ins.map (Ty.mapOptLifetimes sd₂))[k]'(by simpa using hk')).open
          (ιs.map some) |>.substLifetimes σ') := by
      simpa only [Finset.image_empty] using (hargs k (by simpa using hk')).collapse hm
    simp only [List.getElem_map] at hcoll
    rw [hcol, hcolζ, hinsk] at hcoll
    obtain ⟨hLE, hwL, hwR⟩ := hsigLE τ_k hmem
    have hcoll' := SubtypeM.trans hcoll (hLE.subtypeRecCS hD .fnptr Δ Γ₀ ∅ hwL.closed
      hwR.closed hwL.toL hwR.toL).1
    exact SubtypeM.trans (Ty.subtype_replaceDead_of_allLive hD (hwτs' _ (List.getElem_mem hk))
      (hlivek _ (List.getElem_mem hk)) Γ₀ ∅).1 hcoll'.fnptr_toRegular
  · exact SubtypeM.trans hcollF.fnptr_toRegular
      (Ty.subtype_replaceDead_of_allLive hD hwτout' hliveout Γ₀ ∅).2
  · exact SubtypeM.trans hcollF
      (Ty.subtypeM_replaceDead_of_allLive hD hwτout' hliveout .fnptr Γ₀ ∅)

/-! ### The constraints of the pinned type at the lifetimes of a call -/

/-- An ordering of `Γ` whose shorter end is not `γ` holds in `Γ.freshBelow γ`. -/
theorem LftLe.freshBelow_of_ne {Γ : LftCtx} {γ : Lifetime} {a b : Option Lifetime}
    (h : LftLe Γ a b) (ha : a ≠ some γ) : LftLe (Γ.freshBelow γ) a b := by
  rcases LftLe.dead_or_of_constraints_subset (Γ' := Γ.freshBelow γ)
      Finset.subset_union_left h with hd | h'
  · refine .deadLe ?_
    cases hd with
    | emptyDead hdeq =>
        subst hdeq
        exact (.emptyDead rfl)
    | @dead x hdeq hx =>
        subst hdeq
        refine .dead rfl fun hm => ?_
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ha rfl
        · exact hx hm
  · exact h'

/-- An optional free lifetime of an opened lifetime is a free lifetime of the lifetime or
    an opening lifetime. -/
theorem LftVar.toFree_openLft_eq_some {v : Option LftVar} {αs : List Lifetime} {x : Lifetime}
    (h : LftVar.toFree? (v.bind (LftVar.open (αs.map some) 0)) = some x) :
    x ∈ LftVar.freeLifetimes v ∨ x ∈ αs := by
  rcases v with _ | (y | ⟨d, i⟩)
  · simp [LftVar.toFree?] at h
  · simp only [Option.bind_some, LftVar.open, LftVar.toFree?, Option.some.injEq] at h
    subst h
    exact Or.inl (by simp [LftVar.freeLifetimes, LftVar.toFree?])
  · simp only [Option.bind_some, LftVar.open] at h
    split at h
    · rcases hi : (αs.map some)[i]? with _ | β
      · simp [hi, LftVar.toFree?] at h
      · rw [hi] at h
        rw [List.getElem?_map] at hi
        obtain ⟨α, hα, rfl⟩ := Option.map_eq_some_iff.mp hi
        simp only [LftVar.ofOpt, Option.map_some, LftVar.toFree?, Option.some.injEq] at h
        subst h
        exact Or.inr (List.mem_of_getElem? hα)
    · simp [LftVar.toFree?] at h

/-- `Γ ⊢ end_Γ(α?) ≤ end_Γ(β?)` gives `Γ ⊢ α? ≤ β?`. -/
theorem LftLe.of_endLft {Ξ : LftCtx} {a b : Option Lifetime}
    (h : LftLe Ξ (Ξ.endLft a) (Ξ.endLft b)) : LftLe Ξ a b := by
  by_cases ha : LftDead Ξ a
  · exact .deadLe ha
  · have hea : Ξ.endLft a = a := by simp [LftCtx.endLft, ha]
    rw [hea] at h
    by_cases hb : LftDead Ξ b
    · have heb : Ξ.endLft b = none := by simp [LftCtx.endLft, hb]
      rw [heb] at h
      exact .deadLe (LftDead.leDead (.emptyDead rfl) h)
    · have heb : Ξ.endLft b = b := by simp [LftCtx.endLft, hb]
      rw [heb] at h
      exact h

/-- **The constraints of the pinned type hold at an instantiation of a call.** If a
    function-pointer type `fn<n₀>(…) where C₀` is a shared subtype, in `Γ_0 = Γ.freshBelow γ`,
    of the type `fn<n>(…) where C` called at live lifetimes `α⃗` of `Γ` satisfying
    `open(α⃗, C)` (`C` not mentioning `γ`), then for every fresh `γ₂` some lifetimes `ζ⃗` live
    in `Γ_0.freshBelow γ₂` satisfy the constraints of `replace_dead(Γ_0, γ₂, ·)` of the source:
    F-open at `γ₂`, fresh `β⃗₂` and `δ₂` gives the instantiation `ι⃗` of the source, and the
    collapse `{β⃗₂ ↦ α⃗, δ₂ ↦ γ₂}` into `Γ_0.freshBelow γ₂` gives `ζ⃗ = σ(ι⃗)`. -/
theorem SharedSubtype.callPtr_satisfies_source {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) {n₀ n : Nat}
    {C₀ C : List LftVarConstraint} {τs₀ τs : List Ty} {τ₀ τ_out : Ty}
    (hpin : SharedSubtype D Δ (Γ.freshBelow γ) (.fnPtr n₀ C₀ τs₀ τ₀) (.fnPtr n C τs τ_out))
    (hwV : (Ty.fnPtr n C τs τ_out).WellFormed D Δ)
    {αs : List Lifetime} (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.open (αs.map some) 0 C))
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hCγ : γ ∉ LftVarConstraint.lifetimes C) {γ₂ : Lifetime}
    (hγ₂ : γ₂ ∉ (Γ.freshBelow γ).lifetimes ∪ (Ty.fnPtr n₀ C₀ τs₀ τ₀).fullLifetimes ∪
      (Ty.fnPtr n C τs τ_out).fullLifetimes ∪ αs.toFinset) :
    ∃ ζs : List Lifetime, ζs.length = n₀ ∧
      (∀ ζ ∈ ζs, ζ ∈ ((Γ.freshBelow γ).freshBelow γ₂).live) ∧
      ((Γ.freshBelow γ).freshBelow γ₂).SatisfiesList (LftVarConstraint.openFree (ζs.map some)
        (LftVarConstraint.mapFree ((Γ.freshBelow γ).replaceDead γ₂) C₀)) := by
  set Γ₀ := Γ.freshBelow γ with hΓ₀
  set V := Ty.fnPtr n C τs τ_out with hV
  set U := Ty.fnPtr n₀ C₀ τs₀ τ₀ with hU
  obtain ⟨βs₂, hβs₂⟩ := Fresh.exists
    ((Γ₀.freshBelow γ₂).lifetimes ∪ U.fullLifetimes ∪ V.fullLifetimes ∪ αs.toFinset) n
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂
  obtain ⟨⟨⟨hγ₂Γ₀, hγ₂U⟩, hγ₂V⟩, hγ₂α⟩ := hγ₂
  obtain ⟨δ₂, hδ₂, -, hcl', ιs, hιlen, hιlive, -, hsat₀, -, -⟩ := SharedSubtype.fnPremAt_of hpin hwV
    (γ₂ := γ₂) (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ₂Γ₀, hγ₂U⟩, hγ₂V⟩)
    (βs₂ := βs₂) (hβs₂.mono (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto))
  have hΓ₀lt : ∀ y ∈ Γ₀.live, y ∈ Γ₀.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl hy
  have hβ₂lt : ∀ b ∈ βs₂, b ∉ (Γ₀.freshBelow γ₂).lifetimes ∧ b ∉ αs := by
    intro b hb
    have hb' := hβs₂.not_mem hb
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hb'
    exact ⟨hb'.1.1.1, hb'.2⟩
  set Ξ₂ := Γ₀.freshBelow γ₂ with hΞ₂
  have hΞ₂lt : ∀ y ∈ Ξ₂.live, y ∈ Ξ₂.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl hy
  set sd₂ := Γ₀.replaceDead γ₂ with hsd₂
  have hαΓ₀ : ∀ α ∈ αs, α ∈ Γ₀.live := fun α hα => Finset.mem_insert_of_mem (hαlive α hα)
  have hsdfix : ∀ y ∈ Γ₀.live, sd₂ (some y) = some y := fun y hy =>
    LftCtx.substDead_of_not_dead (by rw [LftDead.some_iff, not_not]; exact hy)
  have hsdα : (αs.map some).map sd₂ = αs.map some := by
    simp only [List.map_map]
    exact List.map_congr_left fun α hα => hsdfix α (hαΓ₀ α hα)
  -- `σ₁ = {β⃗₂ ↦ α⃗}`
  set σ₁ := Lifetime.instList βs₂ αs with hσ₁
  have hσ₁fix : ∀ y, y ∉ βs₂ → σ₁ y = y := fun y hy => Lifetime.instList_of_not_mem hy
  have hσ₁β : βs₂.map σ₁ = αs := Lifetime.instList_map hβs₂.2.1 (hβs₂.1.trans hαlen.symm)
  have hsdout : ∀ a y, sd₂ a = some y → y ∈ Ξ₂.live := by
    intro a y hy
    by_cases hd : LftDead Γ₀ a
    · rw [hsd₂, LftCtx.substDead_of_dead hd] at hy
      cases hy
      exact Finset.mem_insert_self _ _
    · rw [hsd₂, LftCtx.substDead_of_not_dead hd] at hy
      subst hy
      rw [LftDead.some_iff, not_not] at hd
      exact Finset.mem_insert_of_mem hd
  have hσ₁sd : ∀ a, Option.map σ₁ (sd₂ a) = sd₂ a := by
    intro a
    rcases hy : sd₂ a with _ | y
    · rfl
    · simp only [Option.map_some, hσ₁fix y (fun h => (hβ₂lt y h).1 (hΞ₂lt y (hsdout a y hy)))]
  have hmorph : LftMorph (Option.map σ₁)
      (Ξ₂.extend βs₂ (LftVarConstraint.openFree (βs₂.map some) (LftVarConstraint.mapFree sd₂ C)))
      Ξ₂ := by
    refine LftMorph.extend_inst (fun k hk => ?_) (fun x hx hxβ => ?_) rfl ?_ ?_
    · have hv := Ξ₂.liveValid k hk
      simp only [Option.map_some,
        hσ₁fix _ (fun h => (hβ₂lt _ h).1 (hΞ₂lt _ hv.1)),
        hσ₁fix _ (fun h => (hβ₂lt _ h).1 (hΞ₂lt _ hv.2))]
      exact .assum hk
    · simp only [Option.map_some, hσ₁fix x hxβ]
      exact .dead rfl hx
    · refine ⟨βs₂.toFinset ∪ αs.toFinset, fun x hx => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
      refine ⟨by simp [hσ₁fix x hx.1], fun a ha => ?_⟩
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hyβ : y ∈ βs₂
        · exact absurd (ha ▸ Lifetime.instList_mem (hβs₂.1.trans hαlen.symm) hyβ) hx.2
        · rw [hσ₁fix y hyβ] at ha
          rw [ha]
    · rw [LftVarConstraint.openFree_mapFree_collapse hσ₁sd hσ₁β,
        LftVarConstraint.openFree_mapFree_of_closed hsdα hclosed]
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have hne : e₀.shorter ≠ some γ := by
        intro he'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he₀
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        rcases LftVar.toFree_openLft_eq_some he' with hm | hm
        · exact hCγ (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hm⟩)
        · exact hγ (hαlive γ hm)
      exact LftMorph.lftLe_substDead (Ξ' := Γ₀) (Ξ'' := Ξ₂) (γ := γ₂) (subset_refl _)
        ((hsat e₀ he₀).freshBelow_of_ne hne)
  -- `δ₂ ↦ γ₂`
  set Γext := Ξ₂.extend βs₂
    (LftVarConstraint.openFree (βs₂.map some) (LftVarConstraint.mapFree sd₂ C)) with hΓext
  have hδ₂Γext : δ₂ ∉ Γext.lifetimes := fun hm => hδ₂ (by
    simp only [Finset.mem_union]; exact Or.inl (Or.inl hm))
  have hδ₂fr := fnPrem_δ_fresh hcl' hδ₂Γext
  have hσ₁live : ∀ l ∈ Γext.live, σ₁ l ∈ Ξ₂.live := by
    intro l hl
    rcases LftCtx.mem_extend_live hl with hl | hl
    · rw [hσ₁fix l (fun h => (hβ₂lt l h).1 (hΞ₂lt l hl))]
      exact hl
    · exact Finset.mem_insert_of_mem
        (hαΓ₀ _ (Lifetime.instList_mem (hβs₂.1.trans hαlen.symm) hl))
  have hm := LftMorph.freshBelow_update hmorph hδ₂Γext
    (fun l hl => LftCtx.freshBelow_le_live Γ₀ γ₂ (hσ₁live l hl))
  set σ' := Function.update σ₁ δ₂ γ₂ with hσ'
  have hσ'ne : ∀ x, x ≠ δ₂ → σ' x = σ₁ x := fun x hx => Function.update_of_ne hx _ _
  have hσ'sd : ∀ a, Option.map σ' (sd₂ a) = sd₂ a := by
    intro a
    rcases hy : sd₂ a with _ | y
    · rfl
    · rw [Option.map_some, hσ'ne y (fun he => hδ₂fr.1 (he ▸ hΞ₂lt y (hsdout a y hy)))]
      have h := hσ₁sd a
      rw [hy, Option.map_some] at h
      exact h
  set ζs := ιs.map σ' with hζs
  refine ⟨ζs, by rw [hζs, List.length_map, hιlen], fun ζ hζ => ?_, fun e he => ?_⟩
  · obtain ⟨ι, hι, rfl⟩ := List.mem_map.mp hζ
    rcases Finset.mem_insert.mp (hιlive ι hι) with rfl | hι'
    · rw [hσ', Function.update_self]; exact Finset.mem_insert_self _ _
    · have hιΓ : ι ∈ Γext.lifetimes := by
        simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hι'
      rw [hσ'ne ι (fun he => hδ₂Γext (he ▸ hιΓ))]
      exact hσ₁live ι hι'
  · have h₁ : Ξ₂.SatisfiesList ((LftVarConstraint.openFree (ιs.map some)
        (LftVarConstraint.mapFree sd₂ C₀)).map (LftMorph.optMap (Option.map σ'))) := by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hm.lftLe (hsat₀ e' he')
    rw [LftVarConstraint.openFree_mapFree_collapse hσ'sd hζs.symm] at h₁
    exact h₁ e he

/-- In `Θ.freshBelow γ₂` (`γ₂` fresh for `Θ`), only `γ₂` itself and dead lifetimes are
    below `γ₂`. -/
theorem LftLe.freshBelow_le_self {Θ : LftCtx} {γ₂ : Lifetime} (hγ₂ : γ₂ ∉ Θ.lifetimes)
    {a b : Option Lifetime} (h : LftLe (Θ.freshBelow γ₂) a b) (hb : b = some γ₂) :
    a = some γ₂ ∨ LftDead (Θ.freshBelow γ₂) a := by
  have hlt : ∀ y ∈ Θ.live, y ∈ Θ.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl hy
  generalize hΞ : Θ.freshBelow γ₂ = Ξ at h ⊢
  induction h with
  | refl heq => exact Or.inl (heq.trans hb)
  | @assum u v hk =>
      exfalso
      cases hb
      subst hΞ
      rcases Finset.mem_union.mp hk with hk | hk
      · exact hγ₂ (hlt _ (Θ.liveValid _ hk).2)
      · obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hk
        have hlγ : l = γ₂ := congrArg LftConstraint.longer he
        exact hγ₂ (hlt _ (hlγ ▸ hl))
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₂ hb with hm | hm
      · exact ih₁ hm
      · exact Or.inr (LftDead.leDead hm h₁)
  | deadLe hd => exact Or.inr hd

/-! ### The forget clause at the lifetimes of a call -/

/-- **The forget clause at the lifetimes of a call.** The forget clause of the
    function-pointer invariant (*) holds for the `replace_dead` instance
    `τ' = replace_dead(Γ', γ'', τ)` of a type argument in `Γ'_γ''`, with
    `Γ' = Γ_0 ∪ {β⃗', open(β⃗', C₀)}`. Given lifetimes `ζ⃗` live in `Γ_0.freshBelow γ₂`
    satisfying the constraints of `replace_dead(Γ_0, γ₂, ·)` of `C₀`
    (`SharedSubtype.callPtr_satisfies_source`), it holds for the instance
    `replace_dead(Γ_0, γ, τ)` in `Γ_0 = Γ.freshBelow γ`: the collapse sends `γ''` to `γ`, a
    binder `β'_i` live in `Γ'` to `ζ_i` (`γ₂` read as `γ`), and a binder killed in `Γ'` to a
    fresh dead lifetime. No lifetime of `Γ_0` is killed in `Γ'`: mapped into
    `Γ_0.freshBelow γ₂`, it would be below `γ₂`. -/
theorem Forgettable.callPtr_inst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime}
    {n : Nat} {C₀ : List LftVarConstraint} {γ₂ : Lifetime} {ζs : List Lifetime}
    (hζlen : ζs.length = n) (hγ₂ : γ₂ ∉ (Γ.freshBelow γ).lifetimes)
    (hζlive : ∀ ζ ∈ ζs, ζ ∈ ((Γ.freshBelow γ).freshBelow γ₂).live)
    (hsat₀ : ((Γ.freshBelow γ).freshBelow γ₂).SatisfiesList (LftVarConstraint.openFree
      (ζs.map some) (LftVarConstraint.mapFree ((Γ.freshBelow γ).replaceDead γ₂) C₀)))
    {τ : Ty} {γ'' : Lifetime} (hγ'' : γ'' ∉ (Γ.freshBelow γ).lifetimes)
    (hγ''τ : γ'' ∉ τ.fullLifetimes) {βs' : List Lifetime}
    (hβ' : Fresh n βs' ((Γ.freshBelow γ).lifetimes ∪ {γ''} ∪ LftVarConstraint.lifetimes C₀ ∪
      (Ty.replaceDead ((Γ.freshBelow γ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₀)) γ'' τ).fullLifetimes))
    (hβ'γ₂ : γ₂ ∉ βs')
    (hcl₀ : LftVarConstraint.Closed (LftVarConstraint.open (βs'.map some) 0 C₀))
    (hforg : Forgettable D Δ (((Γ.freshBelow γ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₀)).freshBelow γ'') ∅ false
      (Ty.replaceDead ((Γ.freshBelow γ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₀)) γ'' τ)) :
    Forgettable D Δ (Γ.freshBelow γ) ∅ false (Ty.replaceDead (Γ.freshBelow γ) γ τ) := by
  set Γ₀ := Γ.freshBelow γ with hΓ₀
  set Ξ₂ := Γ₀.freshBelow γ₂ with hΞ₂
  set RD₂ := Γ₀.replaceDead γ₂ with hRD₂
  set E := LftVarConstraint.openFree (βs'.map some) C₀ with hE
  set Γ₁ := Γ₀.extendPre βs' E with hΓ₁
  set K := Γ₀.extendKilled βs' E with hK
  set Γe := Γ₀.extend βs' E with hΓe
  have hβ'lt : ∀ b ∈ βs', b ∉ Γ₀.lifetimes ∧ b ≠ γ'' ∧ b ∉ LftVarConstraint.lifetimes C₀ ∧
      b ∉ (Ty.replaceDead Γe γ'' τ).fullLifetimes := by
    intro b hb
    have hb' := hβ'.not_mem hb
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb'
    exact ⟨hb'.1.1.1, hb'.1.1.2, hb'.1.2, hb'.2⟩
  have hΓ₀lt : ∀ y ∈ Γ₀.live, y ∈ Γ₀.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl hy
  have hΞ₂lt : ∀ y ∈ Ξ₂.live, y ∈ Ξ₂.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl hy
  have hβΓ₀ : ∀ b ∈ βs', b ∉ Γ₀.live := fun b hb h => (hβ'lt b hb).1 (hΓ₀lt b h)
  have hγ₂Γ₀ : γ₂ ∉ Γ₀.live := fun h => hγ₂ (hΓ₀lt γ₂ h)
  have hlenβζ : βs'.length = ζs.length := hβ'.1.trans hζlen.symm
  set σζ := Lifetime.instList βs' ζs with hσζ
  have hσζfix : ∀ y, y ∉ βs' → σζ y = y := fun y hy => Lifetime.instList_of_not_mem hy
  have hσζβ : βs'.map σζ = ζs := Lifetime.instList_map hβ'.2.1 hlenβζ
  have hσζmem : ∀ y ∈ βs', σζ y ∈ ζs := fun y hy => Lifetime.instList_mem hlenβζ hy
  have hΓelive : ∀ y, y ∈ Γe.live ↔
      y ∈ Γ₁.live ∧ ¬ ∃ α ∈ K, LftLe Γ₁ (some y) (some α) := by
    intro y
    rw [hΓe, LftCtx.extend_eq_killSet]
    simp only [LftCtx.kill, Finset.mem_filter]
    exact Iff.rfl
  have hΓ₁live : ∀ y, y ∈ Γ₁.live ↔ y ∈ Γ₀.live ∨ y ∈ βs' := fun y => LftCtx.mem_extendPre_live
  -- the constraints of `C₀` at `ζ⃗`, with `∅` read as `γ₂`
  have hRD₂fix : ∀ y ∈ Ξ₂.live, RD₂ (some y) = some y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact LftCtx.substDead_of_dead (.dead rfl hγ₂Γ₀)
    · exact LftCtx.substDead_of_not_dead (by rw [LftDead.some_iff, not_not]; exact hy)
  have hC₀fix : LftVarConstraint.mapFree (Option.map σζ) C₀ = C₀ := by
    conv_rhs => rw [← LftVarConstraint.mapFree_id C₀]
    refine LftVarConstraint.mapFree_congr (f := Option.map σζ) (g := fun a => a) rfl C₀
      fun x hx => ?_
    simp only [Option.map_some, hσζfix x (fun h => (hβ'lt x h).2.2.1 hx)]
  have hEζ : E.map (LftMorph.optMap (Option.map σζ)) =
      LftVarConstraint.openFree (ζs.map some) C₀ := by
    have h := LftVarConstraint.openFree_mapFree_collapse (σ := σζ) (sd := fun a => a)
      (RD := Option.map σζ) (fun _ => rfl) hσζβ C₀
    rw [LftVarConstraint.mapFree_id, hC₀fix] at h
    exact h
  have hclζ : LftVarConstraint.Closed (LftVarConstraint.open (ζs.map some) 0 C₀) :=
    (LftVarConstraint.closed_openLft_congr (by simp [hlenβζ]) C₀).mp hcl₀
  have hRDζ : (ζs.map some).map RD₂ = ζs.map some := by
    simp only [List.map_map]
    exact List.map_congr_left fun ζ hζ => hRD₂fix ζ (hζlive ζ hζ)
  have hsatκ : ∀ e ∈ E,
      LftLe Ξ₂ (RD₂ (Option.map σζ e.shorter)) (RD₂ (Option.map σζ e.longer)) := by
    intro e he
    have h := hsat₀
    rw [LftVarConstraint.openFree_mapFree_of_closed hRDζ hclζ, ← hEζ, List.map_map] at h
    exact h _ (List.mem_map_of_mem he)
  have hκnone : RD₂ (Option.map σζ none) = some γ₂ := LftCtx.substDead_of_dead (.emptyDead rfl)
  -- a fresh lifetime, dead everywhere
  obtain ⟨z, hz⟩ := Lifetime.exists_fresh (Ξ₂.lifetimes ∪ βs'.toFinset)
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hz
  obtain ⟨hzΞ₂, hzβ⟩ := hz
  have hzΞ₂l : z ∉ Ξ₂.live := fun h => hzΞ₂ (hΞ₂lt z h)
  have hzΓ₀ : z ∉ Γ₀.live := fun h => hzΞ₂l (Finset.mem_insert_of_mem h)
  -- the opened context, before killing, into `Ξ₂`
  set σ₁ : Lifetime → Lifetime := fun y => if y ∈ βs' then σζ y else if y = γ₂ then z else y
    with hσ₁
  have hσ₁Γ₀ : ∀ y ∈ Γ₀.live, σ₁ y = y := fun y hy => by
    have hyβ : y ∉ βs' := fun h => hβΓ₀ y h hy
    have hyγ₂ : y ≠ γ₂ := fun h => hγ₂Γ₀ (h ▸ hy)
    simp only [hσ₁, ite_eq_right hyβ, ite_eq_right hyγ₂]
  have hκlive : ∀ y ∈ Γ₁.live, RD₂ (Option.map σζ (some y)) = some (σ₁ y) := by
    intro y hy
    rcases (hΓ₁live y).mp hy with hy | hy
    · rw [Option.map_some, hσζfix y (fun h => hβΓ₀ y h hy), hσ₁Γ₀ y hy]
      exact hRD₂fix y (Finset.mem_insert_of_mem hy)
    · rw [Option.map_some, hRD₂fix _ (hζlive _ (hσζmem y hy))]
      simp only [hσ₁, ite_eq_left hy]
  have hm₁ : LftMorph (Option.map σ₁) Γ₁ Ξ₂ := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨βs'.toFinset ∪ ζs.toFinset ∪ {γ₂, z},
      fun x hx => ?_⟩⟩
    · obtain ⟨u, v⟩ := k
      rcases LftCtx.mem_extendPre_constraints hk with hk | ⟨⟨c, hc, hcs, hcl⟩, hul, hvl⟩
      · have hv := Γ₀.liveValid _ hk
        simp only [Option.map_some, hσ₁Γ₀ _ hv.1, hσ₁Γ₀ _ hv.2]
        exact .assum (Finset.mem_union_left _ hk)
      · have h := hsatκ c hc
        rw [hcs, hcl, hκlive u hul, hκlive v hvl] at h
        exact h
    · have hxβ : x ∉ βs' := fun h => hx ((hΓ₁live x).mpr (Or.inr h))
      have hxΓ₀ : x ∉ Γ₀.live := fun h => hx ((hΓ₁live x).mpr (Or.inl h))
      rw [Option.map_some]
      by_cases hxγ₂ : x = γ₂
      · simp only [hσ₁, ite_eq_right hxβ, ite_eq_left hxγ₂]
        exact .dead rfl hzΞ₂l
      · simp only [hσ₁, ite_eq_right hxβ, ite_eq_right hxγ₂]
        refine .dead rfl fun h => ?_
        rcases Finset.mem_insert.mp h with h | h
        · exact hxγ₂ h
        · exact hxΓ₀ h
    · simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hx
      obtain ⟨⟨hxβ, hxζ⟩, hxγ₂, hxz⟩ := hx
      refine ⟨by simp only [Option.map_some, hσ₁, ite_eq_right hxβ, ite_eq_right hxγ₂], fun a ha => ?_⟩
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hyβ : y ∈ βs'
        · simp only [hσ₁, ite_eq_left hyβ] at ha
          exact absurd (ha ▸ hσζmem y hyβ) hxζ
        · by_cases hyγ₂ : y = γ₂
          · simp only [hσ₁, ite_eq_right hyβ, ite_eq_left hyγ₂] at ha
            exact absurd ha.symm hxz
          · simp only [hσ₁, ite_eq_right hyβ, ite_eq_right hyγ₂] at ha
            rw [ha]
  -- no lifetime of `Γ_0` is killed
  have hnokill : ∀ x ∈ Γ₀.live, x ∈ Γe.live := by
    intro x hx
    rw [hΓelive]
    refine ⟨(hΓ₁live x).mpr (Or.inl hx), ?_⟩
    rintro ⟨α, hαK, hle⟩
    obtain ⟨hαl, c, hc, hcs, hcd⟩ := LftCtx.mem_extendKilled.mp hαK
    have hcn : RD₂ (Option.map σζ c.longer) = some γ₂ := by
      rcases hcw : c.longer with _ | w
      · exact hκnone
      · rw [hcw] at hcd
        have hwl : w ∉ Γ₁.live := by
          cases hcd with
          | emptyDead hdeq => cases hdeq
          | dead hdeq h => cases hdeq; exact h
        have hwβ : w ∉ βs' := fun h => hwl ((hΓ₁live w).mpr (Or.inr h))
        rw [Option.map_some, hσζfix w hwβ]
        exact LftCtx.substDead_of_dead (.dead rfl fun h => hwl ((hΓ₁live w).mpr (Or.inl h)))
    have h₁ := hm₁.lftLe hle
    have h₂ := hsatκ c hc
    rw [hcn, hcs, hκlive α hαl] at h₂
    have h₃ := LftLe.trans h₁ h₂
    rw [Option.map_some, hσ₁Γ₀ x hx] at h₃
    rcases LftLe.freshBelow_le_self hγ₂ h₃ rfl with h | h
    · exact hγ₂Γ₀ (Option.some.inj h ▸ hx)
    · cases h with
      | emptyDead hdeq => cases hdeq
      | dead hdeq h =>
          cases hdeq
          exact h (Finset.mem_insert_of_mem hx)
  -- the collapse `{β⃗' ↦ ζ⃗ (γ₂ read as γ) or a dead lifetime}` out of `Γ'`
  set ρ : Lifetime → Lifetime := fun y => if y = γ₂ then γ else y with hρ
  have hρlive : ∀ y ∈ Ξ₂.live, ρ y ∈ Γ₀.live := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp only [hρ, ite_true]; exact Finset.mem_insert_self _ _
    · have hyγ₂ : y ≠ γ₂ := fun h => hγ₂Γ₀ (h ▸ hy)
      simp only [hρ, ite_eq_right hyγ₂]; exact hy
  have hρm : LftMorph (Option.map ρ) Ξ₂ Γ₀ := by
    have hρfix : ∀ y ∈ Γ₀.live, ρ y = y := fun y hy => by
      have hyγ₂ : y ≠ γ₂ := fun h => hγ₂Γ₀ (h ▸ hy)
      simp only [hρ, ite_eq_right hyγ₂]
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨{γ₂, γ}, fun x hx => ?_⟩⟩
    · rcases Finset.mem_union.mp hk with hk | hk
      · have hv := Γ₀.liveValid k hk
        simp only [Option.map_some, hρfix _ hv.1, hρfix _ hv.2]
        exact .assum hk
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
        have h1 : ρ γ₂ = γ := by simp only [hρ, ite_true]
        rw [Option.map_some, Option.map_some, h1, hρfix l hl]
        exact LftCtx.freshBelow_le_live Γ γ hl
    · have hxγ₂ : x ≠ γ₂ := fun h => hx (h ▸ Finset.mem_insert_self _ _)
      simp only [Option.map_some, hρ, ite_eq_right hxγ₂]
      exact .dead rfl fun h => hx (Finset.mem_insert_of_mem h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      refine ⟨by simp only [Option.map_some, hρ, ite_eq_right hx.1], fun a ha => ?_⟩
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hyγ₂ : y = γ₂
        · simp only [hρ, ite_eq_left hyγ₂] at ha
          exact absurd ha.symm hx.2
        · simp only [hρ, ite_eq_right hyγ₂] at ha
          rw [ha]
  have hsatΓ₀ : ∀ e ∈ E, LftLe Γ₀ (Option.map ρ (RD₂ (Option.map σζ e.shorter)))
      (Option.map ρ (RD₂ (Option.map σζ e.longer))) := fun e he => hρm.lftLe (hsatκ e he)
  set σ' : Lifetime → Lifetime := fun y =>
    if y ∈ βs' then (if y ∈ Γe.live then ρ (σζ y) else z) else y with hσ'
  have hσ'Γ₀ : ∀ y, y ∉ βs' → σ' y = y := fun y hy => by simp only [hσ', ite_eq_right hy]
  have hσ'live : ∀ l ∈ Γe.live, σ' l ∈ Γ₀.live := by
    intro l hl
    by_cases hlβ : l ∈ βs'
    · simp only [hσ', ite_eq_left hlβ, ite_eq_left hl]
      exact hρlive _ (hζlive _ (hσζmem l hlβ))
    · rw [hσ'Γ₀ l hlβ]
      exact (LftCtx.mem_extend_live hl).resolve_right hlβ
  have hc : ∀ y ∈ Γe.live, Option.map ρ (RD₂ (Option.map σζ (some y))) = some (σ' y) := by
    intro y hy
    rw [hκlive y ((hΓelive y).mp hy).1, Option.map_some]
    by_cases hyβ : y ∈ βs'
    · simp only [hσ₁, hσ', ite_eq_left hyβ, ite_eq_left hy]
    · have hyΓ₀ : y ∈ Γ₀.live := (LftCtx.mem_extend_live hy).resolve_right hyβ
      have hyγ₂ : y ≠ γ₂ := fun h => hγ₂Γ₀ (h ▸ hyΓ₀)
      rw [hσ₁Γ₀ y hyΓ₀, hσ'Γ₀ y hyβ]
      simp only [hρ, ite_eq_right hyγ₂]
  have hmE : LftMorph (Option.map σ') Γe Γ₀ := by
    refine LftMorph.extend_inst (fun k hk => ?_) (fun x _ hxβ => ?_) rfl ?_ ?_
    · have hv := Γ₀.liveValid k hk
      simp only [Option.map_some, hσ'Γ₀ _ (fun h => hβΓ₀ _ h hv.1),
        hσ'Γ₀ _ (fun h => hβΓ₀ _ h hv.2)]
      exact .assum hk
    · rw [Option.map_some, hσ'Γ₀ x hxβ]
      exact .dead rfl (by assumption)
    · refine ⟨βs'.toFinset ∪ (ζs.map ρ).toFinset ∪ {z}, fun x hx => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hx
      obtain ⟨⟨hxβ, hxζ⟩, hxz⟩ := hx
      refine ⟨by rw [Option.map_some, hσ'Γ₀ x hxβ], fun a ha => ?_⟩
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hyβ : y ∈ βs'
        · by_cases hyl : y ∈ Γe.live
          · simp only [hσ', ite_eq_left hyβ, ite_eq_left hyl] at ha
            exact absurd (ha ▸ List.mem_map_of_mem (hσζmem y hyβ)) hxζ
          · simp only [hσ', ite_eq_left hyβ, ite_eq_right hyl] at ha
            exact absurd ha.symm hxz
        · rw [hσ'Γ₀ y hyβ] at ha
          rw [ha]
    · intro e he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      show LftLe Γ₀ (Option.map σ' e₀.shorter) (Option.map σ' e₀.longer)
      by_cases hs : ∃ y, e₀.shorter = some y ∧ y ∈ Γe.live
      · obtain ⟨y, hys, hyl⟩ := hs
        by_cases hl : ∃ w, e₀.longer = some w ∧ w ∈ Γe.live
        · obtain ⟨w, hwl, hwlive⟩ := hl
          have h := hsatΓ₀ e₀ he₀
          rw [hys, hwl, hc y hyl, hc w hwlive] at h
          rw [hys, hwl, Option.map_some, Option.map_some]
          exact h
        · exfalso
          have hyΓ₁ := ((hΓelive y).mp hyl).1
          apply ((hΓelive y).mp hyl).2
          rcases hlw : e₀.longer with _ | w
          · exact ⟨y, LftCtx.mem_extendKilled.mpr ⟨hyΓ₁, e₀, he₀, hys, by rw [hlw]; exact (.emptyDead rfl)⟩,
              .refl⟩
          · by_cases hwΓ₁ : w ∈ Γ₁.live
            swap
            · exact ⟨y, LftCtx.mem_extendKilled.mpr ⟨hyΓ₁, e₀, he₀, hys, by rw [hlw]; exact .dead rfl hwΓ₁⟩,
                .refl⟩
            have hwk : w ∉ Γe.live := fun h => hl ⟨w, hlw, h⟩
            have hwα : ∃ α ∈ K, LftLe Γ₁ (some w) (some α) := by
              by_contra hn
              exact hwk ((hΓelive w).mpr ⟨hwΓ₁, hn⟩)
            obtain ⟨α, hαK, hle⟩ := hwα
            have hyw : LftLe Γ₁ (some y) (some w) :=
              .assum (LftCtx.mem_extendPre_constraints_of he₀ hys hlw hyΓ₁ hwΓ₁)
            exact ⟨α, hαK, hyw.trans hle⟩
      · refine .deadLe ?_
        rcases hsy : e₀.shorter with _ | y
        · exact (.emptyDead rfl)
        · have hyk : y ∉ Γe.live := fun h => hs ⟨y, hsy, h⟩
          by_cases hyβ : y ∈ βs'
          · rw [Option.map_some]
            simp only [hσ', ite_eq_left hyβ, ite_eq_right hyk]
            exact .dead rfl hzΓ₀
          · rw [Option.map_some, hσ'Γ₀ y hyβ]
            exact .dead rfl fun h => hyk (hnokill y h)
  -- `γ'' ↦ γ`
  have hγ''e : γ'' ∉ Γe.lifetimes := by
    intro h
    rcases LftCtx.mem_extend_live (LftCtx.mem_live_of_mem_lifetimes h) with h | h
    · exact hγ'' (hΓ₀lt _ h)
    · exact (hβ'lt γ'' h).2.1 rfl
  have hm₂ := LftMorph.freshBelow_update (γ := γ) hmE hγ''e
    (fun l hl => LftCtx.freshBelow_le_live Γ γ (hσ'live l hl))
  have hcol := hforg.collapse hm₂
  rw [Finset.image_empty] at hcol
  set σ'' := Function.update σ' γ'' γ with hσ''
  have hσ''ne : ∀ x, x ≠ γ'' → σ'' x = σ' x := fun x hx => Function.update_of_ne hx _ _
  have heq : (Ty.replaceDead Γe γ'' τ).substLifetimes σ'' = Ty.replaceDead Γ₀ γ τ := by
    rw [Ty.substLifetimes_eq_mapOpt, Ty.replaceDead, Ty.mapOptLifetimes_comp]
    refine Ty.mapOptLifetimes_congr ?_ τ fun x hx => ?_
    · rw [LftCtx.substDead_of_dead (.emptyDead rfl), LftCtx.substDead_of_dead (.emptyDead rfl)]
      simp [σ'']
    · have hxγ'' : x ≠ γ'' := fun h => hγ''τ (h ▸ hx)
      show Option.map σ'' (Γe.replaceDead γ'' (some x)) = Γ₀.replaceDead γ (some x)
      by_cases hd : LftDead Γe (some x)
      · rw [LftCtx.substDead_of_dead hd]
        have hxl : x ∉ Γe.live := LftDead.some_iff.mp hd
        have hxΓ₀ : x ∉ Γ₀.live := fun h => hxl (hnokill x h)
        rw [LftCtx.substDead_of_dead (.dead rfl hxΓ₀)]
        simp [σ'']
      · have hxl : x ∈ Γe.live := by rw [LftDead.some_iff, not_not] at hd; exact hd
        have hxβ : x ∉ βs' := by
          intro hxβ
          exact (hβ'lt x hxβ).2.2.2 (mem_fullLifetimes_mapOpt_of_fix
            (LftCtx.substDead_of_not_dead hd) τ hx)
        have hxΓ₀ : x ∈ Γ₀.live := (LftCtx.mem_extend_live hxl).resolve_right hxβ
        rw [LftCtx.substDead_of_not_dead hd, Option.map_some, hσ''ne x hxγ'', hσ'Γ₀ x hxβ,
          LftCtx.substDead_of_not_dead (by rw [LftDead.some_iff, not_not]; exact hxΓ₀)]
  rw [heq] at hcol
  exact hcol

/-! ### Moving to `Γ.freshBelow γ` away from `γ` -/

/-- Moving `γ` (dead in `Γ`) away to a lifetime `γ'` dead in `Γ.freshBelow γ` maps `Γ` into
    `Γ.freshBelow γ`. -/
theorem LftMorph.freshBelow_away {Γ : LftCtx} {γ γ' : Lifetime} (hγ : γ ∉ Γ.live)
    (hγ' : γ' ∉ (Γ.freshBelow γ).live) :
    LftMorph (Option.map (fun x => if x = γ then γ' else x)) Γ (Γ.freshBelow γ) := by
  have hfix : ∀ y ∈ Γ.live, (if y = γ then γ' else y) = y := fun y hy => by
    simp [show y ≠ γ from fun h => hγ (h ▸ hy)]
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨{γ, γ'}, fun x hx => ?_⟩⟩
  · have hv := Γ.liveValid k hk
    simp only [Option.map_some, hfix _ hv.1, hfix _ hv.2]
    exact .assum (Finset.mem_union_left _ hk)
  · by_cases hxγ : x = γ
    · simp only [Option.map_some, hxγ, ite_true]
      exact .dead rfl hγ'
    · simp only [Option.map_some, hxγ, ite_false]
      exact .dead rfl fun hm => (Finset.mem_insert.mp hm).elim hxγ hx
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine ⟨by simp [hx.1], fun a ha => ?_⟩
    rcases a with _ | y
    · simp at ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      by_cases hyγ : y = γ
      · simp only [hyγ, ite_true] at ha
        exact absurd ha.symm hx.2
      · simp only [hyγ, ite_false] at ha
        rw [ha]

/-- Subtyping between types not mentioning `γ` (dead in `Γ`) carries over to
    `Γ.freshBelow γ`. -/
theorem Subtype.freshBelow_of_not_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime}
    (hγ : γ ∉ Γ.live) {a b : Ty} (h : Subtype D Δ Γ ∅ a b) (ha : γ ∉ a.fullLifetimes)
    (hb : γ ∉ b.fullLifetimes) : Subtype D Δ (Γ.freshBelow γ) ∅ a b := by
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (insert γ (Γ.freshBelow γ).live)
  simp only [Finset.mem_insert, not_or] at hγ'
  have hcol := h.collapse (LftMorph.freshBelow_away hγ hγ'.2)
  have hfix : ∀ v : Ty, γ ∉ v.fullLifetimes →
      v.substLifetimes (fun x => if x = γ then γ' else x) = v := fun v hv =>
    Ty.substLifetimes_eq_self fun x hx => by simp [show x ≠ γ from fun h => hv (h ▸ hx)]
  rwa [Finset.image_empty, hfix a ha, hfix b hb] at hcol

/-- Forgettability of a type not mentioning `γ` (dead in `Γ`) carries over to
    `Γ.freshBelow γ`. -/
theorem Forgettable.freshBelow_of_not_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} (hγ : γ ∉ Γ.live) {inside : Bool} {a : Ty}
    (h : Forgettable D Δ Γ ∅ inside a) (ha : γ ∉ a.fullLifetimes) :
    Forgettable D Δ (Γ.freshBelow γ) ∅ inside a := by
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (insert γ (Γ.freshBelow γ).live)
  simp only [Finset.mem_insert, not_or] at hγ'
  have hcol := h.collapse (LftMorph.freshBelow_away hγ hγ'.2)
  rwa [Finset.image_empty, Ty.substLifetimes_eq_self fun x hx => by
    simp [show x ≠ γ from fun h => ha (h ▸ hx)]] at hcol

end BorrowCheck.BC

end
