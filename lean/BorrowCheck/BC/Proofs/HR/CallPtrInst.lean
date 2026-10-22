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
public import BorrowCheck.BC.Proofs.DeepTF.CoreReplaceDead
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.HR.LayoutMapAgree
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.CallableShape
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.AllValidLive

@[expose] public section

namespace BorrowCheck.BC

/-! ### `replace_dead` below a fresh lifetime -/

/-- Replacing the dead lifetimes of `Γ.freshBelow γ` by `γ` is replacing those of `Γ`:
    the only lifetime live in the former and dead in the latter is `γ` itself. -/
theorem LftCtx.substDead_freshBelow_eq {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) :
    (Γ.freshBelow γ).substDead γ = Γ.substDead γ := by
  funext a
  rcases a with _ | x
  · rw [LftCtx.substDead_of_dead .empty, LftCtx.substDead_of_dead .empty]
  · by_cases hx : x = γ
    · subst hx
      rw [LftCtx.substDead_of_dead (.mem hγ), LftCtx.substDead_of_not_dead]
      rw [LftDead.some_iff, not_not]
      exact Finset.mem_insert_self _ _
    · have hiff : LftDead (Γ.freshBelow γ) (some x) ↔ LftDead Γ (some x) := by
        simp only [LftDead.some_iff, LftLive, LftCtx.freshBelow, Finset.mem_insert, hx,
          false_or]
      by_cases hd : LftDead Γ (some x)
      · rw [LftCtx.substDead_of_dead hd, LftCtx.substDead_of_dead (hiff.mpr hd)]
      · rw [LftCtx.substDead_of_not_dead hd, LftCtx.substDead_of_not_dead (mt hiff.mp hd)]

/-- `γ` is below every live lifetime of `Γ.freshBelow γ`. -/
theorem LftCtx.freshBelow_le_live (Γ : LftCtx) (γ : Lifetime) {l : Lifetime}
    (hl : l ∈ (Γ.freshBelow γ).live) : LftLe (Γ.freshBelow γ) (some γ) (some l) := by
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact .refl rfl
  · exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))

/-! ### Instantiating a list of lifetimes -/

/-- `{β⃗ ↦ α⃗}` on lifetimes (the identity outside `β⃗`). Proof-only. -/
noncomputable def Lifetime.instList (βs αs : List Lifetime) (x : Lifetime) : Lifetime :=
  if x ∈ βs then (αs[βs.idxOf x]?).getD x else x

theorem Lifetime.instList_of_not_mem {βs αs : List Lifetime} {x : Lifetime} (hx : x ∉ βs) :
    Lifetime.instList βs αs x = x := by
  simp [Lifetime.instList, hx]

theorem Lifetime.instList_map {βs αs : List Lifetime} (hnd : βs.Nodup)
    (hlen : βs.length = αs.length) : βs.map (Lifetime.instList βs αs) = αs := by
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  simp only [List.getElem_map, Lifetime.instList, List.getElem_mem, if_true,
    hnd.idxOf_getElem, List.getElem?_eq_getElem h₂, Option.getD_some]

theorem Lifetime.instList_mem {βs αs : List Lifetime} (hlen : βs.length = αs.length)
    {x : Lifetime} (hx : x ∈ βs) : Lifetime.instList βs αs x ∈ αs := by
  have hi : βs.idxOf x < αs.length := hlen ▸ List.idxOf_lt_length_of_mem hx
  simp only [Lifetime.instList, hx, if_true, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

/-! ### Morphisms out of opened and extended contexts -/

open Classical in
/-- **Instantiating an opened binder.** A map sending the stored constraints of `Γ` to
    orderings of `Ξ'`, its dead lifetimes outside `β⃗` to dead ones, and under which `Ξ'`
    satisfies the opened constraints `E`, is a morphism out of `Γ ∪ {β⃗, E}`: the
    constraints `E` add orderings that `Ξ'` satisfies, and a lifetime killed by a
    constraint with a dead longer end is mapped below a dead lifetime. -/
theorem LftMorph.extend_inst {c : Option Lifetime → Option Lifetime} {Γ Ξ' : LftCtx}
    {βs : List Lifetime} {E : List LftOptConstraint}
    (hle : ∀ k ∈ Γ.constraints, LftLe Ξ' (c (some k.shorter)) (c (some k.longer)))
    (hdead : ∀ x, x ∉ Γ.live → x ∉ βs → LftDead Ξ' (c (some x)))
    (hnone : c Option.none = Option.none)
    (hcofin : ∃ S : Finset Lifetime, ∀ x, x ∉ S → LftMorph.FreshFor c x)
    (hsat : Ξ'.SatisfiesList (E.map (optMap c))) :
    LftMorph c (Γ.extend βs E) Ξ' := by
  have hsat' : ∀ e ∈ E, LftLe Ξ' (c e.shorter) (c e.longer) :=
    fun e he => hsat (optMap c e) (List.mem_map_of_mem he)
  have hm : LftMorph c (Γ.extendPre βs E) Ξ' := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, hnone, hcofin⟩
    · obtain ⟨u, v⟩ := k
      rcases LftCtx.mem_extendPre_constraints hk with hk | ⟨⟨e, he, hu, hv⟩, -⟩
      · exact hle _ hk
      · have h := hsat' e he
        rw [hu, hv] at h
        exact h
    · have hx' : x ∉ Γ.live ∧ x ∉ βs := by
        rw [LftLive, LftCtx.mem_extendPre_live, not_or] at hx
        exact hx
      exact hdead x hx'.1 hx'.2
  rw [LftCtx.extend_eq_killSet]
  refine hm.killSet (fun k hk => ?_)
  obtain ⟨-, e, he, hs, hd⟩ := LftCtx.mem_extendKilled.mp hk
  have h := hsat' e he
  rw [hs] at h
  exact LftDead.leDead (hm.lftDead hd) h

/-- **Opening a fresh lifetime below the live ones, mapped to a given lifetime.** A
    morphism `σ` out of `Ξ` extends to `Ξ.freshBelow g`, sending `g` (fresh for `Ξ`) to a
    lifetime `γ` below the images of the live lifetimes of `Ξ`. -/
theorem LftMorph.freshBelow_update {σ : Lifetime → Lifetime} {Ξ Ξ' : LftCtx} {g γ : Lifetime}
    (h : LftMorph (Option.map σ) Ξ Ξ') (hg : g ∉ Ξ.lifetimes)
    (hbelow : ∀ l ∈ Ξ.live, LftLe Ξ' (some γ) (some (σ l))) :
    LftMorph (Option.map (Function.update σ g γ)) (Ξ.freshBelow g) Ξ' := by
  have hgl : g ∉ Ξ.live := fun hl => hg (by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl))
  have hgc : ∀ k ∈ Ξ.constraints, k.shorter ≠ g ∧ k.longer ≠ g := by
    intro k hk
    have hv := Ξ.liveValid k hk
    exact ⟨fun he => hgl (he ▸ hv.1), fun he => hgl (he ▸ hv.2)⟩
  have hupd : ∀ x, x ≠ g → Function.update σ g γ x = σ x :=
    fun x hx => Function.update_of_ne hx _ _
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ?_⟩
  · rcases Finset.mem_union.mp hk with hk | hk
    · simp only [Option.map_some, hupd _ (hgc k hk).1, hupd _ (hgc k hk).2]
      simpa only [Option.map_some] using h.le k hk
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      have hlg : l ≠ g := fun he => hgl (he ▸ hl)
      simp only [Option.map_some, Function.update_self, hupd _ hlg]
      exact hbelow l hl
  · have hxg : x ≠ g := fun he => hx (he ▸ Finset.mem_insert_self _ _)
    have hxΞ : ¬ LftLive Ξ x := fun hl => hx (Finset.mem_insert_of_mem hl)
    simpa only [Option.map_some, hupd _ hxg] using h.dead x hxΞ
  · obtain ⟨S, hS⟩ := h.cofin
    refine ⟨insert g (insert γ S), fun x hx => ?_⟩
    simp only [Finset.mem_insert, not_or] at hx
    obtain ⟨hxg, hxγ, hxS⟩ := hx
    refine ⟨?_, fun a ha => ?_⟩
    · simpa only [Option.map_some, hupd _ hxg] using (hS x hxS).1
    · rcases a with _ | a
      · simp at ha
      · by_cases hag : a = g
        · subst hag
          simp only [Option.map_some, Function.update_self, Option.some.injEq] at ha
          exact absurd ha.symm hxγ
        · simp only [Option.map_some, hupd _ hag] at ha
          exact (hS x hxS).2 (some a) (by simpa only [Option.map_some] using ha)

open Classical in
/-- `g ↦ ∅`, the identity elsewhere. Proof-only. -/
noncomputable def Lifetime.dropOne (g : Lifetime) (a : Option Lifetime) : Option Lifetime :=
  if a = some g then none else a

/-- **Forgetting a fresh lifetime below the live ones.** Sending `g` to `∅` maps
    `Ξ.freshBelow g` into `Ξ`. -/
theorem LftMorph.freshBelow_drop {Ξ : LftCtx} {g : Lifetime} (hg : g ∉ Ξ.lifetimes) :
    LftMorph (Lifetime.dropOne g) (Ξ.freshBelow g) Ξ := by
  have hgl : g ∉ Ξ.live := fun hl => hg (by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl))
  have hne : ∀ x, x ≠ g → Lifetime.dropOne g (some x) = some x := by
    intro x hx
    simp [Lifetime.dropOne, hx]
  refine ⟨fun k hk => ?_, fun x hx => ?_, by simp [Lifetime.dropOne], ?_⟩
  · rcases Finset.mem_union.mp hk with hk | hk
    · have hv := Ξ.liveValid k hk
      rw [hne _ (fun he => hgl (he ▸ hv.1)), hne _ (fun he => hgl (he ▸ hv.2))]
      exact .assum hk
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
      simp only [Lifetime.dropOne, if_true]
      exact .deadLe .empty
  · have hxg : x ≠ g := fun he => hx (he ▸ Finset.mem_insert_self _ _)
    rw [hne _ hxg]
    exact .mem (fun hl => hx (Finset.mem_insert_of_mem hl))
  · refine ⟨{g}, fun x hx => ⟨hne _ (by simpa using hx), fun a ha => ?_⟩⟩
    by_cases hag : a = some g
    · simp [Lifetime.dropOne, hag] at ha
    · simpa [Lifetime.dropOne, hag] using ha

/-! ### The collapsed components -/

/-- Opening commutes with an arbitrary map of the free lifetimes of constraints. -/
theorem LftVarConstraint.mapFree_openLft_map (g : Option Lifetime → Option Lifetime) (k : Nat)
    (a : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.mapFree g (LftVarConstraint.openLft k a C) =
      LftVarConstraint.openLft k (a.map g) (LftVarConstraint.mapFree g C) := by
  simp only [LftVarConstraint.mapFree, LftVarConstraint.openLft, List.map_map,
    Function.comp_def, LftVar.mapFree_openLft]

/-- **The collapse of an opened, replaced component.** Mapping by `σ` the opening at
    `β⃗` of the image of `X` under `sd` is the opening at `σ(β⃗)` of the image of `X` under
    `σ ∘ sd`. -/
theorem Value.substLifetimes_openBody_mapOpt {σ : Lifetime → Lifetime}
    {sd RD : Option Lifetime → Option Lifetime} (hσ : ∀ a, Option.map σ (sd a) = RD a)
    {βs αs : List Lifetime} (hβ : βs.map σ = αs) (X : Value) :
    ((X.mapOptLifetimes sd).openBody (βs.map some)).substLifetimes σ =
      (X.mapOptLifetimes RD).openBody (αs.map some) := by
  rw [Value.substLifetimes_eq_mapOpt, Value.openBody, Value.mapOptLifetimes_openLft,
    Value.mapOptLifetimes_comp, Value.openBody]
  have hl : (βs.map some).map (Option.map σ) = αs.map some := by
    rw [← hβ]; simp
  rw [hl]
  exact congrArg (fun g => (X.mapOptLifetimes g).openLft 0 (αs.map some)) (funext hσ)

/-- `Value.substLifetimes_openBody_mapOpt` for the opened constraints. -/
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
  rw [LftVarConstraint.openFree, LftVarConstraint.openFree, LftVarConstraint.openBody,
    LftVarConstraint.openBody, ← hl, ← hc, ← LftVarConstraint.mapFree_openLft_map,
    List.map_map]
  conv_rhs => rw [LftVarConstraint.mapFree, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, LftVarConstraint.toFree, LftMorph.optMap,
    LftMorph.toFree_mapFree (g := Option.map σ) rfl]

/-- On constraints whose opening is closed, opening at lifetimes fixed by `g` commutes
    with mapping the free lifetimes by `g` (also when `g` does not fix `∅`). -/
theorem LftVarConstraint.openFree_mapFree_of_closed {g : Option Lifetime → Option Lifetime}
    {βs : List Lifetime} (hβ : (βs.map some).map g = βs.map some) {C : List LftVarConstraint}
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C)) :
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
theorem Value.mapOpt_openBody_closeBody {βs αs : List Lifetime} (hnd : βs.Nodup)
    (hlen : βs.length = αs.length) {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a y, g a = some y → y ∉ βs) (hgα : (αs.map some).map g = αs.map some)
    {Y : Value} (hY : Y.Closed) :
    ((Y.closeBody βs).openBody (αs.map some)).mapOptLifetimes g =
      Y.mapOptLifetimes (Lifetime.instMap βs αs g) := by
  conv_rhs => rw [← Value.openBody_closeBody βs hY]
  rw [Value.openBody, Value.mapOptLifetimes_openLft, Value.openBody,
    Value.mapOptLifetimes_openLft, Lifetime.instMap_map hnd hlen, hgα]
  congr 1
  refine (Value.mapOptLifetimes_congr (Lifetime.instMap_of_not_mem hg (fun _ _ h => by cases h))
    _ fun x hx => Lifetime.instMap_of_not_mem hg (fun β hβ he => ?_)).symm
  cases he
  exact Value.not_mem_allLifetimes_closeLft hβ Y 0 hx

/-- The signature side of the collapse on the constraints: the instantiated constraints
    closed at the signature binders `β⃗`, mapped by `g` and opened at `α⃗`, are the
    constraints mapped by `{β⃗ ↦ α⃗}` after `g`. -/
theorem LftOptConstraint.openFree_mapFree_closeBody {βs αs : List Lifetime} (hnd : βs.Nodup)
    (hlen : βs.length = αs.length) {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a y, g a = some y → y ∉ βs) (E : List LftOptConstraint) :
    LftVarConstraint.openFree (αs.map some)
        (LftVarConstraint.mapFree g (LftOptConstraint.closeBody βs E)) =
      E.map (LftMorph.optMap (Lifetime.instMap βs αs g)) := by
  have hend : ∀ e : Option Lifetime,
      LftVar.toFree? ((LftVar.mapFree g ((LftVar.ofOpt e).map (LftVar.closeLft 0 βs))).bind
        (LftVar.openLft 0 (αs.map some))) = Lifetime.instMap βs αs g e := by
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
        simp only [LftVar.ofOpt, Option.map_some, LftVar.closeLft, hidx, LftVar.mapFree,
          Option.bind_some, LftVar.openLft, if_true, List.getElem?_map,
          List.getElem?_eq_getElem hi, Option.map_some, LftVar.toFree?, Lifetime.instMap,
          Lifetime.fixOn, hx, Lifetime.instList, hix, Option.getD_some]
      · rw [Lifetime.instMap_of_not_mem hg (fun β hβ he => hx (by cases he; exact hβ))]
        have hidx : βs.idxOf? x = none := List.idxOf?_eq_none_iff.mpr hx
        simp only [LftVar.ofOpt, Option.map_some, LftVar.closeLft, hidx, LftVar.mapFree]
        rcases g (some x) with _ | y
        · rfl
        · rfl
  rw [LftVarConstraint.openFree, LftVarConstraint.openBody, LftOptConstraint.closeBody,
    LftVarConstraint.closeBody, LftVarConstraint.mapFree, LftVarConstraint.closeLft,
    LftVarConstraint.openLft]
  simp only [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, LftVarConstraint.toFree, LftOptConstraint.toVar,
    LftMorph.optMap, hend]

/-- Mapping the lifetimes of an instantiated signature type of a well-formed function is
    instantiating it at the mapped arguments. -/
theorem FunDecl.substDecl_mapOpt {D : DeclCtx} {f_d : FunDecl} (hwf : f_d.WellFormed D)
    {τ : Value} (hτ : τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output]) {κs : List (Option Lifetime)}
    (hκ : κs.length = f_d.lifetimes.length) (τs : List Value)
    (g : Option Lifetime → Option Lifetime) :
    (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).mapOptLifetimes g =
      τ.substDecl f_d.binders ((κs.map g).map LftVar.ofOpt) (τs.map (Value.mapOptLifetimes g)) := by
  obtain ⟨-, -, -, -, hsig, -, -, -, -, -, -, hne, -⟩ := hwf
  have hS : τ.allLifetimes ⊆ f_d.binders.boundLifetimes := by
    intro x hx
    have := (hsig τ hτ).1 hx
    simpa [TypeDecl.boundLifetimes, FunDecl.binders, List.map_map, Function.comp_def] using this
  refine Value.substDecl_mapOpt g τ (hne τ hτ) hS (fun x hx => ?_) (fun a => ?_)
  · rw [TypeDecl.lftArg_map_of_bound (LftVar.mapFree g)
      (by simpa [FunDecl.binders] using hκ) hx]
    congr 1
    simp [List.map_map, Function.comp_def, LftVar.mapFree_ofOpt]
  · rw [TypeDecl.tyArg_map_ext]
    cases f_d.binders.tyArg τs a with
    | none => simp [Value.mapOptLifetimes]
    | some v => simp

/-! ### Components of well-formed function pointers -/

/-- Opening the constraints of a function pointer at any lifetimes of the right number,
    after mapping their free lifetimes, keeps them closed. -/
theorem LftVarConstraint.closed_openBody_mapFree {bs bs' : List Lifetime}
    (hlen : bs'.length = bs.length) (g : Option Lifetime → Option Lifetime)
    {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody (bs.map some) C)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (bs'.map some)
      (LftVarConstraint.mapFree g C)) := by
  have h₁ := (LftVarConstraint.closed_mapFree_iff g _).mpr h
  rw [LftVarConstraint.openBody, LftVarConstraint.mapFree_openLft_map] at h₁
  exact (LftVarConstraint.closed_openLft_congr (by simp [hlen]) _).mp h₁

/-- The components of a well-formed function pointer, opened at lifetimes of the right
    number and mapped, are well formed and `callable`. -/
theorem Value.WellFormed.fnPtr_components {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (hw : (Value.fnPtr n C τs τ).WellFormed D Δ) {αs : List Lifetime} (hαlen : αs.length = n)
    (g : Option Lifetime → Option Lifetime) :
    (∀ k (hk : k < τs.length),
      ((τs[k].openBody (αs.map some)).mapOptLifetimes g).WellFormed D Δ ∧
        ((τs[k].openBody (αs.map some)).mapOptLifetimes g).Callable D Δ) ∧
      ((τ.openBody (αs.map some)).mapOptLifetimes g).WellFormed D Δ ∧
        ((τ.openBody (αs.map some)).mapOptLifetimes g).Callable D Δ := by
  obtain ⟨-, hwτs, hwτ⟩ := hw.fnPtr_at hD hαlen
  have hc := (Value.WellFormed.fnPtr_iff.mp hw).1
  obtain ⟨hcτs, hcτ⟩ := hc.fnPtr_open hαlen
  exact ⟨fun k hk => ⟨Value.wellFormed_mapOptLifetimes hD g (hwτs _ (List.getElem_mem hk)),
    (hcτs k hk).mapOpt g⟩, Value.wellFormed_mapOptLifetimes hD g hwτ, hcτ.mapOpt g⟩

/-- **Shared subtyping between `callable`, well-formed types is regular subtyping**
    (`SharedSubtype.toSharedDTF`, `SharedDTF.toSubtypeDTFC`). -/
theorem SharedSubtype.toSubtypeC {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (h : SharedSubtype D Δ Γ a b) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) (Α : LftSet) :
    Subtype D Δ Γ Α a b :=
  (SharedDTF.toSubtypeDTFC hD (SharedSubtype.toSharedDTF hD h hwa (hwb.closed _)) hca hcb hwa
    hwb Α).toSubtype

/-- A type with all its lifetimes live in `Γ` is layout equivalent to (hence a subtype and
    a supertype of) its `replace_dead` instance in `Γ.freshBelow γ`. -/
theorem Value.subtype_replaceDead_of_allLive {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime} {τ : Value} (hw : τ.WellFormed D Δ)
    (hl : τ.AllLiveLifetimes Γ) (Ξ : LftCtx) (Α : LftSet) :
    Subtype D Δ Ξ Α τ (τ.mapOptLifetimes ((Γ.freshBelow γ).substDead γ)) ∧
      Subtype D Δ Ξ Α (τ.mapOptLifetimes ((Γ.freshBelow γ).substDead γ)) τ := by
  have hagree : ∀ x ∈ τ.lifetimes,
      (fun a => a) (some x) = (Γ.freshBelow γ).substDead γ (some x) := by
    intro x hx
    have hxl := Value.lifetimes_allLive (Value.AllLiveLifetimes.allValid τ hl) x hx
    rw [LftCtx.substDead_of_not_dead]
    rw [LftDead.some_iff, not_not]
    exact Finset.mem_insert_of_mem hxl
  have he := Value.layoutEquivalent_mapOptLifetimes_agree hD τ (fun a => a)
    ((Γ.freshBelow γ).substDead γ) Γ hw.toL hw.closed hagree (Or.inr hl)
  rw [Value.mapOptLifetimes_id'] at he
  exact he.subtype hD Δ Ξ Α hw (Value.wellFormed_mapOptLifetimes hD _ hw)

/-- **F-open, both cases.** A shared subtyping between two function pointers, the target
    well formed, gives the opened premises of a function-pointer step at every fresh `γ₂`
    and opening lifetimes `β⃗₂`: when it is reflexive, they hold by reflexivity. -/
theorem SharedSubtype.fnPremAt_of {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ (.fnPtr n C τs τ) (.fnPtr n' C' τs' τ'))
    (hw' : (Value.fnPtr n' C' τs' τ').WellFormed D Δ) {γ₂ : Lifetime}
    (hγ₂ : γ₂ ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes) {βs₂ : List Lifetime}
    (hβ₂ : Fresh n' βs₂ ((Γ.freshBelow γ₂).lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n' C' τs' τ').allLifetimes)) :
    n = n' ∧ FnPremAt (SharedR D Δ) (Γ.freshBelow γ₂) βs₂
      (LftVarConstraint.mapFree (Γ.substDead γ₂) C)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ₂))) (τ.mapOptLifetimes (Γ.substDead γ₂))
      (LftVarConstraint.mapFree (Γ.substDead γ₂) C')
      (τs'.map (Value.mapOptLifetimes (Γ.substDead γ₂)))
      (τ'.mapOptLifetimes (Γ.substDead γ₂)) := by
  rcases SharedSubtype.fnPtr_open_at h with heq | ⟨hn, hall⟩
  · simp only [Value.fnPtr.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    have hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs₂.map some)
        (LftVarConstraint.mapFree (Γ.substDead γ₂) C)) := by
      obtain ⟨-, βs, hlen, hC, -⟩ := Value.WellFormed.fnPtr_iff.mp hw'
      exact LftVarConstraint.closed_openBody_mapFree (hβ₂.1.trans hlen.symm) _ hC
    exact ⟨rfl, rfl, hcl, hcl, LftCtx.extend_satisfiesList_self _ _ _,
      fun k hk => .refl rfl, .refl rfl⟩
  · subst hn
    exact ⟨rfl, hall γ₂ hγ₂ βs₂ hβ₂⟩

/-! ### The collapse at the lifetimes of a call -/

/-- **A call through a function pointer above a signature is a call of the function.**
    Let the function-pointer type `fn<n>(τ⃗) → τ_out where C` be a shared supertype, in
    `Γ_0 = Γ.freshBelow γ`, of the signature of `f` at the arguments `κ^?⃗`, `τ⃗_v`, the
    binders `β⃗`, and let it be called at live lifetimes `α⃗` of `Γ` satisfying `open(α⃗, C)`,
    the opened components `τ'_k`, `τ'_out` having all their lifetimes live. Then, in `Γ_0`,
    with `lγ = κ^?⃗` instantiated by `{β⃗ ↦ α⃗}` after `replace_dead(Γ_0, γ, ·)` and
    `τs_i = replace_dead(Γ_0, γ, τ⃗_v)`: the constraints of `f` hold at `lγ`, each `τ'_k` is a
    subtype of the instantiated input and the instantiated output a subtype of `τ'_out`. -/
theorem FunDecl.callPtr_collapse {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {βs : List Lifetime} {κs : List (Option Lifetime)} {τs_v : List Value} {n₀ : Nat}
    (hβ : Fresh n₀ βs ((Γ.freshBelow γ).lifetimes ∪ Values.allLifetimes τs_v))
    (hκ : κs.length = f_d.lifetimes.length) (hτlen : τs_v.length = f_d.typeVars.length)
    (hwτs : ∀ τ ∈ τs_v, τ.WellFormed D Δ) (hcτs : ∀ τ ∈ τs_v, τ.Callable D Δ)
    (hcsig : (f_d.sig βs κs τs_v).Callable D Δ)
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ_out : Value}
    (hpin : SharedSubtype D Δ (Γ.freshBelow γ) (f_d.sig βs κs τs_v) (.fnPtr n C τs τ_out))
    (hwV : (Value.fnPtr n C τs τ_out).WellFormed D Δ)
    {αs : List Lifetime} (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.openBody (αs.map some) C))
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hlivek : ∀ τ ∈ τs, (τ.openBody (αs.map some)).AllLiveLifetimes Γ)
    (hliveout : (τ_out.openBody (αs.map some)).AllLiveLifetimes Γ) :
    ∃ lγ : List Lifetime, lγ.length = f_d.lifetimes.length ∧
      (∀ α ∈ lγ, LftLive (Γ.freshBelow γ) α) ∧
      f_d.inputs.length = τs.length ∧
      (∀ c ∈ f_d.lifetimeConstraints, LftLe (Γ.freshBelow γ)
        (f_d.lftSubst lγ c.shorter) (f_d.lftSubst lγ c.longer)) ∧
      (∀ k (hk : k < τs.length) x τ_k, f_d.inputs[k]? = some (x, τ_k) →
        Subtype D Δ (Γ.freshBelow γ) ∅ (τs[k].openBody (αs.map some))
          (Value.substFunDecl f_d lγ (τs_v.map (Value.replaceDead (Γ.freshBelow γ) γ)) τ_k)) ∧
      (Value.substFunDecl f_d lγ (τs_v.map (Value.replaceDead (Γ.freshBelow γ) γ))
        f_d.output).WellFormed D Δ ∧
      Subtype D Δ (Γ.freshBelow γ) ∅
        (Value.substFunDecl f_d lγ (τs_v.map (Value.replaceDead (Γ.freshBelow γ) γ))
          f_d.output)
        (τ_out.openBody (αs.map some)) := by
  set Γ₀ := Γ.freshBelow γ with hΓ₀
  set RD := Γ₀.substDead γ with hRD
  have hwf := hD.2 f f_d hf
  -- `replace_dead(Γ_0, γ, ·)`
  have hRDΓ : Γ.substDead γ = RD := (LftCtx.substDead_freshBelow_eq hγ).symm
  have hRDlive : ∀ a y, RD a = some y → y ∈ Γ₀.live := by
    intro a y hy
    obtain ⟨l, hl, hlive⟩ := Γ.substDead_live_freshBelow γ a
    rw [hRDΓ, hy] at hl
    cases hl
    exact hlive
  have hΓ₀lt : ∀ y ∈ Γ₀.live, y ∈ Γ₀.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hy)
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
    (p.2.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).closeBody βs) with hins
  set out := (f_d.output.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).closeBody βs
    with hout
  set Csig := LftOptConstraint.closeBody βs (f_d.instConstraints κs) with hCsig
  have hsigeq : f_d.sig βs κs τs_v = .fnPtr βs.length Csig ins out := rfl
  have hwsig := FunDecl.sig_wellFormed hD hf βs κs hτlen hwτs hcτs hcsig
  rw [hsigeq] at hpin hwsig
  -- F-open at fresh `γ₂`, `β⃗₂`
  set V := Value.fnPtr n C τs τ_out with hV
  set sig := Value.fnPtr βs.length Csig ins out with hsig
  obtain ⟨γ₂, hγ₂⟩ := Lifetime.exists_fresh
    (Γ₀.lifetimes ∪ sig.allLifetimes ∪ V.allLifetimes ∪ αs.toFinset)
  obtain ⟨βs₂, hβs₂⟩ := Fresh.exists
    ((Γ₀.freshBelow γ₂).lifetimes ∪ sig.allLifetimes ∪ V.allLifetimes ∪ αs.toFinset) n
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂
  obtain ⟨⟨⟨hγ₂Γ₀, hγ₂sig⟩, hγ₂V⟩, hγ₂α⟩ := hγ₂
  obtain ⟨hn, hlen, hcl', hcl, hsatsig, hargs, hret⟩ := SharedSubtype.fnPremAt_of hpin hwV
    (γ₂ := γ₂) (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ₂Γ₀, hγ₂sig⟩, hγ₂V⟩)
    (βs₂ := βs₂) (hβs₂.mono (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto))
  have hlenβα : βs.length = αs.length := hn.trans hαlen.symm
  -- the collapse `σ = {β⃗₂ ↦ α⃗, γ₂ ↦ γ}`
  have hβ₂lt : ∀ b ∈ βs₂, b ∉ Γ₀.lifetimes ∧ b ≠ γ₂ ∧ b ∉ αs := by
    intro b hb
    have hb' := hβs₂.not_mem hb
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hb'
    obtain ⟨⟨⟨hbΓ, -⟩, -⟩, hbα⟩ := hb'
    exact ⟨fun h => hbΓ (LftCtx.lifetimes_subset_freshBelow Γ₀ γ₂ h),
      fun h => hbΓ (h ▸ LftCtx.mem_lifetimes_freshBelow Γ₀ γ₂), hbα⟩
  set sd₂ := Γ₀.substDead γ₂ with hsd₂
  set σ : Lifetime → Lifetime := fun x => if x = γ₂ then γ else Lifetime.instList βs₂ αs x
    with hσ
  have hσfix : ∀ y ∈ Γ₀.live, σ y = y := by
    intro y hy
    have hyγ₂ : y ≠ γ₂ := fun h => hγ₂Γ₀ (h ▸ hΓ₀lt y hy)
    have hyβ : y ∉ βs₂ := fun h => (hβ₂lt y h).1 (hΓ₀lt y hy)
    simp only [σ, hyγ₂, if_false, Lifetime.instList_of_not_mem hyβ]
  have hσsd : ∀ a, Option.map σ (sd₂ a) = RD a := by
    intro a
    show Option.map σ (Γ₀.substDead γ₂ a) = Γ₀.substDead γ a
    by_cases hd : LftDead Γ₀ a
    · rw [LftCtx.substDead_of_dead hd, LftCtx.substDead_of_dead hd]
      simp [σ]
    · rw [LftCtx.substDead_of_not_dead hd, LftCtx.substDead_of_not_dead hd]
      rcases a with _ | y
      · exact absurd .empty hd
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
        simp only [Option.map_some, hσfix l hl, σ, if_true]
        exact LftCtx.freshBelow_le_live Γ γ hl
    · have hxγ₂ : x ≠ γ₂ := fun h => hx (h ▸ Finset.mem_insert_self _ _)
      have hxΓ₀ : x ∉ Γ₀.live := fun h => hx (Finset.mem_insert_of_mem h)
      simp only [Option.map_some, σ, hxγ₂, if_false, Lifetime.instList_of_not_mem hxβ]
      exact .mem hxΓ₀
    · refine ⟨insert γ₂ (insert γ (βs₂.toFinset ∪ αs.toFinset)), fun x hx => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, not_or] at hx
      obtain ⟨hxγ₂, hxγ, hxβ, hxα⟩ := hx
      have hσx : σ x = x := by simp [σ, hxγ₂, Lifetime.instList_of_not_mem hxβ]
      refine ⟨by simp [hσx], fun a ha => ?_⟩
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hyγ₂ : y = γ₂
        · simp only [σ, hyγ₂, if_true] at ha
          exact absurd ha.symm hxγ
        · by_cases hyβ : y ∈ βs₂
          · simp only [σ, hyγ₂, if_false] at ha
            exact absurd (ha ▸ Lifetime.instList_mem (hβs₂.1.trans hαlen.symm) hyβ) hxα
          · simp only [σ, hyγ₂, if_false, Lifetime.instList_of_not_mem hyβ] at ha
            rw [ha]
    · rw [LftVarConstraint.openFree_mapFree_collapse hσsd hσβ,
        LftVarConstraint.openFree_mapFree_of_closed hRDα hclosed]
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      have h := LftMorph.lftLe_substDead (Ξ' := Γ) (Ξ'' := Γ₀) (γ := γ) (subset_refl _)
        (hsat e₀ he₀)
      rw [hRDΓ] at h
      exact h
  -- the collapsed components
  have hcol : ∀ X : Value, ((X.mapOptLifetimes sd₂).openBody (βs₂.map some)).substLifetimes σ =
      (X.openBody (αs.map some)).mapOptLifetimes RD := by
    intro X
    rw [Value.substLifetimes_openBody_mapOpt hσsd hσβ, Value.openBody, Value.openBody,
      Value.mapOptLifetimes_openLft, hRDα]
  -- the instantiation `{β⃗ ↦ α⃗}` after `replace_dead(Γ_0, γ, ·)`, and `lγ`
  have hRDsome : ∀ a, ∃ y, RD a = some y := by
    intro a
    by_cases hd : LftDead Γ₀ a
    · exact ⟨γ, LftCtx.substDead_of_dead hd⟩
    · rcases a with _ | y
      · exact absurd .empty hd
      · exact ⟨y, LftCtx.substDead_of_not_dead hd⟩
  set hI := Lifetime.instMap βs αs RD with hhI
  have hIlive : ∀ κ y, hI κ = some y → y ∈ Γ₀.live := by
    have hout : ∀ a y, (RD a).map (Lifetime.instList βs αs) = some y → y ∈ Γ₀.live := by
      intro a y hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hy
      rw [Lifetime.instList_of_not_mem (hRDβ a z hz)]
      exact hRDlive a z hz
    intro κ y hy
    simp only [hI, Lifetime.instMap] at hy
    rcases κ with _ | b
    · exact hout _ y hy
    · by_cases hb : b ∈ βs
      · simp only [Lifetime.fixOn, hb, if_true, Option.map_some, Option.some.injEq] at hy
        rw [← hy]
        exact hαΓ₀ _ (Lifetime.instList_mem hlenβα hb)
      · rw [Lifetime.fixOn_of_not_mem RD hb] at hy
        exact hout _ y hy
  have hIsome : ∀ κ, ∃ y, hI κ = some y := by
    intro κ
    simp only [hI, Lifetime.instMap]
    rcases κ with _ | b
    · obtain ⟨y, hy⟩ := hRDsome none
      exact ⟨_, by rw [Lifetime.fixOn_none, hy, Option.map_some]⟩
    · by_cases hb : b ∈ βs
      · exact ⟨_, by simp only [Lifetime.fixOn, hb, if_true, Option.map_some]; rfl⟩
      · obtain ⟨y, hy⟩ := hRDsome (some b)
        exact ⟨_, by rw [Lifetime.fixOn_of_not_mem RD hb, hy, Option.map_some]⟩
  set lγ := κs.map (fun κ => (hI κ).getD γ) with hlγdef
  have hlγ : κs.map hI = lγ.map some := by
    rw [hlγdef, List.map_map]
    refine List.map_congr_left fun κ _ => ?_
    obtain ⟨y, hy⟩ := hIsome κ
    simp [hy]
  have hτsi : τs_v.map (Value.mapOptLifetimes hI) = τs_v.map (Value.replaceDead Γ₀ γ) := by
    refine List.map_congr_left fun τ hτ => ?_
    refine Value.mapOptLifetimes_congr (Lifetime.instMap_of_not_mem hRDβ (fun _ _ h => by cases h))
      τ fun x hx => Lifetime.instMap_of_not_mem hRDβ (fun β hβ' he => ?_)
    cases he
    exact hβ.not_mem hβ' (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hτ hx))
  have hsigcomp : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (((τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).closeBody βs).openBody
        (αs.map some)).mapOptLifetimes RD =
        Value.substFunDecl f_d lγ (τs_v.map (Value.replaceDead Γ₀ γ)) τ := by
    intro τ hτ
    have hτc : τ.Closed := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hwfτ, -⟩ := hwf
      refine (hwfτ τ ?_).closed
      simp only [List.map_append, List.mem_append, List.mem_singleton] at hτ ⊢
      tauto
    have hY : (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).Closed :=
      Value.LC_substDecl τ [] _ _ hτc (by simp)
        (Values.LC_iff.mpr fun v hv => (hwτs v hv).closed)
    rw [Value.mapOpt_openBody_closeBody hβnd hlenβα hRDβ hRDα hY,
      FunDecl.substDecl_mapOpt hwf hτ hκ τs_v hI, hlγ, hτsi]
    simp only [Value.substFunDecl, List.map_map]
    rfl
  -- the conclusions
  have hwsigc := Value.WellFormed.fnPtr_components hD hwsig (αs := αs) hlenβα.symm RD
  have hwVc := Value.WellFormed.fnPtr_components hD hwV hαlen RD
  obtain ⟨-, hwτs', hwτout'⟩ := hwV.fnPtr_at hD hαlen
  have hinlen : f_d.inputs.length = τs.length := by simpa [hins] using hlen
  have hmemsig : ∀ x τ_k, (x, τ_k) ∈ f_d.inputs →
      τ_k ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
    fun x τ_k h => List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ_k), h, rfl⟩)
  have houtsig : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hwout : (Value.substFunDecl f_d lγ (τs_v.map (Value.replaceDead Γ₀ γ))
      f_d.output).WellFormed D Δ := by
    have h := hwsigc.2.1
    rw [hout, hsigcomp _ houtsig] at h
    exact h
  refine ⟨lγ, by simp [hlγdef, hκ], fun α hα => ?_, hinlen, fun c hc => ?_,
    fun k hk x τ_k hget => ?_, hwout, ?_⟩
  · obtain ⟨κ, -, rfl⟩ := List.mem_map.mp hα
    obtain ⟨y, hy⟩ := hIsome κ
    rw [hy, Option.getD_some]
    exact hIlive κ y hy
  · have hsatΓ₀ : Γ₀.SatisfiesList ((LftVarConstraint.openFree (βs₂.map some)
        (LftVarConstraint.mapFree sd₂ Csig)).map (LftMorph.optMap (Option.map σ))) := by
      intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact hmorph.lftLe (hsatsig e' he')
    rw [LftVarConstraint.openFree_mapFree_collapse hσsd hσβ, hCsig,
      LftOptConstraint.openFree_mapFree_closeBody hβnd hlenβα hRDβ] at hsatΓ₀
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
    have hinsk : ins[k] = (τ_k.substDecl f_d.binders (κs.map LftVar.ofOpt) τs_v).closeBody βs := by
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [hins, List.getElem_map, heq]
    have hmem := hmemsig x τ_k (List.mem_of_getElem? hget)
    have hcoll : SharedSubtype D Δ Γ₀
        (((τs.map (Value.mapOptLifetimes sd₂))[k]'(by simpa using hk)).openBody
          (βs₂.map some) |>.substLifetimes σ)
        (((ins.map (Value.mapOptLifetimes sd₂))[k]'(by simpa using hk')).openBody
          (βs₂.map some) |>.substLifetimes σ) :=
      (hargs k (by simpa using hk')).collapse hmorph
    simp only [List.getElem_map] at hcoll
    rw [hcol, hcol, hinsk, hsigcomp τ_k hmem] at hcoll
    obtain ⟨hwr, hcr⟩ := hwsigc.1 k hk'
    rw [hinsk, hsigcomp τ_k hmem] at hwr hcr
    exact .transRule (Value.subtype_replaceDead_of_allLive hD (hwτs' _ (List.getElem_mem hk))
      (hlivek _ (List.getElem_mem hk)) Γ₀ ∅).1
      (hcoll.toSubtypeC hD (hwVc.1 k hk).2 hcr (hwVc.1 k hk).1 hwr ∅)
  · have hcoll : SharedSubtype D Δ Γ₀
        (((out.mapOptLifetimes sd₂).openBody (βs₂.map some)).substLifetimes σ)
        (((τ_out.mapOptLifetimes sd₂).openBody (βs₂.map some)).substLifetimes σ) :=
      hret.collapse hmorph
    rw [hcol, hcol, hout, hsigcomp _ houtsig] at hcoll
    have hcl := hwsigc.2.2
    rw [hout, hsigcomp _ houtsig] at hcl
    exact .transRule (hcoll.toSubtypeC hD hcl hwVc.2.2 hwout hwVc.2.1 ∅)
      (Value.subtype_replaceDead_of_allLive hD hwτout' hliveout Γ₀ ∅).2

/-! ### The constraints of the pinned type at the lifetimes of a call -/

/-- An ordering of `Γ` whose shorter end is not `γ` holds in `Γ.freshBelow γ`. -/
theorem LftLe.freshBelow_of_ne {Γ : LftCtx} {γ : Lifetime} {a b : Option Lifetime}
    (h : LftLe Γ a b) (ha : a ≠ some γ) : LftLe (Γ.freshBelow γ) a b := by
  rcases LftLe.dead_or_of_constraints_subset (Γ' := Γ.freshBelow γ)
      Finset.subset_union_left h with hd | h'
  · refine .deadLe ?_
    cases hd with
    | empty => exact .empty
    | @mem x hx =>
        refine .mem fun hm => ?_
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ha rfl
        · exact hx hm
  · exact h'

/-- An optional free lifetime of an opened lifetime is a free lifetime of the lifetime or
    an opening lifetime. -/
theorem LftVar.toFree_openLft_eq_some {v : Option LftVar} {αs : List Lifetime} {x : Lifetime}
    (h : LftVar.toFree? (v.bind (LftVar.openLft 0 (αs.map some))) = some x) :
    x ∈ LftVar.freeLifetimes v ∨ x ∈ αs := by
  rcases v with _ | (y | ⟨d, i⟩)
  · simp [LftVar.toFree?] at h
  · simp only [Option.bind_some, LftVar.openLft, LftVar.toFree?, Option.some.injEq] at h
    subst h
    exact Or.inl (by simp [LftVar.freeLifetimes, LftVar.toFree?])
  · simp only [Option.bind_some, LftVar.openLft] at h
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
      exact .deadLe (LftDead.leDead .empty h)
    · have heb : Ξ.endLft b = b := by simp [LftCtx.endLft, hb]
      rw [heb] at h
      exact h

/-- **The constraints of the pinned type hold at the lifetimes of a call.** If a
    function-pointer type `fn<n₀>(…) where C₀` is a shared subtype, in `Γ.freshBelow γ`, of
    the type `fn<n>(…) where C` called at live lifetimes `α⃗` of `Γ` satisfying
    `open(α⃗, C)` (`C` not mentioning `γ`), then `Γ.freshBelow γ ⊢ open(α⃗, C₀)`: F-open at
    a fresh `γ₂`, `β⃗₂`, the instantiation `{β⃗₂ ↦ α⃗}` into `(Γ.freshBelow γ).freshBelow γ₂`,
    then `γ₂ ↦ ∅` (`LftMorph.freshBelow_drop`), give the constraints with their dead
    lifetimes ended, hence the constraints. -/
theorem SharedSubtype.callPtr_satisfies_source {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) {n₀ n : Nat} {C₀ C : List LftVarConstraint}
    {τs₀ τs : List Value} {τ₀ τ_out : Value}
    (hpin : SharedSubtype D Δ (Γ.freshBelow γ) (.fnPtr n₀ C₀ τs₀ τ₀) (.fnPtr n C τs τ_out))
    (hw₀ : (Value.fnPtr n₀ C₀ τs₀ τ₀).WellFormed D Δ)
    (hwV : (Value.fnPtr n C τs τ_out).WellFormed D Δ)
    {αs : List Lifetime} (hαlen : αs.length = n) (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hclosed : LftVarConstraint.Closed (LftVarConstraint.openBody (αs.map some) C))
    (hsat : Γ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hCγ : γ ∉ LftVarConstraint.lifetimes C) :
    n₀ = n ∧ (Γ.freshBelow γ).SatisfiesList (LftVarConstraint.openFree (αs.map some) C₀) := by
  set Γ₀ := Γ.freshBelow γ with hΓ₀
  set V := Value.fnPtr n C τs τ_out with hV
  set U := Value.fnPtr n₀ C₀ τs₀ τ₀ with hU
  obtain ⟨γ₂, hγ₂⟩ := Lifetime.exists_fresh
    (Γ₀.lifetimes ∪ U.allLifetimes ∪ V.allLifetimes ∪ αs.toFinset)
  obtain ⟨βs₂, hβs₂⟩ := Fresh.exists
    ((Γ₀.freshBelow γ₂).lifetimes ∪ U.allLifetimes ∪ V.allLifetimes ∪ αs.toFinset) n
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hγ₂
  obtain ⟨⟨⟨hγ₂Γ₀, hγ₂U⟩, hγ₂V⟩, hγ₂α⟩ := hγ₂
  obtain ⟨hn, -, -, -, hsat₀, -, -⟩ := SharedSubtype.fnPremAt_of hpin hwV
    (γ₂ := γ₂) (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγ₂Γ₀, hγ₂U⟩, hγ₂V⟩)
    (βs₂ := βs₂) (hβs₂.mono (by intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto))
  refine ⟨hn, ?_⟩
  subst hn
  have hΓ₀lt : ∀ y ∈ Γ₀.live, y ∈ Γ₀.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hy)
  have hβ₂lt : ∀ b ∈ βs₂, b ∉ (Γ₀.freshBelow γ₂).lifetimes ∧ b ∉ αs := by
    intro b hb
    have hb' := hβs₂.not_mem hb
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hb'
    exact ⟨hb'.1.1.1, hb'.2⟩
  set Ξ₂ := Γ₀.freshBelow γ₂ with hΞ₂
  have hΞ₂lt : ∀ y ∈ Ξ₂.live, y ∈ Ξ₂.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hy)
  set sd₂ := Γ₀.substDead γ₂ with hsd₂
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
      exact .mem hx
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
  have hdrop := LftMorph.freshBelow_drop (Ξ := Γ₀) (g := γ₂) hγ₂Γ₀
  -- the constraints `C₀`, with their dead lifetimes ended
  have hcl₀ : LftVarConstraint.Closed (LftVarConstraint.openBody (αs.map some) C₀) :=
    (hw₀.fnPtr_at hD hαlen).1
  have h₁ : Ξ₂.SatisfiesList ((LftVarConstraint.openFree (βs₂.map some)
      (LftVarConstraint.mapFree sd₂ C₀)).map (LftMorph.optMap (Option.map σ₁))) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact hmorph.lftLe (hsat₀ e' he')
  rw [LftVarConstraint.openFree_mapFree_collapse hσ₁sd hσ₁β,
    LftVarConstraint.openFree_mapFree_of_closed hsdα hcl₀] at h₁
  have hKD : ∀ a, Lifetime.dropOne γ₂ (sd₂ a) = Γ₀.endLft a := by
    intro a
    by_cases hd : LftDead Γ₀ a
    · rw [hsd₂, LftCtx.substDead_of_dead hd]
      simp [Lifetime.dropOne, LftCtx.endLft, hd]
    · rw [hsd₂, LftCtx.substDead_of_not_dead hd]
      rcases a with _ | y
      · exact absurd .empty hd
      · have hy : y ∈ Γ₀.live := by rw [LftDead.some_iff, not_not] at hd; exact hd
        have hyγ₂ : y ≠ γ₂ := fun h => hγ₂Γ₀ (h ▸ hΓ₀lt y hy)
        simp [Lifetime.dropOne, LftCtx.endLft, hd, hyγ₂]
  intro e he
  have h₂ := hdrop.lftLe (h₁ _ (List.mem_map_of_mem he))
  simp only [LftMorph.optMap, hKD] at h₂
  exact LftLe.of_endLft h₂

/-! ### The forget clause at the lifetimes of a call -/

/-- The lifetimes of a context are live in it (its frozen lifetimes and the ends of its
    constraints are). -/
theorem LftCtx.mem_live_of_mem_lifetimes {Ξ : LftCtx} {x : Lifetime} (h : x ∈ Ξ.lifetimes) :
    x ∈ Ξ.live := by
  simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union,
    Finset.mem_image] at h
  rcases h with (h | h) | (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
  · exact h
  · exact Ξ.frozenLive h
  · exact (Ξ.liveValid k hk).1
  · exact (Ξ.liveValid k hk).2

/-- **The forget clause at the lifetimes of a call.** The forget clause of the
    function-pointer invariant (*) holds for the `replace_dead` instance
    `τ' = replace_dead(Γ', γ'', τ)` of a type argument in `Γ'_γ''`, with
    `Γ' = Γ_0 ∪ {β⃗', open(β⃗', C₀)}`; at a call at live lifetimes `α⃗` satisfying
    `open(α⃗, C₀)` in `Γ_0 = Γ.freshBelow γ`, the collapse `{β⃗' ↦ α⃗, γ'' ↦ γ}` gives the
    forget clause of the instance `replace_dead(Γ_0, γ, τ)` in `Γ_0`. -/
theorem Forgettable.callPtr_inst {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime}
    {n : Nat} {C₀ : List LftVarConstraint} {αs : List Lifetime} (hαlen : αs.length = n)
    (hαlive : ∀ α ∈ αs, LftLive Γ α)
    (hsat₀ : (Γ.freshBelow γ).SatisfiesList (LftVarConstraint.openFree (αs.map some) C₀))
    {τ : Value} {γ'' : Lifetime} (hγ'' : γ'' ∉ (Γ.freshBelow γ).lifetimes)
    (hγ''τ : γ'' ∉ τ.allLifetimes) {βs' : List Lifetime}
    (hβ' : Fresh n βs' ((Γ.freshBelow γ).lifetimes ∪ {γ''} ∪ LftVarConstraint.lifetimes C₀ ∪
      (Value.replaceDead ((Γ.freshBelow γ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₀)) γ'' τ).allLifetimes))
    (hforg : Forgettable D Δ (((Γ.freshBelow γ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₀)).freshBelow γ'') ∅ false
      (Value.replaceDead ((Γ.freshBelow γ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₀)) γ'' τ)) :
    Forgettable D Δ (Γ.freshBelow γ) ∅ false (Value.replaceDead (Γ.freshBelow γ) γ τ) := by
  set Γ₀ := Γ.freshBelow γ with hΓ₀
  set Γe := Γ₀.extend βs' (LftVarConstraint.openFree (βs'.map some) C₀) with hΓe
  have hβ'lt : ∀ b ∈ βs', b ∉ Γ₀.lifetimes ∧ b ≠ γ'' ∧ b ∉ LftVarConstraint.lifetimes C₀ ∧
      b ∉ (Value.replaceDead Γe γ'' τ).allLifetimes := by
    intro b hb
    have hb' := hβ'.not_mem hb
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hb'
    exact ⟨hb'.1.1.1, hb'.1.1.2, hb'.1.2, hb'.2⟩
  have hΓ₀lt : ∀ y ∈ Γ₀.live, y ∈ Γ₀.lifetimes := fun y hy => by
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hy)
  have hαΓ₀ : ∀ α ∈ αs, α ∈ Γ₀.live := fun α hα => Finset.mem_insert_of_mem (hαlive α hα)
  have hlenβα : βs'.length = αs.length := hβ'.1.trans hαlen.symm
  set σ' := Lifetime.instList βs' αs with hσ'
  have hσ'fix : ∀ y, y ∉ βs' → σ' y = y := fun y hy => Lifetime.instList_of_not_mem hy
  have hσ'live : ∀ y ∈ Γ₀.live, σ' y = y := fun y hy =>
    hσ'fix y (fun h => (hβ'lt y h).1 (hΓ₀lt y hy))
  have hσ'β : βs'.map σ' = αs := Lifetime.instList_map hβ'.2.1 hlenβα
  -- the instantiation `{β⃗' ↦ α⃗}` out of `Γ'`
  have hm₁ : LftMorph (Option.map σ') Γe Γ₀ := by
    refine LftMorph.extend_inst (fun k hk => ?_) (fun x hx hxβ => ?_) rfl ?_ ?_
    · have hv := Γ₀.liveValid k hk
      simp only [Option.map_some, hσ'live _ hv.1, hσ'live _ hv.2]
      exact .assum hk
    · simp only [Option.map_some, hσ'fix x hxβ]
      exact .mem hx
    · refine ⟨βs'.toFinset ∪ αs.toFinset, fun x hx => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
      refine ⟨by simp [hσ'fix x hx.1], fun a ha => ?_⟩
      rcases a with _ | y
      · simp at ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hyβ : y ∈ βs'
        · exact absurd (ha ▸ Lifetime.instList_mem hlenβα hyβ) hx.2
        · rw [hσ'fix y hyβ] at ha
          rw [ha]
    · have hC : LftVarConstraint.mapFree (Option.map σ') C₀ = C₀ := by
        conv_rhs => rw [← LftVarConstraint.mapFree_id C₀]
        refine LftVarConstraint.mapFree_congr (f := Option.map σ') (g := fun a => a) rfl C₀
          fun x hx => ?_
        simp only [Option.map_some, hσ'fix x (fun h => (hβ'lt x h).2.2.1 hx)]
      have h := LftVarConstraint.openFree_mapFree_collapse (σ := σ') (sd := fun a => a)
        (RD := Option.map σ') (fun _ => rfl) hσ'β C₀
      rw [LftVarConstraint.mapFree_id, hC] at h
      rw [h]
      exact hsat₀
  -- `γ'' ↦ γ`
  have hγ''e : γ'' ∉ Γe.lifetimes := by
    intro h
    rcases LftCtx.mem_extend_live (LftCtx.mem_live_of_mem_lifetimes h) with h | h
    · exact hγ'' (hΓ₀lt _ h)
    · exact (hβ'lt γ'' h).2.1 rfl
  have hm₂ := LftMorph.freshBelow_update (γ := γ) hm₁ hγ''e (fun l hl => by
    rcases LftCtx.mem_extend_live hl with hl | hl
    · rw [hσ'live l hl]
      exact LftCtx.freshBelow_le_live Γ γ hl
    · exact LftCtx.freshBelow_le_live Γ γ (hαΓ₀ _ (Lifetime.instList_mem hlenβα hl)))
  have hcol := hforg.collapse hm₂
  rw [Finset.image_empty] at hcol
  set σ'' := Function.update σ' γ'' γ with hσ''
  have hσ''ne : ∀ x, x ≠ γ'' → σ'' x = σ' x := fun x hx => Function.update_of_ne hx _ _
  have heq : (Value.replaceDead Γe γ'' τ).substLifetimes σ'' = Value.replaceDead Γ₀ γ τ := by
    rw [Value.substLifetimes_eq_mapOpt, Value.replaceDead, Value.mapOptLifetimes_comp]
    refine Value.mapOptLifetimes_congr ?_ τ fun x hx => ?_
    · rw [LftCtx.substDead_of_dead .empty, LftCtx.substDead_of_dead .empty]
      simp [σ'']
    · have hxγ'' : x ≠ γ'' := fun h => hγ''τ (h ▸ hx)
      show Option.map σ'' (Γe.substDead γ'' (some x)) = Γ₀.substDead γ (some x)
      by_cases hd : LftDead Γe (some x)
      · rw [LftCtx.substDead_of_dead hd]
        have hxl : x ∉ Γe.live := by cases hd with | mem h => exact h
        have hd' := hm₂.dead x (fun hl => (Finset.mem_insert.mp hl).elim hxγ'' hxl)
        rw [Option.map_some, hσ''ne x hxγ''] at hd'
        have hxβ : x ∉ βs' := by
          intro hxβ
          have := hαΓ₀ _ (Lifetime.instList_mem hlenβα hxβ)
          cases hd' with | mem h => exact h this
        rw [hσ'fix x hxβ] at hd'
        rw [LftCtx.substDead_of_dead hd']
        simp [σ'']
      · have hxl : x ∈ Γe.live := by rw [LftDead.some_iff, not_not] at hd; exact hd
        have hxβ : x ∉ βs' := by
          intro hxβ
          exact (hβ'lt x hxβ).2.2.2 (mem_allLifetimes_mapOpt_of_fix
            (LftCtx.substDead_of_not_dead hd) τ hx)
        have hxΓ₀ : x ∈ Γ₀.live := (LftCtx.mem_extend_live hxl).resolve_right hxβ
        rw [LftCtx.substDead_of_not_dead hd, Option.map_some, hσ''ne x hxγ'', hσ'fix x hxβ,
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
    · simp only [Option.map_some, hxγ, if_true]
      exact .mem hγ'
    · simp only [Option.map_some, hxγ, if_false]
      exact .mem fun hm => (Finset.mem_insert.mp hm).elim hxγ hx
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine ⟨by simp [hx.1], fun a ha => ?_⟩
    rcases a with _ | y
    · simp at ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      by_cases hyγ : y = γ
      · simp only [hyγ, if_true] at ha
        exact absurd ha.symm hx.2
      · simp only [hyγ, if_false] at ha
        rw [ha]

/-- Subtyping between types not mentioning `γ` (dead in `Γ`) carries over to
    `Γ.freshBelow γ`. -/
theorem Subtype.freshBelow_of_not_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γ : Lifetime}
    (hγ : γ ∉ Γ.live) {a b : Value} (h : Subtype D Δ Γ ∅ a b) (ha : γ ∉ a.allLifetimes)
    (hb : γ ∉ b.allLifetimes) : Subtype D Δ (Γ.freshBelow γ) ∅ a b := by
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (insert γ (Γ.freshBelow γ).live)
  simp only [Finset.mem_insert, not_or] at hγ'
  have hcol := h.collapse (LftMorph.freshBelow_away hγ hγ'.2)
  have hfix : ∀ v : Value, γ ∉ v.allLifetimes →
      v.substLifetimes (fun x => if x = γ then γ' else x) = v := fun v hv =>
    Value.substLifetimes_eq_self fun x hx => by simp [show x ≠ γ from fun h => hv (h ▸ hx)]
  rwa [Finset.image_empty, hfix a ha, hfix b hb] at hcol

/-- Forgettability of a type not mentioning `γ` (dead in `Γ`) carries over to
    `Γ.freshBelow γ`. -/
theorem Forgettable.freshBelow_of_not_mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} (hγ : γ ∉ Γ.live) {inside : Bool} {a : Value}
    (h : Forgettable D Δ Γ ∅ inside a) (ha : γ ∉ a.allLifetimes) :
    Forgettable D Δ (Γ.freshBelow γ) ∅ inside a := by
  obtain ⟨γ', hγ'⟩ := Lifetime.exists_fresh (insert γ (Γ.freshBelow γ).live)
  simp only [Finset.mem_insert, not_or] at hγ'
  have hcol := h.collapse (LftMorph.freshBelow_away hγ hγ'.2)
  rwa [Finset.image_empty, Value.substLifetimes_eq_self fun x hx => by
    simp [show x ≠ γ from fun h => ha (h ▸ hx)]] at hcol

/-! ### `callable` types have no symbolic value -/

/-- A `callable` type mentions no symbolic identifier (outside its layout annotations). -/
theorem Value.Callable.symbols_eq_empty {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.Callable D Δ) : τ.symbols = ∅ := by
  induction h with
  | lit he => subst he; simp only [Value.symbols]
  | var he _ => subst he; simp only [Value.symbols]
  | tuple he _ ih =>
      subst he
      simp only [Value.symbols]
      refine (Values.foldl_symbols_eq_empty _ _).mpr ⟨rfl, fun τ hτ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i hi
  | mutBorrow he _ _ ih₁ ih₂ =>
      subst he
      simp only [Value.symbols, ih₁, ih₂, Finset.union_empty]
  | shrBorrow he _ ih => subst he; simp only [Value.symbols, ih]
  | box he _ ih => subst he; simp only [Value.symbols, ih]
  | adt he _ _ _ ih =>
      subst he
      simp only [Value.symbols]
      refine (Values.foldl_symbols_eq_empty _ _).mpr ⟨rfl, fun τ hτ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i hi
  | cons he _ ih =>
      subst he
      simp only [Value.symbols]
      refine (Values.foldl_symbols_eq_empty _ _).mpr ⟨rfl, fun τ hτ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i hi
  | fnPtr he _ _ _ ih ihτ =>
      subst he
      simp only [Value.symbols]
      rw [(Values.foldl_symbols_eq_empty _ _).mpr ⟨rfl, fun τ hτ => ?_⟩]
      · rw [← Value.symbols_openLft _ _ 0, Finset.empty_union]
        exact ihτ
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        rw [← Value.symbols_openLft _ _ 0]
        exact ih i hi

end BorrowCheck.BC

end
