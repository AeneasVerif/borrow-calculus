/-
  BorrowCheck.BC.Proofs.DeepTF.TransportExcept — transporting a height certificate
  along a weakening *except on a set `Z`* of lifetimes absent from the live
  lifetimes of the context, the compared types and the index (`Ctx.LeExcept`),
  at the same height. Deep counterpart of the core `subtypeBlock_leExcept`
  (`WeakenExcept.lean`); in particular a derivation survives the opening of a
  binder at fresh lifetimes (`Γ ⊑ Γ ∪ {β⃗, C}` except on `β⃗`).
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Rename

@[expose] public section

namespace BorrowCheck.BC

private theorem avoid_lfts' {Z : Finset Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (h : ∀ z ∈ Z, z ∉ (Value.adt T (αs.map LftVar.ofOpt) τs).allLifetimes) :
    ∀ α ∈ αs, LftAvoids Z α := by
  intro α hα z hz he
  apply h z hz
  subst he
  simp only [Value.allLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    List.mem_map]
  exact Or.inl ⟨_, ⟨some z, hα, rfl⟩, by simp [LftVar.ofOpt, LftVar.toFree?]⟩

private theorem avoid_fieldTypes' {Z : Finset Lifetime} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} (hα : ∀ α ∈ αs, LftAvoids Z α)
    (hτ : ∀ τ ∈ τs, ∀ z ∈ Z, z ∉ τ.allLifetimes) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, ∀ z ∈ Z, z ∉ τ.allLifetimes := by
  intro τ hτm z hz
  obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτm
  refine Value.not_mem_allLifetimes_substDecl τ₀ (fun α hαm hm => ?_) (fun v hv => hτ v hv z hz)
  obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hαm
  rcases α₀ with _ | a
  · simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
  · simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
    exact hα _ hα₀ z hz (by rw [hm])

private theorem avoid_args' {Z : Finset Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (h : ∀ z ∈ Z, z ∉ (Value.adt T (αs.map LftVar.ofOpt) τs).allLifetimes) :
    ∀ τ ∈ τs, ∀ z ∈ Z, z ∉ τ.allLifetimes :=
  fun τ hτ z hz hm => h z hz (by
    simp only [Value.allLifetimes, Finset.mem_union]
    exact Or.inr (Values.mem_foldl_allLifetimes hτ hm))

/-- The opened context of a function-pointer premise, weakened except on `Z`. -/
theorem fnPtrX_ctx {Γ Γ' : LftCtx} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ') {n : Nat}
    {βs : List Lifetime} {X : Finset Lifetime} (hfr : Fresh n βs (X ∪ Γ.lifetimes ∪ Z))
    {C' : List LftVarConstraint} (hC' : ∀ x ∈ LftVarConstraint.lifetimes C', x ∉ Z) :
    Ctx.LeExcept Z (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C'))
      (Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C')) := by
  refine hΓ.extend (fun β hβ hl => hfr.not_mem hβ (Finset.mem_union_left _
    (Finset.mem_union_right _ (LftCtx.live_sub_lifetimes Γ β hl)))) (fun c hc => ?_)
  obtain ⟨hs, hl⟩ := LftVarConstraint.openFree_endpoints hc
  have key : ∀ (o : Option Lifetime), (∀ x, o = some x → x ∈ βs ∨
      x ∈ LftVarConstraint.lifetimes C') → LftAvoids Z o := by
    intro o ho z hz he
    rcases ho z he with h | h
    · exact hfr.not_mem h (Finset.mem_union_right _ hz)
    · exact hC' z h hz
  exact ⟨key _ hs, key _ hl⟩

/-- The live lifetimes of an opened context avoid `Z`. -/
theorem fnPtrX_live {Γ : LftCtx} {Z : Finset Lifetime} (hΓZ : ∀ z ∈ Z, z ∉ Γ.live) {n : Nat}
    {βs : List Lifetime} {X : Finset Lifetime} (hfr : Fresh n βs (X ∪ Γ.lifetimes ∪ Z))
    (C : List LftOptConstraint) : ∀ z ∈ Z, z ∉ (Γ.extend βs C).live := by
  intro z hz hm
  rcases LftCtx.mem_extend_live hm with h | h
  · exact hΓZ z hz h
  · exact hfr.not_mem h (Finset.mem_union_right _ hz)

/-- An opened component avoids `Z`. -/
theorem fnPtrX_open {Z : Finset Lifetime} {n : Nat} {βs : List Lifetime} {X : Finset Lifetime}
    {Y : Finset Lifetime} (hfr : Fresh n βs (X ∪ Y ∪ Z)) {τ : Value}
    (hτ : ∀ z ∈ Z, z ∉ τ.allLifetimes) : ∀ z ∈ Z, z ∉ (τ.openBody (βs.map some)).allLifetimes := by
  intro z hz hm
  rcases Value.mem_allLifetimes_openBody hm with h | h
  · exact hτ z hz h
  · exact hfr.not_mem h (Finset.mem_union_right _ hz)

/-- The side conditions of a function-pointer premise, weakened except on `Z`. -/
theorem fnPtrX_cond {Γ Γ' : LftCtx} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ') {n : Nat}
    {βs : List Lifetime} {X : Finset Lifetime} (hfr : Fresh n βs (X ∪ Γ.lifetimes ∪ Z))
    {C C' : List LftVarConstraint} (hC' : ∀ x ∈ LftVarConstraint.lifetimes C', x ∉ Z)
    (hC : ∀ x ∈ LftVarConstraint.lifetimes C, x ∉ Z)
    (hc : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
      (Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
        (LftVarConstraint.openFree (βs.map some) C) := by
  refine ⟨hc.1, hc.2.1, fun c hcm => (fnPtrX_ctx hΓ hfr hC').lftLe (hc.2.2 c hcm) ?_⟩
  intro z hz he
  rcases (LftVarConstraint.openFree_endpoints hcm).1 z he with h | h
  · exact hfr.not_mem h (Finset.mem_union_right _ hz)
  · exact hC z h hz

/-- The fresh set of a weakened function-pointer rule covers the original one. -/
theorem Fresh.x_back {n : Nat} {βs : List Lifetime} {L G Z G' A B : Finset Lifetime}
    (h : Fresh n βs (L ∪ G ∪ Z ∪ G' ∪ A ∪ B)) : Fresh n βs (L ∪ G ∪ A ∪ B) :=
  h.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)

/-- The fresh set of a weakened function-pointer rule, regrouped for the helpers. -/
theorem Fresh.x_ctx {n : Nat} {βs : List Lifetime} {L G Z G' A B : Finset Lifetime}
    (h : Fresh n βs (L ∪ G ∪ Z ∪ G' ∪ A ∪ B)) : Fresh n βs ((L ∪ A ∪ B) ∪ G ∪ Z) :=
  h.mono (fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)


/-- `Z` avoids a type built from components of a type it avoids. -/
macro "avoid_re " h:term : tactic =>
  `(tactic| (intro z hz hm; refine $h z hz ?_; simp only [Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto))

/-- A literal type has no lifetime. -/
theorem avoid_lit {Z : Finset Lifetime} {l : Literal.Ty} :
    ∀ z ∈ Z, z ∉ (Value.lit l).allLifetimes := by
  intro z _ hm
  simp [Value.allLifetimes] at hm

/-- `Z` avoids a mutable borrow of empty lifetime whose components it avoids. -/
theorem avoid_mutBorrow_none {Z : Finset Lifetime} {p c : Value}
    (hp : ∀ z ∈ Z, z ∉ p.allLifetimes) (hc : ∀ z ∈ Z, z ∉ c.allLifetimes) :
    ∀ z ∈ Z, z ∉ (Value.mutBorrow none p c).allLifetimes := by
  intro z hz hm
  simp only [Value.allLifetimes, Finset.mem_union] at hm
  rcases hm with (hm | hm) | hm
  · simp [LftVar.freeLifetimes, LftVar.toFree?] at hm
  · exact hp z hz hm
  · exact hc z hz hm

/-- Renaming the lifetimes of `Z` away from a value, fixing `X`. -/
theorem exists_rename_away (Z X : Finset Lifetime) (hZX : ∀ z ∈ Z, z ∉ X) (e : Value) :
    ∃ ρ : Equiv.Perm Lifetime, (∀ x ∈ X, ρ x = x) ∧
      ∀ z ∈ Z, z ∉ (e.substLifetimes ρ).allLifetimes := by
  classical
  obtain ⟨γs, hlen, hnd, hγ⟩ := Lifetime.exists_fresh_list (X ∪ Z ∪ e.allLifetimes)
    (Z ∩ e.allLifetimes).toList.length
  have hdisj : ∀ β ∈ (Z ∩ e.allLifetimes).toList, β ∉ γs := fun β hβ hγs => hγ β hγs (by
    have := Finset.mem_inter.mp (Finset.mem_toList.mp hβ)
    simp [this.2])
  have hmap := Lifetime.swapList_map (Finset.nodup_toList _) hnd hdisj hlen.symm
  refine ⟨Lifetime.swapList (Z ∩ e.allLifetimes).toList γs, fun x hx => ?_, fun z hz hm => ?_⟩
  · refine Lifetime.swapList_fix (fun hxZ => ?_) (fun hxγ => hγ x hxγ (by simp [hx]))
    exact hZX x (Finset.mem_inter.mp (Finset.mem_toList.mp hxZ)).1 hx
  · rw [Value.allLifetimes_substLifetimes, Finset.mem_image] at hm
    obtain ⟨y, hy, hyz⟩ := hm
    by_cases hyZ : y ∈ (Z ∩ e.allLifetimes).toList
    · have hmem : Lifetime.swapList (Z ∩ e.allLifetimes).toList γs y ∈ γs :=
        by
          have hm := List.mem_map_of_mem (f := Lifetime.swapList (Z ∩ e.allLifetimes).toList γs) hyZ
          rwa [hmap] at hm
      exact hγ _ hmem (by rw [hyz]; simp [hz])
    · have hyγ : y ∉ γs := fun h => hγ y h (by simp [hy])
      rw [Lifetime.swapList_fix hyZ hyγ] at hyz
      subst hyz
      exact hyZ (Finset.mem_toList.mpr (Finset.mem_inter.mpr ⟨hz, hy⟩))

/-- The lifetimes of a filtered index are lifetimes of the context. -/
theorem LftSet.lifetimes_filterLe_sub {Γ : LftCtx} (μ : Option Lifetime) (Α : LftSet) :
    ∀ x ∈ (LftSet.filterLe Γ μ Α).lifetimes, x ∈ Γ.lifetimes := by
  intro x hx
  simp only [LftSet.lifetimes, Finset.mem_biUnion] at hx
  obtain ⟨o, ho, hxo⟩ := hx
  obtain ⟨hl, -⟩ := LftSet.mem_filterLe.mp ho
  rcases o with _ | y
  · simp at hxo
  · simp at hxo
    subst hxo
    exact LftCtx.live_sub_lifetimes Γ _ hl

/-- The core premises of the focused activation, transported along a weakening
    except on `Z`: the intermediate type is first renamed away from `Z`. -/
theorem resLoanLeft_transportX {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {Z : Finset Lifetime} {α : Option Lifetime} {τp τc e : Value}
    (hs : Subtype D Δ Γ (LftSet.filterLe Γ α Α) τc e) (hce : Compat D τc e)
    (hguard : Forgettable D Δ Γ ∅ false (Value.mutBorrow none τp e))
    (hΓ : Ctx.LeExcept Z Γ Γ') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hzp : ∀ z ∈ Z, z ∉ τp.allLifetimes) (hzc : ∀ z ∈ Z, z ∉ τc.allLifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    ∃ e', Subtype D Δ Γ' (LftSet.filterLe Γ' α Α) τc e' ∧ Compat D τc e' ∧
      Forgettable D Δ Γ' ∅ false (Value.mutBorrow none τp e') := by
  obtain ⟨ρ, hfix, hρe⟩ := exists_rename_away Z
    (Γ.lifetimes ∪ τp.allLifetimes ∪ τc.allLifetimes ∪ Α.lifetimes)
    (fun z hz hm => by
      simp only [Finset.mem_union] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact hΓZ z hz (LftCtx.lifetimes_sub_live Γ z hm)
      · exact hzp z hz hm
      · exact hzc z hz hm
      · exact hzA z hz hm) e
  have hfixΓ : Γ.substLifetimes ρ = Γ :=
    LftCtx.substLifetimes_eq_self ρ (fun x hx => hfix x (by simp [hx]))
  have hfixc : τc.substLifetimes ρ = τc :=
    Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx]))
  have hfixp : τp.substLifetimes ρ = τp :=
    Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx]))
  have hs' := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1 hs (σ := ρ)
  rw [hfixΓ, hfixc, LftSet.image_eq_self (fun x hx => hfix x (by
    simp [LftSet.lifetimes_filterLe_sub α Α x hx]))] at hs'
  have hce' := Compat.substLifetimes ρ hce
  rw [hfixc] at hce'
  have hg := Forgettable.substLifetimesR ρ hguard
  simp only [Finset.image_empty, Value.substLifetimes] at hg
  rw [hfixΓ, hfixp] at hg
  exact ⟨_, ((subtypeBlock_leExcept (D := D) (Δ := Δ)).2.1 hs' Γ' Z hΓ hΓZ hzc hρe
      (LftSet.lifetimes_filterLe hΓZ _ _)).change_alpha (LftSet.filterLe_leExcept hΓ hΓZ),
    hce', (subtypeBlock_leExcept (D := D) (Δ := Δ)).2.2 hg Γ' Z hΓ hΓZ
      (avoid_mutBorrow_none hzp hρe) LftSet.lifetimes_empty⟩

set_option maxHeartbeats 2000000 in
mutual

theorem SubtypeDTFH.transportX {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value},
    SubtypeDTFH D Δ n Γ Α v w → ∀ {Γ' : LftCtx} {Z : Finset Lifetime},
    Ctx.LeExcept Z Γ Γ' → (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
    (∀ z ∈ Z, z ∉ w.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
    SubtypeDTFH D Δ n Γ' Α v w
  | _, _, _, _, _, .refl he, _, _, _, _, _, _, _ => .refl he
  | _, _, _, _, _, .literalValue he₀ he₁, _, _, _, _, _, _, _ => .literalValue he₀ he₁
  | _, _, _, _, _, .symbolicElim he₀ he₁, _, _, _, _, _, _, _ => .symbolicElim he₀ he₁
  | _, _, _, _, _, .symbolicSubtype he₀ he₁ h, _, _, hΓ, hΓZ, _, _, hzA =>
      .symbolicSubtype he₀ he₁ (h.transportX hΓ hΓZ avoid_lit avoid_lit hzA)
  | _, _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .ifThenElse rfl rfl (h₀.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
        (h₁.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  | _, _, _, _, _, .symbolicLeft he h, _, _, hΓ, hΓZ, _, hz₁, hzA =>
      .symbolicLeft he (h.transportX hΓ hΓZ avoid_lit hz₁ hzA)
  | _, _, _, _, _, .mutBorrow he₀ he₁ hl hp hc, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .mutBorrow rfl rfl (hΓ.lftLe hl (by avoid_lft hz₁))
        (hp.transportX hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀) LftSet.lifetimes_empty)
        ((hc.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_filterLe hΓZ _ _)).retarget
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_leExcept hΓ hΓZ)))
  | _, _, _, _, _, .shrBorrow he₀ he₁ hl h, _, _, hΓ, hΓZ, hz₀, hz₁, _ => by
      subst he₀ he₁
      exact .shrBorrow rfl rfl (hΓ.lftLe hl (by avoid_lft hz₁))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  | _, _, _, _, _, .mutLoan he₀ he₁ hl h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .mutLoan rfl rfl (hΓ.lftLe hl (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  | _, _, _, _, _, .shrLoan he₀ he₁ hl h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .shrLoan rfl rfl (hΓ.lftLe hl (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  | _, _, _, _, _, .resLoan he₀ he₁ hα hβ hp hc hf, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀))
        (hp.transportX hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀) LftSet.lifetimes_empty)
        ((hc.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_filterLe hΓZ _ _)).retarget
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_leExcept hΓ hΓZ)))
        (hf.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  | _, _, _, _, _, .resBorrow he₀ he₁ hα hβ hp hf, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
        ((hp.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_filterLe hΓZ _ _)).retarget
          (AlphaRetarget.of_mem_or_dead (LftSet.filterLe_leExcept hΓ hΓZ)))
        (hf.transportX hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀) LftSet.lifetimes_empty)
  | _, _, _, _, _, .resLoanLeft he hpc hcf hs hce hguard h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he
      obtain ⟨e', hs', hce', hg'⟩ := resLoanLeft_transportX hs hce hguard hΓ hΓZ
        (by avoid_sub hz₀) (by avoid_sub hz₀) hzA
      exact .resLoanLeft rfl hpc hcf hs' hce' hg'
        (h.transportX hΓ hΓZ (by avoid_re hz₀) hz₁ hzA)
  | _, _, _, _, _, .resBorrowLeft he hd h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he
      exact .resBorrowLeft rfl (hΓ.lftDead hd (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_re hz₀) hz₁ hzA)
  | _, _, _, _, _, .resLoanRight he hd hpc hcf h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he
      exact .resLoanRight rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
        (h.transportX hΓ hΓZ hz₀ (by avoid_re hz₁) hzA)
  | _, _, _, _, _, .resBorrowRight he h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he
      exact .resBorrowRight rfl (h.transportX hΓ hΓZ hz₀ (by avoid_re hz₁) hzA)
  | _, _, _, _, _, .shrLoanSubsumed he₀ he₁ hm hl h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .shrLoanSubsumed rfl rfl hm (hΓ.lftLe hl (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  | _, _, _, _, _, .box he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .box rfl rfl (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  | _, _, _, _, _, .tuple he₀ he₁ hlen h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .tuple rfl rfl hlen (fun i hi =>
        (h i hi).transportX hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  | _, _, _, _, _, .bot he₀ he₁ hf hc, Γ', Z, hΓ, hΓZ, hz₀, _, hzA => by
      subst he₀
      exact .bot rfl he₁ ((subtypeBlock_leExcept (D := D) (Δ := Δ)).2.2 hf Γ' Z hΓ hΓZ hz₀ hzA) hc
  | _, _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  | _, _, _, _, _, .shrLoanDeadLeft he₀ he₁ hd h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .shrLoanDeadLeft rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  | _, _, _, _, _, .mutLoanRight (α := α) he₀ he₁ h hf, Γ', Z, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .mutLoanRight rfl rfl
        (h.transportX (hΓ.kill α) (LftCtx.avoids_kill hΓZ α) hz₀ (by avoid_sub hz₁) hzA)
        ((subtypeBlock_leExcept (D := D) (Δ := Δ)).2.2 hf Γ' Z hΓ hΓZ hz₀ hzA)
  | _, _, _, _, _, .mutLoanSame he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .mutLoanSame rfl rfl (h.transportX hΓ hΓZ hz₀ (by avoid_sub hz₁) hzA)
  | _, _, _, _, _, .shrLoanRight he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .shrLoanRight rfl rfl (h.transportX hΓ hΓZ hz₀ (by avoid_sub hz₁)
        (LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  | _, _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h, _, _, hΓ, hΓZ, hz₀, hz₁, _ => by
      subst he₀ he₁
      exact .adt rfl rfl hd hlenα
        (fun i hi => (hα i hi).leExcept hΓ (avoid_lfts' hz₀ _ (List.getElem_mem _))
          (avoid_lfts' hz₁ _ (List.getElem_mem _)))
        hlenτ (fun j hj => (h j hj).transportX hΓ hΓZ (avoid_args' hz₀ _ (List.getElem_mem _))
          (avoid_args' hz₁ _ (List.getElem_mem _)))
  | _, _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h, _, _, hΓ, hΓZ, hz₀, hz₁, hzA => by
      subst he₀ he₁
      exact .cons rfl rfl hlenτ hc hlenυ (fun k hk =>
        (h k hk).transportX hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  | _, _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h, _, _, hΓ, hΓZ, hz₀, hz₁,
      hzA => by
      subst he₀ he₁ hτf
      exact .consAdt rfl rfl hd hlenα hlenτ hc hn rfl hlenυ (fun k hk =>
        (h k hk).transportX hΓ hΓZ (by avoid_get hz₀)
          (avoid_fieldTypes' (avoid_lfts' hz₁) (avoid_args' hz₁) _ (List.getElem_mem _)) hzA)
  | _, _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h, _, _, hΓ, hΓZ, hz₀,
      hz₁, hzA => by
      subst he₀ he₁ hτf
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ (fun k hk =>
        (h k hk).transportX hΓ hΓZ
          (avoid_fieldTypes' (avoid_lfts' hz₀) (avoid_args' hz₀) _ (List.getElem_mem _))
          (by avoid_get hz₁) hzA)
  | _, _, _, _, _, .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h, _, _, hΓ, hΓZ, hz₀,
      hz₁, hzA => by
      subst he₀ he₁
      exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc (fun k hk =>
        (h k hk).transportX hΓ hΓZ
          (avoid_fieldTypes' (avoid_lfts' hz₀) (avoid_args' hz₀) _ (List.getElem_mem _))
          (avoid_fieldTypes' (avoid_lfts' hz₁) (avoid_args' hz₁) _ (List.getElem_mem _)) hzA)
  | _, Γ, _, _, _, .fnPtr (C := C) (C' := C') he₀ he₁ hlen L hc hs h, _, Z, hΓ, hΓZ, hz₀, hz₁,
      _ => by
      subst he₀ he₁
      obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := _) (C := C)
        (τs := _) (τ := _)
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := _) (C := C')
        (τs := _) (τ := _)
      refine .fnPtr rfl rfl hlen (L ∪ Γ.lifetimes ∪ Z)
        (fun βs hfr => fnPtrX_cond hΓ hfr.x_ctx (fun x hx hz => hz₁ x hz (hC₁ x hx))
          (fun x hx hz => hz₀ x hz (hC₀ x hx)) (hc βs hfr.x_back))
        (fun βs hfr k hk => (hs βs hfr.x_back k hk).transportX
          (fnPtrX_ctx hΓ hfr.x_ctx (fun x hx hz => hz₁ x hz (hC₁ x hx)))
          (fnPtrX_live hΓZ hfr.x_ctx _)
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₁ z hz (hτs₁ _ (List.getElem_mem _) z hm)))
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₀ z hz (hτs₀ _ (List.getElem_mem _) z hm)))
          LftSet.lifetimes_empty)
        (fun βs hfr => (h βs hfr.x_back).transportX
          (fnPtrX_ctx hΓ hfr.x_ctx (fun x hx hz => hz₁ x hz (hC₁ x hx)))
          (fnPtrX_live hΓZ hfr.x_ctx _)
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₀ z hz (hτ₀ z hm)))
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₁ z hz (hτ₁ z hm)))
          LftSet.lifetimes_empty)

theorem SubtypeVDTFH.transportX {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SubtypeVDTFH D Δ n Γ q v w → ∀ {Γ' : LftCtx} {Z : Finset Lifetime},
    Ctx.LeExcept Z Γ Γ' → (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
    (∀ z ∈ Z, z ∉ w.allLifetimes) → SubtypeVDTFH D Δ n Γ' q v w
  | _, _, _, _, _, .covariant h, _, _, hΓ, hΓZ, hz₀, hz₁ =>
      .covariant (h.transportX hΓ hΓZ hz₀ hz₁ LftSet.lifetimes_empty)
  | _, _, _, _, _, .contravariant h, _, _, hΓ, hΓZ, hz₀, hz₁ =>
      .contravariant (h.transportX hΓ hΓZ hz₁ hz₀ LftSet.lifetimes_empty)
  | _, _, _, _, _, .invariant h h', _, _, hΓ, hΓZ, hz₀, hz₁ =>
      .invariant (h.transportX hΓ hΓZ hz₀ hz₁ LftSet.lifetimes_empty)
        (h'.transportX hΓ hΓZ hz₁ hz₀ LftSet.lifetimes_empty)

theorem SharedDTFH.transportX {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {n : Nat} {Γ : LftCtx} {v w : Value},
    SharedDTFH D Δ n Γ v w → ∀ {Γ' : LftCtx} {Z : Finset Lifetime},
    Ctx.LeExcept Z Γ Γ' → (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
    (∀ z ∈ Z, z ∉ w.allLifetimes) → SharedDTFH D Δ n Γ' v w
  | _, _, _, _, .refl he, _, _, _, _, _, _ => .refl he
  | _, _, _, _, .literalValue he₀ he₁, _, _, _, _, _, _ => .literalValue he₀ he₁
  | _, _, _, _, .mutBorrow he₀ he₁ hl hp hc, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .mutBorrow rfl rfl (hΓ.lftLe hl (by avoid_lft hz₁))
        (hp.transportX hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀))
        (hc.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  | _, _, _, _, .shrBorrow he₀ he₁ hl h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .shrBorrow rfl rfl (hΓ.lftLe hl (by avoid_lft hz₁))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  | _, _, _, _, .mutLoan he₀ he₁ hl h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .mutLoan rfl rfl (hΓ.lftLe hl (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  | _, _, _, _, .shrLoan he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .shrLoan rfl rfl (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  | _, _, _, _, .resBorrow he₀ he₁ hα hβ hp hf, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
        (hp.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
        (hf.transportX hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀))
  | _, _, _, _, .resLoan he₀ he₁ hα hβ hp hc hf, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀)) hp
        (hc.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
        (hf.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  | _, _, _, _, .symbolicLeft he h, _, _, hΓ, hΓZ, _, hz₁ =>
      .symbolicLeft he (h.transportX hΓ hΓZ avoid_lit hz₁)
  | _, _, _, _, .resBorrowLeft he hd h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he
      exact .resBorrowLeft rfl (hΓ.lftDead hd (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_re hz₀) hz₁)
  | _, _, _, _, .resBorrowRightF he h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he
      exact .resBorrowRightF rfl (h.transportX hΓ hΓZ hz₀ (by avoid_re hz₁))
  | _, _, _, _, .resLoanLeft he hpc hcf h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he
      exact .resLoanLeft rfl hpc hcf (h.transportX hΓ hΓZ (by avoid_re hz₀) hz₁)
  | _, _, _, _, .resLoanRightF he hd hpc hcf h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he
      exact .resLoanRightF rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
        (h.transportX hΓ hΓZ hz₀ (by avoid_re hz₁))
  | _, _, _, _, .box he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .box rfl rfl (h.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  | _, _, _, _, .tuple he₀ he₁ hlen h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .tuple rfl rfl hlen (fun i hi =>
        (h i hi).transportX hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁))
  | _, _, _, _, .bot he₀ he₁ hc, _, _, _, _, _, _ => .bot he₀ he₁ hc
  | _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
        (h.transportX hΓ hΓZ (by avoid_sub hz₀) hz₁)
  | _, _, _, _, .shrLoanLeft he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .shrLoanLeft rfl rfl (h.transportX hΓ hΓZ (by avoid_sub hz₀) hz₁)
  | _, _, _, _, .mutLoanRight (α := α) he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .mutLoanRight rfl rfl
        (h.transportX (hΓ.kill α) (LftCtx.avoids_kill hΓZ α) hz₀ (by avoid_sub hz₁))
  | _, _, _, _, .shrLoanRight he₀ he₁ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .shrLoanRight rfl rfl (h.transportX hΓ hΓZ hz₀ (by avoid_sub hz₁))
  | _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .adt rfl rfl hd hlenα
        (fun i hi => (hα i hi).leExcept hΓ (avoid_lfts' hz₀ _ (List.getElem_mem _))
          (avoid_lfts' hz₁ _ (List.getElem_mem _)))
        hlenτ (fun j hj => (h j hj).transportX hΓ hΓZ (avoid_args' hz₀ _ (List.getElem_mem _))
          (avoid_args' hz₁ _ (List.getElem_mem _)))
  | _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .cons rfl rfl hlenτ hc hlenυ (fun k hk =>
        (h k hk).transportX hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁))
  | _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁ hτf
      exact .consAdt rfl rfl hd hlenα hlenτ hc hn rfl hlenυ (fun k hk =>
        (h k hk).transportX hΓ hΓZ (by avoid_get hz₀)
          (avoid_fieldTypes' (avoid_lfts' hz₁) (avoid_args' hz₁) _ (List.getElem_mem _)))
  | _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h, _, _, hΓ, hΓZ, hz₀,
      hz₁ => by
      subst he₀ he₁ hτf
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ (fun k hk =>
        (h k hk).transportX hΓ hΓZ
          (avoid_fieldTypes' (avoid_lfts' hz₀) (avoid_args' hz₀) _ (List.getElem_mem _))
          (by avoid_get hz₁))
  | _, _, _, _, .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h, _, _, hΓ, hΓZ, hz₀,
      hz₁ => by
      subst he₀ he₁
      exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc (fun k hk =>
        (h k hk).transportX hΓ hΓZ
          (avoid_fieldTypes' (avoid_lfts' hz₀) (avoid_args' hz₀) _ (List.getElem_mem _))
          (avoid_fieldTypes' (avoid_lfts' hz₁) (avoid_args' hz₁) _ (List.getElem_mem _)))
  | _, Γ, _, _, .fnPtr (C := C) (C' := C') he₀ he₁ hlen L hc hs h, _, Z, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := _) (C := C)
        (τs := _) (τ := _)
      obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := _) (C := C')
        (τs := _) (τ := _)
      refine .fnPtr rfl rfl hlen (L ∪ Γ.lifetimes ∪ Z)
        (fun βs hfr => fnPtrX_cond hΓ hfr.x_ctx (fun x hx hz => hz₁ x hz (hC₁ x hx))
          (fun x hx hz => hz₀ x hz (hC₀ x hx)) (hc βs hfr.x_back))
        (fun βs hfr k hk => (hs βs hfr.x_back k hk).transportX
          (fnPtrX_ctx hΓ hfr.x_ctx (fun x hx hz => hz₁ x hz (hC₁ x hx)))
          (fnPtrX_live hΓZ hfr.x_ctx _)
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₁ z hz (hτs₁ _ (List.getElem_mem _) z hm)))
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₀ z hz (hτs₀ _ (List.getElem_mem _) z hm))))
        (fun βs hfr => (h βs hfr.x_back).transportX
          (fnPtrX_ctx hΓ hfr.x_ctx (fun x hx hz => hz₁ x hz (hC₁ x hx)))
          (fnPtrX_live hΓZ hfr.x_ctx _)
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₀ z hz (hτ₀ z hm)))
          (fnPtrX_open hfr.x_ctx (fun z hz hm => hz₁ z hz (hτ₁ z hm))))
  | _, _, _, _, .symbolicElim he₀ he₁, _, _, _, _, _, _ => .symbolicElim he₀ he₁
  | _, _, _, _, .symbolicSubtype he₀ he₁ h, _, _, hΓ, hΓZ, _, _ =>
      .symbolicSubtype he₀ he₁ (h.transportX hΓ hΓZ avoid_lit avoid_lit)
  | _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁, _, _, hΓ, hΓZ, hz₀, hz₁ => by
      subst he₀ he₁
      exact .ifThenElse rfl rfl (h₀.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
        (h₁.transportX hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))

theorem SharedVDTFH.transportX {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SharedVDTFH D Δ n Γ q v w → ∀ {Γ' : LftCtx} {Z : Finset Lifetime},
    Ctx.LeExcept Z Γ Γ' → (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
    (∀ z ∈ Z, z ∉ w.allLifetimes) → SharedVDTFH D Δ n Γ' q v w
  | _, _, _, _, _, .covariant h, _, _, hΓ, hΓZ, hz₀, hz₁ =>
      .covariant (h.transportX hΓ hΓZ hz₀ hz₁)
  | _, _, _, _, _, .contravariant h, _, _, hΓ, hΓZ, hz₀, hz₁ =>
      .contravariant (h.transportX hΓ hΓZ hz₁ hz₀)
  | _, _, _, _, _, .invariant h h', _, _, hΓ, hΓZ, hz₀, hz₁ =>
      .invariant (h.transportX hΓ hΓZ hz₀ hz₁) (h'.transportX hΓ hΓZ hz₁ hz₀)

end

end BorrowCheck.BC

end
