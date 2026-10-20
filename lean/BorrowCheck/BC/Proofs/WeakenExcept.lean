module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.EndCongr

@[expose] public section

open scoped Classical

/-!
# Weakening along a fresh extension

`(W)` of the investigation report (`reports/investigation-uncertain-sorries.md`):
the subtyping judgements hold in `Γ ∪ {β⃗, C}` as soon as they hold in `Γ` and `β⃗`
does not occur in `Γ`, in the compared types nor in the index `Α`, for every `C`.

`Ctx.Le Γ (Γ ∪ {β⃗, C})` fails only at `β⃗` (dead in `Γ`, live after the extension), so
the proof generalises the context weakening `subtypeBlock_mono` to a weakening
*except on a set `Z`* (`Ctx.LeExcept`) of lifetimes absent from the context and from
the judged types. Inside a derivation, `Subtype-Trans` may go through a middle type
mentioning `Z`, and `Subtype-FnPtr` may open its binder at lifetimes of `Z`: both are
renamed away along a permutation (`subtypeBlock_substLifetimes`).
-/

namespace BorrowCheck.BC

/-- `Γ'` weakens `Γ` except on the lifetimes `Z`: it derives the stored constraints of
    `Γ`, and kills the lifetimes outside `Z` that `Γ` does not keep live. Proof-only. -/
def Ctx.LeExcept (Z : Finset Lifetime) (Γ Γ' : LftCtx) : Prop :=
  (∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer)) ∧
    (∀ x, x ∉ Z → ¬ LftLive Γ x → LftDead Γ' (some x))

/-- An optional lifetime outside `Z`. -/
def LftAvoids (Z : Finset Lifetime) (a : Option Lifetime) : Prop := ∀ z ∈ Z, a ≠ some z

theorem Ctx.Le.leExcept {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') (Z : Finset Lifetime) :
    Ctx.LeExcept Z Γ Γ' :=
  ⟨h.1, fun x _ hx => h.2 x hx⟩

theorem Ctx.LeExcept.trans_le {Z : Finset Lifetime} {Γ Γ' Γ'' : LftCtx}
    (h : Ctx.LeExcept Z Γ Γ') (h' : Ctx.Le Γ' Γ'') : Ctx.LeExcept Z Γ Γ'' :=
  ⟨fun c hc => h'.lftLe (h.1 c hc), fun x hx hl => h'.lftDead (h.2 x hx hl)⟩

/-- Below a lifetime at which no stored constraint ends, only itself and dead
    lifetimes lie. -/
private theorem LftLe.eq_or_dead_of_not_longer' {Γ : LftCtx} {γ : Lifetime}
    (hγ : ∀ c ∈ Γ.constraints, c.longer ≠ γ) {a b : Option Lifetime} (h : LftLe Γ a b) :
    b = some γ → a = some γ ∨ LftDead Γ a := by
  induction h with
  | refl he => intro hb; exact Or.inl (he.trans hb)
  | assum hc =>
      intro hb
      injection hb with hb
      exact absurd hb (hγ _ hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hm | hd
      · exact ih₁ hm
      · exact Or.inr (hd.leDead h₁)
  | deadLe hd => intro _; exact Or.inr hd

/-- An ordering from a live lifetime only uses live intermediate lifetimes. -/
private theorem LftLe.of_leExcept_live {Γ Γ' : LftCtx}
    (hc : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer))
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLiveNonempty Γ a → LftLe Γ' a b := by
  induction h with
  | refl he => intro _; exact .refl he
  | assum hc' => intro _; exact hc _ hc'
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (LftLiveNonempty.of_le ha h₁))
  | deadLe hd =>
      intro ha
      exact absurd ha (fun hl => by
        rcases hd with ⟨hn⟩ | _
        · exact hn hl
        · exact hl)

/-- **Orderings survive a weakening except on `Z`**, when their lower end is outside
    `Z` (the lifetimes of `Z` being dead in `Γ`). -/
theorem Ctx.LeExcept.lftLe {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    {a b : Option Lifetime} (hle : LftLe Γ a b) (ha : LftAvoids Z a) : LftLe Γ' a b := by
  by_cases hl : LftLiveNonempty Γ a
  · exact LftLe.of_leExcept_live h.1 hle hl
  · refine .deadLe ?_
    rcases a with _ | x
    · exact .empty
    · exact h.2 x (fun hz => ha x hz rfl) hl

/-- Deadness outside `Z` survives a weakening except on `Z`. -/
theorem Ctx.LeExcept.lftDead {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    {a : Option Lifetime} (hd : LftDead Γ a) (ha : LftAvoids Z a) : LftDead Γ' a := by
  cases hd with
  | mem hnot => exact h.2 _ (fun hz => ha _ hz rfl) hnot
  | empty => exact .empty

theorem LftComp.leExcept {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    {p : Variance} {α β : Option Lifetime} (hc : LftComp Γ p α β) (hα : LftAvoids Z α)
    (hβ : LftAvoids Z β) : LftComp Γ' p α β := by
  cases p with
  | covariant => exact h.lftLe hc hβ
  | contravariant => exact h.lftLe hc hα
  | invariant => exact ⟨h.lftLe hc.1 hα, h.lftLe hc.2 hβ⟩

theorem LftSet.filterLe_leExcept {Z : Finset Lifetime} {Γ Γ' : LftCtx}
    (h : Ctx.LeExcept Z Γ Γ') (hΓ : ∀ z ∈ Z, z ∉ Γ.live) {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ LftSet.filterLe Γ μ Α, β ∈ LftSet.filterLe Γ' μ Α ∨ LftDead Γ' β := by
  intro β hβ
  obtain ⟨hl, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  have hβZ : LftAvoids Z β := by
    intro z hz he
    subst he
    exact hΓ z hz hl
  by_cases hv : LftLiveNonempty Γ' β
  · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, h.lftLe hle hβZ, γ, hγ, h.lftLe hβγ hβZ⟩)
  · exact Or.inr (LftDead.of_not_liveNonempty hv)

theorem Ctx.LeExcept.kill {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    (γ : Option Lifetime) : Ctx.LeExcept Z (Γ.kill γ) (Γ'.kill γ) := by
  rcases γ with _ | γ
  · exact h
  · refine ⟨fun c hc => (h.1 c (Finset.mem_filter.mp hc).1).kill_mono (some γ), ?_⟩
    intro x hxZ hlive
    by_cases hx : LftLe Γ (some x) (some γ)
    · exact .leDead (LftDead.killed Γ' (some γ))
        ((h.lftLe hx fun z hz he => hxZ (Option.some.inj he ▸ hz)).kill_mono (some γ))
    · have hdead : ¬ LftLive Γ x :=
        fun hlv => hlive (LftLive.kill_some_iff.mpr ⟨hlv, hx⟩)
      exact (h.2 x hxZ hdead).kill_mono (some γ)

theorem Ctx.LeExcept.substLifetimes (ρ : Equiv.Perm Lifetime) {Z : Finset Lifetime}
    {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ') :
    Ctx.LeExcept (Z.image ρ) (Γ.substLifetimes ρ) (Γ'.substLifetimes ρ) := by
  refine ⟨fun c hc => ?_, fun x hxZ hx => ?_⟩
  · rw [LftCtx.substLifetimes_constraints', Finset.mem_image] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact LftLe.substLifetimes ρ (a := some c₀.shorter) (b := some c₀.longer) (h.1 c₀ hc₀)
  · have hx' : ¬ LftLive Γ (ρ.symm x) := fun hl =>
      hx (by simpa using (LftLive.substLifetimes_iff ρ).mpr hl)
    have hxZ' : ρ.symm x ∉ Z := fun hm => hxZ (Finset.mem_image.mpr ⟨_, hm, by simp⟩)
    have := (h.2 _ hxZ' hx').substLifetimes ρ
    simpa [LftVar.rename] using this

/-- An ordering from a live lifetime of `Q` transfers to a context deriving every
    stored edge of `Q`. -/
private theorem LftLe.lift_live {Q R : LftCtx}
    (hedge : ∀ u v, (⟨u, v⟩ : LftConstraint) ∈ Q.constraints → LftLe R (some u) (some v))
    {a b : Option Lifetime} (h : LftLe Q a b) : LftLiveNonempty Q a → LftLe R a b := by
  induction h with
  | refl he => intro _; exact .refl he
  | assum hc => intro _; exact hedge _ _ hc
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (LftLiveNonempty.of_le ha h₁))
  | deadLe hd =>
      intro ha
      exact absurd ha (fun hl => by
        rcases hd with ⟨hn⟩ | _
        · exact hn hl
        · exact hl)

/-- **Opening a binder preserves a weakening except on `Z`**, for lifetimes fresh in
    `Γ`, and constraints whose endpoints are outside `Z`. -/
theorem Ctx.LeExcept.extend {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    {βs : List Lifetime} (hfresh : ∀ β ∈ βs, β ∉ Γ.live) {C : List LftOptConstraint}
    (hZC : ∀ c ∈ C, LftAvoids Z c.shorter ∧ LftAvoids Z c.longer) :
    Ctx.LeExcept Z (Γ.extend βs C) (Γ'.extend βs C) := by
  have hE' := LftCtx.extend_eq_killSet Γ' βs C
  have hsubl : ∀ x, x ∉ Z → x ∈ Γ'.live → x ∈ Γ.live :=
    fun x hxZ hx => Classical.byContradiction fun hn => (h.2 x hxZ hn).not_live hx
  have hpre : ∀ x, x ∉ Z → x ∈ (Γ'.extendPre βs C).live → x ∈ (Γ.extendPre βs C).live := by
    intro x hxZ hx
    rw [LftCtx.mem_extendPre_live] at hx ⊢
    exact hx.imp_left (hsubl x hxZ)
  have hdP' : ∀ x, x ∉ (Γ'.extendPre βs C).live → LftDead (Γ'.extend βs C) (some x) := by
    intro x hx
    rw [hE']
    exact LftDead.killSet_mono _ (.mem hx)
  have hii : ∀ x, x ∉ Z → x ∉ (Γ.extendPre βs C).live → LftDead (Γ'.extend βs C) (some x) :=
    fun x hxZ hx => hdP' x fun hx' => hx (hpre x hxZ hx')
  have hiii : ∀ k ∈ Γ.extendKilled βs C, LftDead (Γ'.extend βs C) (some k) := by
    intro k hk
    obtain ⟨_, c, hcC, hcs, hcl⟩ := LftCtx.mem_extendKilled.mp hk
    by_cases hk' : k ∈ (Γ'.extendPre βs C).live
    · rw [hE']
      refine LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr ⟨hk', c, hcC, hcs, ?_⟩)
      have hlZ := (hZC c hcC).2
      generalize c.longer = l at hcl hlZ
      cases hcl with
      | mem hn =>
          rename_i y
          exact .mem fun hy => hn (hpre y (fun hz => hlZ y hz rfl) hy)
      | empty => exact .empty
    · exact hdP' k hk'
  have hi : ∀ u v, (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints →
      LftLe (Γ'.extend βs C) (some u) (some v) := by
    intro u v huv
    rcases LftCtx.mem_extendPre_constraints huv with hΓ | ⟨⟨c, hcC, hcs, hcl⟩, _, _⟩
    · have hsub : Γ'.constraints ⊆ (Γ'.extendPre βs C).constraints :=
        fun _ h => Finset.mem_union_left _ h
      rcases LftLe.dead_or_of_constraints_subset hsub (h.1 _ hΓ) with hdu | hle
      · refine .deadLe (hdP' u fun hu' => ?_)
        have huΓ : u ∈ Γ.live := (Γ.liveValid _ hΓ).1
        rcases LftCtx.mem_extendPre_live.mp hu' with hu' | hu'
        · exact hdu.not_live hu'
        · exact hfresh u hu' huΓ
      · rw [hE']
        exact hle.killSet_mono _
    · by_cases hu' : u ∈ (Γ'.extendPre βs C).live
      · by_cases hv' : v ∈ (Γ'.extendPre βs C).live
        · rw [hE']
          exact (LftLe.assum
            (LftCtx.mem_extendPre_constraints_of hcC hcs hcl hu' hv')).killSet_mono _
        · refine .deadLe ?_
          rw [hE']
          exact LftDead.killSet_mem _
            (LftCtx.mem_extendKilled.mpr ⟨hu', c, hcC, hcs, by rw [hcl]; exact .mem hv'⟩)
      · exact .deadLe (hdP' u hu')
  rw [LftCtx.extend_eq_killSet Γ βs C]
  refine ⟨fun c hcm => hi _ _ (Finset.mem_filter.mp hcm).1, fun x hxZ hx => ?_⟩
  by_cases hxP : x ∈ (Γ.extendPre βs C).live
  · have hk : ∃ k ∈ Γ.extendKilled βs C,
        LftLe (Γ.extendPre βs C) (some x) (some k) :=
      Classical.byContradiction fun hn => hx (Finset.mem_filter.mpr ⟨hxP, hn⟩)
    obtain ⟨k, hkK, hle⟩ := hk
    exact LftDead.leDead (hiii k hkK) (LftLe.lift_live hi hle hxP)
  · exact hii x hxZ hxP

/-- The lifetimes of `Z` stay outside a killed context. -/
theorem LftCtx.avoids_kill {Z : Finset Lifetime} {Γ : LftCtx} (hΓ : ∀ z ∈ Z, z ∉ Γ.live)
    (γ : Option Lifetime) : ∀ z ∈ Z, z ∉ (Γ.kill γ).live := by
  rcases γ with _ | γ
  · exact hΓ
  · intro z hz hl
    exact hΓ z hz (LftLive.kill_some_iff.mp hl).1

/-- **`AdtLftForgettable` survives a weakening except on `Z`**, the witness sending the
    lifetimes of `Z` (dead and unconstrained) to `∅`. -/
theorem AdtLftForgettable.leExcept {D : DeclCtx} {Z : Finset Lifetime} {Γ Γ' : LftCtx}
    {T : String} {αs : List (Option Lifetime)} (h : AdtLftForgettable D Γ T αs)
    (hΓ' : Ctx.LeExcept Z Γ Γ') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (hαs : ∀ α ∈ αs, LftAvoids Z α) : AdtLftForgettable D Γ' T αs := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hcons⟩ := h
  let e : Option Lifetime → Option Lifetime := fun o => match o with
    | some z => if z ∈ Z then none else some z
    | none => none
  have he : ∀ o, LftAvoids Z (e o) := by
    rintro (_ | z) y hy he'
    · cases he'
    · simp only [e] at he'
      split at he'
      · cases he'
      · rename_i hz
        injection he' with he'
        exact hz (he' ▸ hy)
  have hZconstr : ∀ z ∈ Z, ∀ c ∈ Γ.constraints, c.longer ≠ z ∧ c.shorter ≠ z :=
    fun z hz c hc => ⟨fun he' => hΓZ z hz (he' ▸ (Γ.liveValid c hc).2),
      fun he' => hΓZ z hz (he' ▸ (Γ.liveValid c hc).1)⟩
  -- an ordering in `Γ` gives one in `Γ'` between the images of its endpoints
  have hmap : ∀ a b : Option Lifetime, LftLe Γ a b → LftLe Γ' (e a) (e b) := by
    intro a b hab
    rcases b with _ | b
    · rcases a with _ | a
      · exact .refl rfl
      · simp only [e]
        split
        · exact .refl rfl
        · rename_i ha
          exact .deadLe (hΓ'.lftDead (LftDead.empty.leDead hab) fun z hz he' =>
            ha (Option.some.inj he' ▸ hz))
    · by_cases hbZ : b ∈ Z
      · -- below a lifetime of `Z` lie only itself and dead lifetimes
        rcases LftLe.eq_or_dead_of_not_longer' (γ := b)
            (fun c hc => (hZconstr b hbZ c hc).1) hab rfl with rfl | hd
        · exact .refl rfl
        · rcases a with _ | a
          · exact .deadLe .empty
          · simp only [e]
            split
            · exact .deadLe .empty
            · rename_i ha
              exact .deadLe (hΓ'.lftDead hd fun z hz he' => ha (Option.some.inj he' ▸ hz))
      · have hb : e (some b) = some b := by simp [e, hbZ]
        rw [hb]
        rcases a with _ | a
        · exact .deadLe .empty
        · by_cases haZ : a ∈ Z
          · simp only [e, if_pos haZ]
            exact .deadLe .empty
          · have ha : e (some a) = some a := by simp [e, haZ]
            rw [ha]
            exact hΓ'.lftLe hab fun z hz he' => haZ (Option.some.inj he' ▸ hz)
  have hfix : ∀ α ∈ αs, e α = α := by
    rintro (_ | a) hα
    · rfl
    · have : a ∉ Z := fun hz => hαs _ hα a hz rfl
      simp [e, this]
  refine ⟨T_d, hd, αs'.map e, by simpa using hlen, fun i hi => ?_, fun c hc => ?_⟩
  · have hc' := hcomp i hi
    simp only [List.getElem_map]
    rw [← hfix _ (List.getElem_mem hi)]
    cases hv : T_d.lftVariance i with
    | covariant =>
        rw [hv] at hc'
        exact hmap _ _ hc'
    | contravariant =>
        rw [hv] at hc'
        exact hmap _ _ hc'
    | invariant =>
        rw [hv] at hc'
        exact ⟨hmap _ _ hc'.1, hmap _ _ hc'.2⟩
  · have hl := hmap _ _ (hcons c hc)
    rw [TypeDecl.lftArg_map (f := e) rfl, TypeDecl.lftArg_map (f := e) rfl] at hl
    exact hl

/-! ### Avoiding `Z` in the components of a type -/

/-- `Z` avoids the direct component of a type it avoids. -/
macro "avoid_sub " h:term : tactic =>
  `(tactic| (intro z hz hm; refine $h z hz ?_; simp only [Value.allLifetimes, Finset.mem_union]; tauto))

/-- `Z` avoids an element of a list component of a type it avoids. -/
macro "avoid_get " h:term : tactic =>
  `(tactic| (intro z hz hm; refine $h z hz ?_; simp only [Value.allLifetimes, Finset.mem_union]; have := Values.mem_foldl_allLifetimes (acc := ∅) (List.getElem_mem _) hm; tauto))

/-- A lifetime of a type `Z` avoids is outside `Z`. -/
macro "avoid_lft " h:term : tactic =>
  `(tactic| (intro z hz he; refine $h z hz ?_; subst he; simp [Value.allLifetimes, LftVar.freeLifetimes, LftVar.toFree?]))

private theorem avoid_lfts {Z : Finset Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} (h : ∀ z ∈ Z, z ∉ (Value.adt T (αs.map LftVar.ofOpt) τs).allLifetimes) :
    ∀ α ∈ αs, LftAvoids Z α := by
  intro α hα z hz he
  apply h z hz
  subst he
  simp only [Value.allLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    List.mem_map]
  exact Or.inl ⟨_, ⟨some z, hα, rfl⟩, by simp [LftVar.ofOpt, LftVar.toFree?]⟩

private theorem avoid_fieldTypes {Z : Finset Lifetime} {T_d : TypeDecl} {n : Nat}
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

private theorem avoid_list {Z : Finset Lifetime} {τs : List Value}
    (h : ∀ z ∈ Z, z ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅) :
    ∀ τ ∈ τs, ∀ z ∈ Z, z ∉ τ.allLifetimes :=
  fun _ hτ z hz hm => h z hz (Values.mem_foldl_allLifetimes hτ hm)

/-! ### Renaming `Z` away -/

/-- A permutation fixing `X` and sending `Z` (outside `X`) outside `Y` and `X`. -/
theorem exists_swap_away (Z X Y : Finset Lifetime) (hZX : ∀ z ∈ Z, z ∉ X) :
    ∃ ρ : Equiv.Perm Lifetime, (∀ x ∈ X, ρ x = x) ∧ (∀ z ∈ Z, ρ z ∉ Y ∧ ρ z ∉ X) := by
  have hfr : Fresh Z.card Z.toList X := by
    refine ⟨Finset.length_toList Z, Finset.nodup_toList Z, ?_⟩
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_toList, Finset.notMem_empty,
      iff_false, not_and]
    exact hZX x
  obtain ⟨βs', ρ, hfr', hmap, hfix, hβ'X, -⟩ := Fresh.exists_swap (Y := Y) hfr
  refine ⟨ρ, hfix, fun z hz => ?_⟩
  have hm : ρ z ∈ βs' := hmap ▸ List.mem_map_of_mem (Finset.mem_toList.mpr hz)
  exact ⟨hfr'.not_mem hm, hβ'X _ hm⟩

/-- The lifetimes of the optional lifetimes of a set. -/
def LftSet.lifetimes (Α : LftSet) : Finset Lifetime := Α.biUnion fun o => o.toList.toFinset

theorem LftSet.image_eq_self {ρ : Lifetime → Lifetime} {Α : LftSet}
    (h : ∀ x ∈ Α.lifetimes, ρ x = x) : Α.image (Option.map ρ) = Α := by
  conv_rhs => rw [← Finset.image_id (s := Α)]
  refine Finset.image_congr fun o ho => ?_
  rcases o with _ | x
  · rfl
  · simp only [Option.map_some, id, Option.some.injEq]
    exact h x (Finset.mem_biUnion.mpr ⟨_, ho, by simp⟩)

/-- An endpoint of an opened constraint is opening lifetime or a lifetime of the
    constraints. -/
theorem LftVarConstraint.openFree_endpoints {βs : List Lifetime} {C : List LftVarConstraint}
    {c : LftOptConstraint} (hc : c ∈ LftVarConstraint.openFree (βs.map some) C) :
    (∀ x, c.shorter = some x → x ∈ βs ∨ x ∈ LftVarConstraint.lifetimes C) ∧
      (∀ x, c.longer = some x → x ∈ βs ∨ x ∈ LftVarConstraint.lifetimes C) := by
  simp only [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
    List.map_map, List.mem_map, Function.comp] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  have key : ∀ (y : Option LftVar), (∀ a ∈ LftVar.freeLifetimes y,
      a ∈ LftVarConstraint.lifetimes C) →
      ∀ x, LftVar.toFree? (y.bind (LftVar.openLft 0 (βs.map some))) = some x →
        x ∈ βs ∨ x ∈ LftVarConstraint.lifetimes C := by
    intro y hy x hx
    rcases y with _ | (a | ⟨d, i⟩)
    · simp [LftVar.toFree?] at hx
    · simp only [Option.bind_some, LftVar.openLft, LftVar.toFree?, Option.some.injEq] at hx
      subst hx
      exact Or.inr (hy _ (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
    · simp only [Option.bind_some, LftVar.openLft] at hx
      split at hx
      · split at hx
        · rename_i β hβ
          simp only [List.getElem?_map] at hβ
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hβ
          simp [LftVar.ofOpt, LftVar.toFree?] at hx
          subst hx
          exact Or.inl (List.mem_of_getElem? hb)
        · simp [LftVar.toFree?] at hx
      · simp [LftVar.toFree?] at hx
  refine ⟨key _ fun a ha => LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl ha⟩,
    key _ fun a ha => LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr ha⟩⟩

theorem LftCtx.mem_extend_live {Γ : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    {x : Lifetime} (h : x ∈ (Γ.extend βs C).live) : x ∈ Γ.live ∨ x ∈ βs := by
  rw [LftCtx.extend_eq_killSet] at h
  exact LftCtx.mem_extendPre_live.mp (Finset.mem_filter.mp h).1

/-! ### The function-pointer rules -/

/-- The renaming of a function-pointer premise for a weakening except on `Z`: the
    opened lifetimes `β⃗` are exchanged with lifetimes `β⃗'` fresh for the weakening and
    for `Z`; the weakening, renamed back, is a weakening of the opened context except
    on `Z₂ = ρ⁻¹(Z)`, which avoids `β⃗`. -/
theorem fnPtr_leExcept_setup {Γ Γ'' : LftCtx} {Z : Finset Lifetime}
    (hle : Ctx.LeExcept Z Γ Γ'') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live) {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hz₀ : ∀ z ∈ Z, z ∉ (Value.fnPtr n C τs τ).allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ (Value.fnPtr n C' τs' τ').allLifetimes)
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes)) :
    ∃ (βs' : List Lifetime) (ρ : Equiv.Perm Lifetime) (Z₂ : Finset Lifetime),
      Fresh n βs' (Γ''.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n C' τs' τ').allLifetimes) ∧ βs.map ρ = βs' ∧
      (∀ x ∈ (Value.fnPtr n C τs τ).allLifetimes, ρ x = x) ∧
      (∀ x ∈ (Value.fnPtr n C' τs' τ').allLifetimes, ρ x = x) ∧
      Ctx.LeExcept Z₂ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C'))
        ((Γ''.substLifetimes ρ.symm).extend βs (LftVarConstraint.openFree (βs.map some) C')) ∧
      (∀ z ∈ Z₂, z ∉ βs) ∧ (∀ z ∈ Z₂, z ∉ Γ.live) ∧
      (∀ z ∈ Z₂, z ∉ (Value.fnPtr n C τs τ).allLifetimes) ∧
      (∀ z ∈ Z₂, z ∉ (Value.fnPtr n C' τs' τ').allLifetimes) ∧
      ((Γ''.substLifetimes ρ.symm).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).substLifetimes ρ =
        Γ''.extend βs' (LftVarConstraint.openFree (βs'.map some) C') := by
  obtain ⟨βs', ρ, hfr', hmap, hfixX, hβ'X, -⟩ := Fresh.exists_swap
    (Y := Γ''.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes ∪ Z) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx =>
    hfixX x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hfix₀ : ∀ x ∈ (Value.fnPtr n C τs τ).allLifetimes, ρ x = x := fun x hx =>
    hfixX x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hfix₁ : ∀ x ∈ (Value.fnPtr n C' τs' τ').allLifetimes, ρ x = x := fun x hx =>
    hfixX x (Finset.mem_union_right _ hx)
  have hsymm : ∀ x, ρ x = x → ρ.symm x = x := fun x hx => by
    conv_lhs => rw [← hx]
    simp
  have hfixΓ' : ∀ x ∈ Γ.lifetimes, ρ.symm x = x := fun x hx => hsymm x (hfixΓ x hx)
  have hle₂ : Ctx.LeExcept (Z.image ρ.symm) Γ (Γ''.substLifetimes ρ.symm) := by
    have := hle.substLifetimes ρ.symm
    rwa [LftCtx.substLifetimes_eq_self ρ.symm hfixΓ'] at this
  have hliveL : ∀ x ∈ Γ.live, x ∈ Γ.lifetimes := fun x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)
  have hβΓ : ∀ β ∈ βs, β ∉ Γ.live := fun β hβ hl =>
    hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (hliveL β hl)))
  have hβ₀ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ).allLifetimes := fun β hβ hl =>
    hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_right _ hl))
  have hβ₁ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C' τs' τ').allLifetimes := fun β hβ hl =>
    hfr.not_mem hβ (Finset.mem_union_right _ hl)
  -- the members of `Z₂ = ρ⁻¹(Z)`
  have hZ₂ : ∀ z ∈ Z.image ρ.symm, ∃ y ∈ Z, z = ρ.symm y := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨y, hy, rfl⟩
  have hβ'Z : ∀ y ∈ Z, y ∉ βs' := fun y hy hm => hfr'.not_mem hm (Finset.mem_union_right _ hy)
  have hZ₂β : ∀ z ∈ Z.image ρ.symm, z ∉ βs := by
    intro z hz hm
    obtain ⟨y, hy, rfl⟩ := hZ₂ z hz
    have : ρ (ρ.symm y) ∈ βs' := hmap ▸ List.mem_map_of_mem hm
    simp only [Equiv.apply_symm_apply] at this
    exact hβ'Z y hy this
  -- a member of `Z₂` outside `β⃗` is a member of `Z`, outside `β⃗'`
  have hZ₂fix : ∀ z ∈ Z.image ρ.symm, ∀ S : Finset Lifetime, (∀ x ∈ S, ρ x = x) →
      (∀ y ∈ Z, y ∉ S) → z ∉ S := by
    intro z hz S hS hZS hm
    obtain ⟨y, hy, rfl⟩ := hZ₂ z hz
    have := hS _ hm
    simp only [Equiv.apply_symm_apply] at this
    exact hZS y hy (this ▸ hm)
  have hZC : ∀ c ∈ LftVarConstraint.openFree (βs.map some) C',
      LftAvoids (Z.image ρ.symm) c.shorter ∧ LftAvoids (Z.image ρ.symm) c.longer := by
    intro c hc
    obtain ⟨hs, hl⟩ := LftVarConstraint.openFree_endpoints hc
    obtain ⟨hC₁, -, -⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
      (τ := τ')
    refine ⟨fun z hz he => ?_, fun z hz he => ?_⟩
    · rcases hs z he with h | h
      · exact hZ₂β z hz h
      · exact hZ₂fix z hz _ hfix₁ hz₁ (hC₁ z h)
    · rcases hl z he with h | h
      · exact hZ₂β z hz h
      · exact hZ₂fix z hz _ hfix₁ hz₁ (hC₁ z h)
  refine ⟨βs', ρ, Z.image ρ.symm, hfr'.mono fun x hx => Finset.mem_union_left _ hx, hmap,
    hfix₀, hfix₁, hle₂.extend hβΓ hZC, hZ₂β,
    fun z hz hl => hZ₂fix z hz _ (fun x hx => hfixΓ x hx) (fun y hy hm => ?_) (hliveL z hl),
    fun z hz => hZ₂fix z hz _ hfix₀ hz₀, fun z hz => hZ₂fix z hz _ hfix₁ hz₁, ?_⟩
  · simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
      at hm
    rcases hm with (hm | hm) | (⟨c, hc, he⟩ | ⟨c, hc, he⟩)
    · exact hΓZ y hy hm
    · exact hΓZ y hy (Γ.frozenLive hm)
    · exact hΓZ y hy (he ▸ (Γ.liveValid c hc).1)
    · exact hΓZ y hy (he ▸ (Γ.liveValid c hc).2)
  · obtain ⟨hC₁, -, -⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
      (τ := τ')
    rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hmap,
      LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix₁ x (hC₁ x hx)),
      LftCtx.substLifetimes_symm']

/-- **`SharedSubtype-FnPtr` across a weakening except on `Z`.** -/
theorem SharedSubtype.fnPtr_of_leExcept {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ'' : LftCtx} {Z : Finset Lifetime}
    (hle : Ctx.LeExcept Z Γ Γ'') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live) {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hz₀ : ∀ z ∈ Z, z ∉ (Value.fnPtr n C τs τ).allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ (Value.fnPtr n C' τs' τ').allLifetimes)
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hsat : (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs.map some) C))
    (hargs : ∀ k (hk : k < τs.length) (Γ₂ : LftCtx) (Z₂ : Finset Lifetime),
      Ctx.LeExcept Z₂ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ₂ →
      (∀ z ∈ Z₂, z ∉ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).live) →
      (∀ z ∈ Z₂, z ∉ ((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)).allLifetimes) →
      (∀ z ∈ Z₂, z ∉ (τs[k].openBody (βs.map some)).allLifetimes) →
      SharedSubtype D Δ Γ₂ (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some)))
    (hret : ∀ (Γ₂ : LftCtx) (Z₂ : Finset Lifetime),
      Ctx.LeExcept Z₂ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ₂ →
      (∀ z ∈ Z₂, z ∉ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).live) →
      (∀ z ∈ Z₂, z ∉ (τ.openBody (βs.map some)).allLifetimes) →
      (∀ z ∈ Z₂, z ∉ (τ'.openBody (βs.map some)).allLifetimes) →
      SharedSubtype D Δ Γ₂ (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) :
    SharedSubtype D Δ Γ'' (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') := by
  obtain ⟨βs', ρ, Z₂, hfr', hmap, hfix₀, hfix₁, hext, hZ₂β, hZ₂Γ, hZ₂₀, hZ₂₁, hρext⟩ :=
    fnPtr_leExcept_setup hle hΓZ hz₀ hz₁ hfr
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
    (τ := τ')
  have hΓd : ∀ z ∈ Z₂, z ∉ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).live :=
    fun z hz hl => (LftCtx.mem_extend_live hl).elim (hZ₂Γ z hz) (hZ₂β z hz)
  have hopenZ : ∀ x : Value, (∀ y ∈ x.allLifetimes, y ∈ (Value.fnPtr n C τs τ).allLifetimes ∨
      y ∈ (Value.fnPtr n C' τs' τ').allLifetimes) →
      ∀ z ∈ Z₂, z ∉ (x.openBody (βs.map some)).allLifetimes := by
    intro x hx z hz hm
    rcases Value.mem_allLifetimes_openBody hm with h | h
    · rcases hx z h with h' | h'
      · exact hZ₂₀ z hz h'
      · exact hZ₂₁ z hz h'
    · exact hZ₂β z hz h
  have hclosed : ∀ C₀ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₀, ρ x = x) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some) C₀) := by
    intro C₀ hfix h
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody, hmap,
      LftVarConstraint.substLifetimes_eq_self hfix] at h
    exact h
  have hopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, ρ y = y) →
      (x.openBody (βs.map some)).substLifetimes ρ = x.openBody (βs'.map some) := by
    intro x hx
    rw [Value.substLifetimes_openBody, hmap, Value.substLifetimes_eq_self hx]
  have hsat' : (Γ''.extend βs' (LftVarConstraint.openFree (βs'.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs'.map some) C) := by
    intro c hc
    have hc' : c ∈ LftOptConstraint.substLifetimes ρ
        (LftVarConstraint.openFree (βs.map some) C) := by
      rw [LftVarConstraint.substLifetimes_openFree, hmap,
        LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix₀ x (hC₀ x hx))]
      exact hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc'
    rw [← hρext]
    refine LftLe.substLifetimes ρ (hext.lftLe (hsat c₀ hc₀) fun z hz he => ?_)
    rcases (LftVarConstraint.openFree_endpoints hc₀).1 z he with h | h
    · exact hZ₂β z hz h
    · exact hZ₂₀ z hz (hC₀ z h)
  refine .fnPtr rfl rfl hlen hfr' (hclosed C' (fun x hx => hfix₁ x (hC₁ x hx)) hC') rfl
    (hclosed C (fun x hx => hfix₀ x (hC₀ x hx)) hC) hsat' ?_ ?_
  · intro k hk
    have hk' : k < τs'.length := hlen ▸ hk
    have h := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).1
      (hargs k hk _ Z₂ hext hΓd
        (hopenZ _ fun y hy => Or.inr (hτs₁ _ (List.getElem_mem hk') y hy))
        (hopenZ _ fun y hy => Or.inl (hτs₀ _ (List.getElem_mem hk) y hy))) (σ := ρ)
    rw [hρext, hopen _ (fun y hy => hfix₁ y (hτs₁ _ (List.getElem_mem hk') y hy)),
      hopen _ (fun y hy => hfix₀ y (hτs₀ _ (List.getElem_mem hk) y hy))] at h
    exact h
  · have h := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).1
      (hret _ Z₂ hext hΓd (hopenZ _ fun y hy => Or.inl (hτ₀ y hy))
        (hopenZ _ fun y hy => Or.inr (hτ₁ y hy))) (σ := ρ)
    rw [hρext, hopen _ (fun y hy => hfix₀ y (hτ₀ y hy)),
      hopen _ (fun y hy => hfix₁ y (hτ₁ y hy))] at h
    exact h

/-- **`Subtype-FnPtr` across a weakening except on `Z`.** -/
theorem Subtype.fnPtr_of_leExcept {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ'' : LftCtx} {Z : Finset Lifetime}
    (hle : Ctx.LeExcept Z Γ Γ'') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live) {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hz₀ : ∀ z ∈ Z, z ∉ (Value.fnPtr n C τs τ).allLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ (Value.fnPtr n C' τs' τ').allLifetimes)
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hsat : (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs.map some) C))
    (hargs : ∀ k (hk : k < τs.length) (Γ₂ : LftCtx) (Z₂ : Finset Lifetime),
      Ctx.LeExcept Z₂ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ₂ →
      (∀ z ∈ Z₂, z ∉ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).live) →
      (∀ z ∈ Z₂, z ∉ ((τs'[k]'(hlen ▸ hk)).openBody (βs.map some)).allLifetimes) →
      (∀ z ∈ Z₂, z ∉ (τs[k].openBody (βs.map some)).allLifetimes) →
      Subtype D Δ Γ₂ ∅ (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some)))
    (hret : ∀ (Γ₂ : LftCtx) (Z₂ : Finset Lifetime),
      Ctx.LeExcept Z₂ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ₂ →
      (∀ z ∈ Z₂, z ∉ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).live) →
      (∀ z ∈ Z₂, z ∉ (τ.openBody (βs.map some)).allLifetimes) →
      (∀ z ∈ Z₂, z ∉ (τ'.openBody (βs.map some)).allLifetimes) →
      Subtype D Δ Γ₂ ∅ (τ.openBody (βs.map some)) (τ'.openBody (βs.map some))) :
    ∀ {Α : LftSet}, Subtype D Δ Γ'' Α (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') := by
  intro Α
  obtain ⟨βs', ρ, Z₂, hfr', hmap, hfix₀, hfix₁, hext, hZ₂β, hZ₂Γ, hZ₂₀, hZ₂₁, hρext⟩ :=
    fnPtr_leExcept_setup hle hΓZ hz₀ hz₁ hfr
  obtain ⟨hC₀, hτs₀, hτ₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  obtain ⟨hC₁, hτs₁, hτ₁⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
    (τ := τ')
  have hΓd : ∀ z ∈ Z₂, z ∉ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C')).live :=
    fun z hz hl => (LftCtx.mem_extend_live hl).elim (hZ₂Γ z hz) (hZ₂β z hz)
  have hopenZ : ∀ x : Value, (∀ y ∈ x.allLifetimes, y ∈ (Value.fnPtr n C τs τ).allLifetimes ∨
      y ∈ (Value.fnPtr n C' τs' τ').allLifetimes) →
      ∀ z ∈ Z₂, z ∉ (x.openBody (βs.map some)).allLifetimes := by
    intro x hx z hz hm
    rcases Value.mem_allLifetimes_openBody hm with h | h
    · rcases hx z h with h' | h'
      · exact hZ₂₀ z hz h'
      · exact hZ₂₁ z hz h'
    · exact hZ₂β z hz h
  have hclosed : ∀ C₀ : List LftVarConstraint, (∀ x ∈ LftVarConstraint.lifetimes C₀, ρ x = x) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C₀) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some) C₀) := by
    intro C₀ hfix h
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody, hmap,
      LftVarConstraint.substLifetimes_eq_self hfix] at h
    exact h
  have hopen : ∀ x : Value, (∀ y ∈ x.allLifetimes, ρ y = y) →
      (x.openBody (βs.map some)).substLifetimes ρ = x.openBody (βs'.map some) := by
    intro x hx
    rw [Value.substLifetimes_openBody, hmap, Value.substLifetimes_eq_self hx]
  have hsat' : (Γ''.extend βs' (LftVarConstraint.openFree (βs'.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs'.map some) C) := by
    intro c hc
    have hc' : c ∈ LftOptConstraint.substLifetimes ρ
        (LftVarConstraint.openFree (βs.map some) C) := by
      rw [LftVarConstraint.substLifetimes_openFree, hmap,
        LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix₀ x (hC₀ x hx))]
      exact hc
    obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc'
    rw [← hρext]
    refine LftLe.substLifetimes ρ (hext.lftLe (hsat c₀ hc₀) fun z hz he => ?_)
    rcases (LftVarConstraint.openFree_endpoints hc₀).1 z he with h | h
    · exact hZ₂β z hz h
    · exact hZ₂₀ z hz (hC₀ z h)
  refine .fnPtr rfl rfl hlen hfr' (hclosed C' (fun x hx => hfix₁ x (hC₁ x hx)) hC') rfl
    (hclosed C (fun x hx => hfix₀ x (hC₀ x hx)) hC) hsat' ?_ ?_
  · intro k hk
    have hk' : k < τs'.length := hlen ▸ hk
    have h := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1
      (hargs k hk _ Z₂ hext hΓd
        (hopenZ _ fun y hy => Or.inr (hτs₁ _ (List.getElem_mem hk') y hy))
        (hopenZ _ fun y hy => Or.inl (hτs₀ _ (List.getElem_mem hk) y hy))) (σ := ρ)
    rw [hρext, hopen _ (fun y hy => hfix₁ y (hτs₁ _ (List.getElem_mem hk') y hy)),
      hopen _ (fun y hy => hfix₀ y (hτs₀ _ (List.getElem_mem hk) y hy)),
      Finset.image_empty] at h
    exact h
  · have h := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1
      (hret _ Z₂ hext hΓd (hopenZ _ fun y hy => Or.inl (hτ₀ y hy))
        (hopenZ _ fun y hy => Or.inr (hτ₁ y hy))) (σ := ρ)
    rw [hρext, hopen _ (fun y hy => hfix₀ y (hτ₀ y hy)),
      hopen _ (fun y hy => hfix₁ y (hτ₁ y hy)), Finset.image_empty] at h
    exact h

/-! ### Renaming `Z` away from a middle type -/

theorem Ctx.LeExcept.rename_away {Z : Finset Lifetime} {Γ Γ' : LftCtx}
    (hle : Ctx.LeExcept Z Γ Γ') (X W : Finset Lifetime) (hZX : ∀ z ∈ Z, z ∉ X)
    (hΓX : ∀ x ∈ Γ.lifetimes, x ∈ X) :
    ∃ ρ : Equiv.Perm Lifetime, (∀ x ∈ X, ρ x = x) ∧ (∀ x ∈ X, ρ.symm x = x) ∧
      Ctx.LeExcept (Z.image ρ) Γ (Γ'.substLifetimes ρ) ∧
      (∀ z ∈ Z.image ρ, z ∉ W ∧ z ∉ X) := by
  obtain ⟨ρ, hfix, hZ⟩ := exists_swap_away Z X W hZX
  have hfix' : ∀ x ∈ X, ρ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    simp
  refine ⟨ρ, hfix, hfix', ?_, fun z hz => ?_⟩
  · have := hle.substLifetimes ρ
    rwa [LftCtx.substLifetimes_eq_self ρ fun x hx => hfix x (hΓX x hx)] at this
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact hZ y hy

theorem LftCtx.live_sub_lifetimes (Γ : LftCtx) : ∀ x ∈ Γ.live, x ∈ Γ.lifetimes := fun x hx => by
  simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx)

theorem LftCtx.lifetimes_sub_live (Γ : LftCtx) : ∀ x ∈ Γ.lifetimes, x ∈ Γ.live := by
  intro x hx
  simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with (hx | hx) | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact hx
  · exact Γ.frozenLive hx
  · exact (Γ.liveValid c hc).1
  · exact (Γ.liveValid c hc).2

theorem LftSet.lifetimes_insert {Z : Finset Lifetime} {Α : LftSet} {β : Option Lifetime}
    (hΑ : ∀ z ∈ Z, z ∉ Α.lifetimes) (hβ : LftAvoids Z β) :
    ∀ z ∈ Z, z ∉ (insert β Α).lifetimes := by
  intro z hz hm
  simp only [LftSet.lifetimes, Finset.mem_biUnion, Finset.mem_insert] at hm
  obtain ⟨o, ho, hzo⟩ := hm
  rcases ho with rfl | ho
  · rcases o with _ | x
    · simp at hzo
    · simp at hzo
      exact hβ z hz (by rw [hzo])
  · exact hΑ z hz (Finset.mem_biUnion.mpr ⟨o, ho, hzo⟩)

theorem LftSet.lifetimes_filterLe {Z : Finset Lifetime} {Γ : LftCtx} (hΓZ : ∀ z ∈ Z, z ∉ Γ.live)
    (μ : Option Lifetime) (Α : LftSet) : ∀ z ∈ Z, z ∉ (LftSet.filterLe Γ μ Α).lifetimes := by
  intro z hz hm
  simp only [LftSet.lifetimes, Finset.mem_biUnion] at hm
  obtain ⟨o, ho, hzo⟩ := hm
  obtain ⟨hl, -⟩ := LftSet.mem_filterLe.mp ho
  rcases o with _ | x
  · simp at hzo
  · simp at hzo
    subst hzo
    exact hΓZ _ hz hl

theorem LftSet.lifetimes_empty {Z : Finset Lifetime} : ∀ z ∈ Z, z ∉ (∅ : LftSet).lifetimes := by
  intro z _ hm
  simp [LftSet.lifetimes] at hm

theorem LftSet.avoids_of_mem {Z : Finset Lifetime} {Α : LftSet} (hΑ : ∀ z ∈ Z, z ∉ Α.lifetimes)
    {β : Option Lifetime} (hβ : β ∈ Α) : LftAvoids Z β := by
  intro z hz he
  subst he
  exact hΑ z hz (Finset.mem_biUnion.mpr ⟨_, hβ, by simp⟩)

/-! ### Weakening except on `Z` -/

set_option maxHeartbeats 1600000 in
/-- **The subtyping judgements survive a weakening except on `Z`**, `Z` avoiding the
    context, the compared types and the index. Proven together: the judgements are
    mutually defined. -/
theorem subtypeBlock_leExcept {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → SharedSubtype D Δ Γ' v₀ v₁) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        Subtype D Δ Γ' Α v₀ v₁) Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v) Γ Α inside v h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → SharedSubtype D Δ Γ' v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.allLifetimes) → SharedSubtypeV D Δ Γ' p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        Subtype D Δ Γ' Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.allLifetimes) → SubtypeV D Δ Γ' p τ τ')
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → SharedSubtype D Δ Γ' v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.allLifetimes) → SharedSubtypeV D Δ Γ' p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        Subtype D Δ Γ' Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.allLifetimes) → SubtypeV D Δ Γ' p τ τ')
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Forgettable.rec D Δ
      (fun Γ v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → SharedSubtype D Δ Γ' v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.allLifetimes) → SharedSubtypeV D Δ Γ' p τ τ')
      (fun Γ Α v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.allLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.allLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        Subtype D Δ Γ' Α v₀ v₁)
      (fun Γ p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.allLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.allLifetimes) → SubtypeV D Δ Γ' p τ τ')
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.allLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue => intros; exact .literalValue (by assumption) (by assumption)
  case sSymbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ _ ih Γ' Z hΓ hΓZ _ _
      exact .symbolicSubtype he₀ he₁
        (ih Γ' Z hΓ hΓZ (by simp [Value.allLifetimes]) (by simp [Value.allLifetimes]))
  case sIfThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ Γ' Z hΓ hΓZ hz₀ hz₁
      subst he₀ he₁
      exact .ifThenElse rfl rfl (ih₀ Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
        (ih₁ Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case sRefl => intros; rename_i heq _ _ _ _ _ _; exact SharedSubtype.refl heq
  case sResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf Γ' Z hΓ hΓZ hz₀ hz₁
      subst he₀ he₁
      exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀)) hp
        (ihc Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
        (ihf Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case sResBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf Γ' Z hΓ hΓZ hz₀ hz₁
      subst he₀ he₁
      exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
        (ihp Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
        (ihf Γ' Z hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀))
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf Γ' Z hΓ hΓZ hz₀ hz₁
      subst he₀ he₁
      exact .resLoanActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀)) hpc hcf
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ hd Γ' Z hΓ hΓZ hz₀ hz₁
      subst he₀ he₁
      exact .resBorrowActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf Γ' Z hΓ hΓZ hz₀ hz₁
      subst he₀ he₁
      exact .resLoanDeadRight rfl rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
  case sResBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _
      exact .resBorrowRight he₀ he₁
  case sTransRule =>
      intros; rename_i Γ τ₀ τ₁ τ₂ _ _ ih₀ ih₁ Γ' Z hΓ hΓZ hz₀ hz₂
      obtain ⟨ρ, hfix, hfix', hle', hZ'⟩ := hΓ.rename_away
        (Γ.lifetimes ∪ τ₀.allLifetimes ∪ τ₂.allLifetimes) τ₁.allLifetimes
        (fun z hz hm => by
          simp only [Finset.mem_union] at hm
          rcases hm with (hm | hm) | hm
          · exact hΓZ z hz (LftCtx.lifetimes_sub_live _ z hm)
          · exact hz₀ z hz hm
          · exact hz₂ z hz hm)
        (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      have hX : ∀ z ∈ Z.image ρ, z ∉ Γ.lifetimes ∪ τ₀.allLifetimes ∪ τ₂.allLifetimes :=
        fun z hz => (hZ' z hz).2
      have h := SharedSubtype.transRule
        (ih₀ _ _ hle' (fun z hz hl => hX z hz (by
            simp only [Finset.mem_union]
            exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes _ z hl))))
          (fun z hz hm => hX z hz (by simp [hm])) (fun z hz => (hZ' z hz).1))
        (ih₁ _ _ hle' (fun z hz hl => hX z hz (by
            simp only [Finset.mem_union]
            exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes _ z hl))))
          (fun z hz => (hZ' z hz).1) (fun z hz hm => hX z hz (by simp [hm])))
      have h' := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).1 h (σ := ρ.symm)
      rwa [LftCtx.substLifetimes_symm,
        Value.substLifetimes_eq_self fun x hx => hfix' x (by simp [hx]),
        Value.substLifetimes_eq_self fun x hx => hfix' x (by simp [hx])] at h'
  case sMutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.mutBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
        (ihp Γ' Z hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀))
        (ihc Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case sShrBorrow =>
      intros; rename_i he0 he1 hlt _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.shrBorrow rfl rfl (hΓ.lftLe hlt (by avoid_lft hz₁))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case sMutLoan =>
      intros; rename_i he0 he1 hlt _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.mutLoan rfl rfl (hΓ.lftLe hlt (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case sShrLoan =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.shrLoan rfl rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case sBox =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.box rfl rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case sTuple =>
      intros; rename_i he0 he1 hlen _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.tuple rfl rfl hlen (fun i hi =>
        ih i hi Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁))
  case sBot =>
      intros; rename_i he0 he1 hcompat _ _ _ _ _ _
      exact SharedSubtype.bot he0 he1 hcompat
  case sMutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁)
  case sShrLoanLeft =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.shrLoanLeft rfl rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁)
  case sMutLoanRight =>
      intros; rename_i α _ _ he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.mutLoanRight rfl rfl
        (ih _ Z (hΓ.kill α) (LftCtx.avoids_kill hΓZ α) hz₀ (by avoid_sub hz₁))
  case sShrLoanRight =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.shrLoanRight rfl rfl (ih Γ' Z hΓ hΓZ hz₀ (by avoid_sub hz₁))
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ ihs Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.adt rfl rfl hd hlenα
        (fun i hi => (hlft i hi).leExcept hΓ (avoid_lfts hz₀ _ (List.getElem_mem _))
          (avoid_lfts hz₁ _ (List.getElem_mem _)))
        hlenτ (fun j hj => ihs j hj Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁))
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1
      exact SharedSubtype.cons rfl rfl hlenτ hargs hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁))
  case sConsAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1 hfields
      exact SharedSubtype.consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ (by avoid_get hz₀)
          (avoid_fieldTypes (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
            simp only [Value.allLifetimes, Finset.mem_union]
            exact Or.inr (Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _)))
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Γ' Z hΓ hΓZ hz₀ hz₁
      subst he0 he1 hfields
      exact SharedSubtype.adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ
          (avoid_fieldTypes (avoid_lfts hz₀) (fun τ hτ z hz hm => hz₀ z hz (by
            simp only [Value.allLifetimes, Finset.mem_union]
            exact Or.inr (Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
          (by avoid_get hz₁))
  case sCovariant =>
      intros; rename_i _ ih Γ' Z hΓ hΓZ hz₀ hz₁; exact .covariant (ih Γ' Z hΓ hΓZ hz₀ hz₁)
  case sContravariant =>
      intros; rename_i _ ih Γ' Z hΓ hΓZ hz₀ hz₁; exact .contravariant (ih Γ' Z hΓ hΓZ hz₁ hz₀)
  case sInvariant =>
      intros; rename_i _ _ ih ih' Γ' Z hΓ hΓZ hz₀ hz₁
      exact .invariant (ih Γ' Z hΓ hΓZ hz₀ hz₁) (ih' Γ' Z hΓ hΓZ hz₁ hz₀)
  case sFnPtr =>
      intro Γ Γ' v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ' hC hsat _ _ ihargs ihret
        Γ'' Z hle hΓZ hz₀ hz₁
      subst hv₀ hv₁ hΓ'
      exact SharedSubtype.fnPtr_of_leExcept hle hΓZ hz₀ hz₁ hlen hfr hC' hC hsat
        (fun k hk Γ₂ Z₂ h₁ h₂ h₃ h₄ => ihargs k hk Γ₂ Z₂ h₁ h₂ h₃ h₄)
        (fun Γ₂ Z₂ h₁ h₂ h₃ h₄ => ihret Γ₂ Z₂ h₁ h₂ h₃ h₄)
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ _ ih Γ' Z hΓ hΓZ _ _ hzA
      exact .symbolicSubtype he₀ he₁
        (ih Γ' Z hΓ hΓZ (by simp [Value.allLifetimes]) (by simp [Value.allLifetimes]) hzA)
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .ifThenElse rfl rfl (ih₀ Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
        (ih₁ Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁ Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .ifThenElse rfl (ih₀ Γ' Z hΓ hΓZ (by avoid_sub hzv) hzA)
        (ih₁ Γ' Z hΓ hΓZ (by avoid_sub hzv) hzA)
  case refl => intros; rename_i he₀ _ _ _ _ _ _ _; exact .refl he₀
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resLoan rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁)) (hΓ.lftLe hβ (by avoid_lft hz₀))
        (ihp Γ' Z hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀) LftSet.lifetimes_empty)
        ((ihc Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_filterLe hΓZ _ _)).change_alpha
          (LftSet.filterLe_leExcept hΓ hΓZ))
        (ihf Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resBorrow rfl rfl (hΓ.lftLe hα (by avoid_lft hz₀)) (hΓ.lftLe hβ (by avoid_lft hz₁))
        ((ihp Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_filterLe hΓZ _ _)).change_alpha
          (LftSet.filterLe_leExcept hΓ hΓZ))
        (ihf Γ' Z hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀) LftSet.lifetimes_empty)
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resLoanActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀)) hcf
        (ih Γ' Z hΓ hΓZ (fun z hz hm => hz₀ z hz (by
          simp only [Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto))
          LftSet.lifetimes_empty)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resBorrowActivate rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀))
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resLoanDeadRight rfl rfl (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .resLoan rfl
        (ihc Γ' Z hΓ hΓZ (fun z hz hm => hzv z hz (by
          simp only [Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
        (ihf Γ' Z hΓ hΓZ (fun z hz hm => hzv z hz (by
          simp only [Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case fResBorrow =>
      intros; rename_i hv _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .resBorrow rfl (ih Γ' Z hΓ hΓZ (fun z hz hm => hzv z hz (by
          simp only [Value.allLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case transRule =>
      intros; rename_i Γ Α τ₀ τ₁ τ₂ _ _ ih₀ ih₁ Γ' Z hΓ hΓZ hz₀ hz₂ hzA
      obtain ⟨ρ, hfix, hfix', hle', hZ'⟩ := hΓ.rename_away
        (Γ.lifetimes ∪ τ₀.allLifetimes ∪ τ₂.allLifetimes ∪ Α.lifetimes) τ₁.allLifetimes
        (fun z hz hm => by
          simp only [Finset.mem_union] at hm
          rcases hm with ((hm | hm) | hm) | hm
          · exact hΓZ z hz (LftCtx.lifetimes_sub_live _ z hm)
          · exact hz₀ z hz hm
          · exact hz₂ z hz hm
          · exact hzA z hz hm)
        (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hx)))
      have hX : ∀ z ∈ Z.image ρ, z ∉ Γ.lifetimes ∪ τ₀.allLifetimes ∪ τ₂.allLifetimes ∪
          Α.lifetimes := fun z hz => (hZ' z hz).2
      have hΓ' : ∀ z ∈ Z.image ρ, z ∉ Γ.live := fun z hz hl => hX z hz (by
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (LftCtx.live_sub_lifetimes _ z hl))))
      have hA' : ∀ z ∈ Z.image ρ, z ∉ Α.lifetimes := fun z hz hm => hX z hz (by simp [hm])
      have h := Subtype.transRule
        (ih₀ _ _ hle' hΓ' (fun z hz hm => hX z hz (by simp [hm])) (fun z hz => (hZ' z hz).1) hA')
        (ih₁ _ _ hle' hΓ' (fun z hz => (hZ' z hz).1) (fun z hz hm => hX z hz (by simp [hm])) hA')
      have h' := (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1 h (σ := ρ.symm)
      rwa [LftCtx.substLifetimes_symm,
        Value.substLifetimes_eq_self fun x hx => hfix' x (by simp [hx]),
        Value.substLifetimes_eq_self fun x hx => hfix' x (by simp [hx]),
        LftSet.image_eq_self fun x hx => hfix' x (by simp [hx])] at h'
  case mutBorrow =>
      intros; rename_i he0 he1 hle _ _ ihp ihc Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
        (ihp Γ' Z hΓ hΓZ (by avoid_sub hz₁) (by avoid_sub hz₀) LftSet.lifetimes_empty)
        ((ihc Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_filterLe hΓZ _ _)).change_alpha
          (LftSet.filterLe_leExcept hΓ hΓZ))
  case shrBorrow =>
      intros; rename_i he0 he1 hle _ ihs Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrBorrow rfl rfl (hΓ.lftLe hle (by avoid_lft hz₁))
        (ihs Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁))
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case shrLoan =>
      intros; rename_i he0 he1 hle _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 hmem hle _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoanSubsumed rfl rfl hmem (hΓ.lftLe hle (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  case box =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .box rfl rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case tuple =>
      intros; rename_i he0 he1 hlen _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  case bot =>
      intros; rename_i he0 he1 _ hcompat ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .bot rfl rfl (ih Γ' Z hΓ hΓZ hz₀ hzA) hcompat
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoanDeadLeft rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 hdead _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoanDeadLeft rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  case mutLoanRight =>
      intros; rename_i α _ _ he0 he1 _ _ ih ihf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoanRight rfl rfl
        (ih _ Z (hΓ.kill α) (LftCtx.avoids_kill hΓZ α) hz₀ (by avoid_sub hz₁) hzA)
        (ihf Γ' Z hΓ hΓZ hz₀ hzA)
  case mutLoanSame =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoanSame rfl rfl (ih Γ' Z hΓ hΓZ hz₀ (by avoid_sub hz₁) hzA)
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoanRight rfl rfl (ih Γ' Z hΓ hΓZ hz₀ (by avoid_sub hz₁)
        (LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case adt =>
      intros
      rename_i he0 he1 hd hlenα hlft hlenτ _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .adt rfl rfl hd hlenα
        (fun i hi => (hlft i hi).leExcept hΓ (avoid_lfts hz₀ _ (List.getElem_mem _))
          (avoid_lfts hz₁ _ (List.getElem_mem _)))
        hlenτ (fun j hj => ih j hj Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁))
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .cons rfl rfl hlenτ hargs hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  case consAdt =>
      intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ Γ' Z hΓ hΓZ hz₀ hz₁
        hzA
      subst he0 he1 hfields
      exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ (by avoid_get hz₀)
          (avoid_fieldTypes (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
            simp only [Value.allLifetimes, Finset.mem_union]
            exact Or.inr (Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _)) hzA)
  case adtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1 hfields
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ
          (avoid_fieldTypes (avoid_lfts hz₀) (fun τ hτ z hz hm => hz₀ z hz (by
            simp only [Value.allLifetimes, Finset.mem_union]
            exact Or.inr (Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _))
          (by avoid_get hz₁) hzA)
  case covariant =>
      intros; rename_i _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      exact .covariant (ih Γ' Z hΓ hΓZ hz₀ hz₁ LftSet.lifetimes_empty)
  case contravariant =>
      intros; rename_i _ ih Γ' Z hΓ hΓZ hz₀ hz₁
      exact .contravariant (ih Γ' Z hΓ hΓZ hz₁ hz₀ LftSet.lifetimes_empty)
  case invariant =>
      intros; rename_i _ _ ih ih' Γ' Z hΓ hΓZ hz₀ hz₁
      exact .invariant (ih Γ' Z hΓ hΓZ hz₀ hz₁ LftSet.lifetimes_empty)
        (ih' Γ' Z hΓ hΓZ hz₁ hz₀ LftSet.lifetimes_empty)
  case fVar => intros; rename_i hv hconstraint _ _ _ _ _ _; exact .var hv hconstraint
  case fBox =>
      intros; rename_i hv _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .box rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hzv) hzA)
  case fTuple =>
      intros; rename_i hv _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .tuple rfl (fun i hi => ih i hi Γ' Z hΓ hΓZ (by avoid_get hzv) hzA)
  case fLit => intros; rename_i hv _ _ _ _ _ _; exact .lit hv
  case fMutBorrow =>
      intros; rename_i β _ _ hv _ _ ihs ihc Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .mutBorrow rfl
        (ihs _ Z (hΓ.kill β) (LftCtx.avoids_kill hΓZ β) (by avoid_sub hzv) (by avoid_sub hzv)
          LftSet.lifetimes_empty)
        (ihc Γ' Z hΓ hΓZ (by avoid_sub hzv) LftSet.lifetimes_empty)
  case fShrBorrow => intros; rename_i hv _ _ _ _ _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .mutLoan rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hzv) hzA)
        (hallow.imp_right fun hd => hΓ.lftDead hd (by avoid_lft hzv))
  case fShrLoan =>
      intros; rename_i hv _ hallow ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      refine .shrLoan rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hzv) hzA) (hallow.imp_right ?_)
      rintro (hdead | ⟨γ, hγ, hle⟩)
      · exact Or.inl (hΓ.lftDead hdead (by avoid_lft hzv))
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hle (by avoid_lft hzv)⟩
  case fAdt =>
      intros; rename_i hv hd hlenα hlenτ hlft _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .adt rfl hd hlenα hlenτ (hlft.leExcept hΓ hΓZ (avoid_lfts hzv))
        (fun j hj hvar => ih j hj hvar Γ' Z hΓ hΓZ (by avoid_get hzv) LftSet.lifetimes_empty)
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .cons rfl hd hlenτ hn hlenυ (fun k hk => ih k hk Γ' Z hΓ hΓZ (by avoid_get hzv) hzA)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv hτf
      exact .struct rfl hd hlenα hlenτ hone rfl (fun k hk => ih k hk Γ' Z hΓ hΓZ
        (avoid_fieldTypes (avoid_lfts hzv) (fun τ hτ z hz hm => hzv z hz (by
            simp only [Value.allLifetimes, Finset.mem_union]
            exact Or.inr (Values.mem_foldl_allLifetimes hτ hm))) _ (List.getElem_mem _)) hzA)
  case fBot => intros; rename_i hv _ _ _ _ _ _; exact .bot hv
  case fnPtr =>
      intro Γ Γ' Α v₀ v₁ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr hC' hΓ' hC hsat _ _ ihargs ihret
        Γ'' Z hle hΓZ hz₀ hz₁ _
      subst hv₀ hv₁ hΓ'
      exact Subtype.fnPtr_of_leExcept hle hΓZ hz₀ hz₁ hlen hfr hC' hC hsat
        (fun k hk Γ₂ Z₂ h₁ h₂ h₃ h₄ => ihargs k hk Γ₂ Z₂ h₁ h₂ h₃ h₄ LftSet.lifetimes_empty)
        (fun Γ₂ Z₂ h₁ h₂ h₃ h₄ => ihret Γ₂ Z₂ h₁ h₂ h₃ h₄ LftSet.lifetimes_empty)
  case fFnPtr => intros; exact .fnPtr (by assumption)

/-- **(W) Weakening along a fresh extension.** -/
theorem Ctx.LeExcept.extend_self (Γ : LftCtx) {βs : List Lifetime} (C : List LftOptConstraint) :
    Ctx.LeExcept βs.toFinset Γ (Γ.extend βs C) := by
  refine (Ctx.LeExcept.trans_le ⟨fun c hc => .assum ?_, fun x hx hl => .mem fun hl' => ?_⟩
    (Ctx.Le.addLives_extend Γ βs C))
  · simp only [LftCtx.addLives, LftCtx.extend_eq_killSet]
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, ?_⟩
    rintro ⟨γ, hγ, -⟩
    simp [LftCtx.extendKilled] at hγ
  · rcases (LftLive.addLives_iff.mp hl') with h | h
    · exact hl h
    · exact hx (List.mem_toFinset.mpr h)

theorem SharedSubtype.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.allLifetimes ∧ β ∉ v₁.allLifetimes)
    (C : List LftOptConstraint) : SharedSubtype D Δ (Γ.extend βs C) v₀ v₁ :=
  (subtypeBlock_leExcept (D := D) (Δ := Δ)).1 h _ _ (Ctx.LeExcept.extend_self Γ C)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).1)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).2.1)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).2.2)

theorem Subtype.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.allLifetimes ∧ β ∉ v₁.allLifetimes ∧
      some β ∉ Α) (C : List LftOptConstraint) : Subtype D Δ (Γ.extend βs C) Α v₀ v₁ :=
  (subtypeBlock_leExcept (D := D) (Δ := Δ)).2.1 h _ _ (Ctx.LeExcept.extend_self Γ C)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).1)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).2.1)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).2.2.1)
    (fun z hz hm => by
      simp only [LftSet.lifetimes, Finset.mem_biUnion] at hm
      obtain ⟨o, ho, hzo⟩ := hm
      rcases o with _ | x
      · simp at hzo
      · simp at hzo
        subst hzo
        exact (hβ _ (List.mem_toFinset.mp hz)).2.2.2 ho)

theorem Forgettable.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {v : Value} (h : Forgettable D Δ Γ Α inside v) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v.allLifetimes ∧ some β ∉ Α)
    (C : List LftOptConstraint) : Forgettable D Δ (Γ.extend βs C) Α inside v :=
  (subtypeBlock_leExcept (D := D) (Δ := Δ)).2.2 h _ _ (Ctx.LeExcept.extend_self Γ C)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).1)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).2.1)
    (fun z hz hm => by
      simp only [LftSet.lifetimes, Finset.mem_biUnion] at hm
      obtain ⟨o, ho, hzo⟩ := hm
      rcases o with _ | x
      · simp at hzo
      · simp at hzo
        subst hzo
        exact (hβ _ (List.mem_toFinset.mp hz)).2.2 ho)

theorem SharedSubtypeV.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {v₀ v₁ : Value} (h : SharedSubtypeV D Δ Γ p v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.allLifetimes ∧ β ∉ v₁.allLifetimes)
    (C : List LftOptConstraint) : SharedSubtypeV D Δ (Γ.extend βs C) p v₀ v₁ := by
  cases h with
  | covariant h => exact .covariant (h.weaken_extend hβ C)
  | contravariant h =>
      exact .contravariant (h.weaken_extend (fun β hβ' => ⟨(hβ β hβ').1, (hβ β hβ').2.2,
        (hβ β hβ').2.1⟩) C)
  | invariant h h' =>
      exact .invariant (h.weaken_extend hβ C) (h'.weaken_extend (fun β hβ' =>
        ⟨(hβ β hβ').1, (hβ β hβ').2.2, (hβ β hβ').2.1⟩) C)

theorem SubtypeV.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {v₀ v₁ : Value} (h : SubtypeV D Δ Γ p v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.allLifetimes ∧ β ∉ v₁.allLifetimes)
    (C : List LftOptConstraint) : SubtypeV D Δ (Γ.extend βs C) p v₀ v₁ := by
  cases h with
  | covariant h =>
      exact .covariant (h.weaken_extend (fun β hβ' => ⟨(hβ β hβ').1, (hβ β hβ').2.1,
        (hβ β hβ').2.2, by simp⟩) C)
  | contravariant h =>
      exact .contravariant (h.weaken_extend (fun β hβ' => ⟨(hβ β hβ').1, (hβ β hβ').2.2,
        (hβ β hβ').2.1, by simp⟩) C)
  | invariant h h' =>
      exact .invariant (h.weaken_extend (fun β hβ' => ⟨(hβ β hβ').1, (hβ β hβ').2.1,
        (hβ β hβ').2.2, by simp⟩) C) (h'.weaken_extend (fun β hβ' =>
        ⟨(hβ β hβ').1, (hβ β hβ').2.2, (hβ β hβ').2.1, by simp⟩) C)

end BorrowCheck.BC

end
