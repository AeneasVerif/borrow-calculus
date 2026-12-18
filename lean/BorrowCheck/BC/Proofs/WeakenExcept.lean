module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.EndCongr
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

open scoped Classical

/-!
# Weakening along a fresh extension

`(W)` of the investigation report:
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
    LftLiveOpt Γ a → LftLe Γ' a b := by
  induction h with
  | refl he => intro _; exact .reflOld he
  | assum hc' => intro _; exact hc _ hc'
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (LftLiveOpt.of_le ha h₁))
  | deadLe hd =>
      intro ha
      exact absurd ha (fun hl => hl.not_dead hd)

/-- **Orderings survive a weakening except on `Z`**, when their lower end is outside
    `Z` (the lifetimes of `Z` being dead in `Γ`). -/
theorem Ctx.LeExcept.lftLe {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    {a b : Option Lifetime} (hle : LftLe Γ a b) (ha : LftAvoids Z a) : LftLe Γ' a b := by
  by_cases hl : LftLiveOpt Γ a
  · exact LftLe.of_leExcept_live h.1 hle hl
  · refine .deadLe ?_
    rcases a with _ | x
    · exact (.emptyDead rfl)
    · exact h.2 x (fun hz => ha x hz rfl) hl

/-- Deadness outside `Z` survives a weakening except on `Z`. -/
theorem Ctx.LeExcept.lftDead {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    {a : Option Lifetime} (hd : LftDead Γ a) (ha : LftAvoids Z a) : LftDead Γ' a := by
  cases hd with
  | dead hdeq hnot =>
      cases hdeq
      exact h.2 _ (fun hz => ha _ hz rfl) hnot
  | emptyDead hdeq =>
      cases hdeq
      exact (.emptyDead rfl)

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
  by_cases hv : LftLiveOpt Γ' β
  · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, h.lftLe hle hβZ, γ, hγ, h.lftLe hβγ hβZ⟩)
  · exact Or.inr (LftDead.of_not_liveNonempty hv)

theorem Ctx.LeExcept.kill {Z : Finset Lifetime} {Γ Γ' : LftCtx} (h : Ctx.LeExcept Z Γ Γ')
    (γ : Option Lifetime) : Ctx.LeExcept Z (Γ.killOpt γ) (Γ'.killOpt γ) := by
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
    {a b : Option Lifetime} (h : LftLe Q a b) : LftLiveOpt Q a → LftLe R a b := by
  induction h with
  | refl he => intro _; exact .reflOld he
  | assum hc => intro _; exact hedge _ _ hc
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (LftLiveOpt.of_le ha h₁))
  | deadLe hd =>
      intro ha
      exact absurd ha (fun hl => hl.not_dead hd)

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
    exact LftDead.killSet_mono _ (.dead rfl hx)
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
      | dead hdeq hn =>
          cases hdeq
          rename_i y
          exact .dead rfl fun hy => hn (hpre y (fun hz => hlZ y hz rfl) hy)
      | emptyDead hdeq =>
          cases hdeq
          exact (.emptyDead rfl)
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
            (LftCtx.mem_extendKilled.mpr ⟨hu', c, hcC, hcs, by rw [hcl]; exact .dead rfl hv'⟩)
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
    (γ : Option Lifetime) : ∀ z ∈ Z, z ∉ (Γ.killOpt γ).live := by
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
  obtain ⟨T_d, hd, hcons⟩ := h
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
      · exact .refl
      · simp only [e]
        split
        · exact .refl
        · rename_i ha
          exact .deadLe (hΓ'.lftDead ((LftDead.emptyDead rfl).leDead hab) fun z hz he' =>
            ha (Option.some.inj he' ▸ hz))
    · by_cases hbZ : b ∈ Z
      · -- below a lifetime of `Z` lie only itself and dead lifetimes
        rcases LftLe.eq_or_dead_of_not_longer' (γ := b)
            (fun c hc => (hZconstr b hbZ c hc).1) hab rfl with rfl | hd
        · exact .refl
        · rcases a with _ | a
          · exact .deadLe (.emptyDead rfl)
          · simp only [e]
            split
            · exact .deadLe (.emptyDead rfl)
            · rename_i ha
              exact .deadLe (hΓ'.lftDead hd fun z hz he' => ha (Option.some.inj he' ▸ hz))
      · have hb : e (some b) = some b := by simp [e, hbZ]
        rw [hb]
        rcases a with _ | a
        · exact .deadLe (.emptyDead rfl)
        · by_cases haZ : a ∈ Z
          · simp only [e, ite_eq_left haZ]
            exact .deadLe (.emptyDead rfl)
          · have ha : e (some a) = some a := by simp [e, haZ]
            rw [ha]
            exact hΓ'.lftLe hab fun z hz he' => haZ (Option.some.inj he' ▸ hz)
  have hfix : ∀ α ∈ αs, e α = α := by
    rintro (_ | a) hα
    · rfl
    · have : a ∉ Z := fun hz => hαs _ hα a hz rfl
      simp [e, this]
  have hmapαs : αs.map e = αs := by
    conv_rhs => rw [← List.map_id αs]
    exact List.map_congr_left hfix
  refine ⟨T_d, hd, fun c hc => ?_⟩
  have hl := hmap _ _ (hcons c hc)
  simp only [TypeDecl.substParams_lft] at hl ⊢
  rw [TypeDecl.lftArg_map (f := e) rfl, TypeDecl.lftArg_map (f := e) rfl, hmapαs] at hl
  exact hl

/-! ### Avoiding `Z` in the components of a type -/

/-- `Z` avoids the direct component of a type it avoids. -/
macro "avoid_sub " h:term : tactic =>
  `(tactic| (intro z hz hm; refine $h z hz ?_; simp only [Ty.fullLifetimes, Finset.mem_union]; tauto))

/-- `Z` avoids an element of a list component of a type it avoids. -/
macro "avoid_get " h:term : tactic =>
  `(tactic| (intro z hz hm; refine $h z hz ?_; simp only [Ty.fullLifetimes, Finset.mem_union]; have := Tys.mem_foldl_fullLifetimes (acc := ∅) (List.getElem_mem _) hm; tauto))

/-- A lifetime of a type `Z` avoids is outside `Z`. -/
macro "avoid_lft " h:term : tactic =>
  `(tactic| (intro z hz he; refine $h z hz ?_; subst he; simp [Ty.fullLifetimes, LftVar.freeLifetimes, LftVar.toFree?]))

private theorem avoid_lfts {Z : Finset Lifetime} {T : String} {αs : List (Option Lifetime)}
    {τs : List Ty} (h : ∀ z ∈ Z, z ∉ (Ty.adt T (αs.map LftVar.ofOpt) τs).fullLifetimes) :
    ∀ α ∈ αs, LftAvoids Z α := by
  intro α hα z hz he
  apply h z hz
  subst he
  simp only [Ty.fullLifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    List.mem_map]
  exact Or.inl ⟨_, ⟨some z, hα, rfl⟩, by simp [LftVar.ofOpt, LftVar.toFree?]⟩

private theorem avoid_fieldTypes {Z : Finset Lifetime} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} (hα : ∀ α ∈ αs, LftAvoids Z α)
    (hτ : ∀ τ ∈ τs, ∀ z ∈ Z, z ∉ τ.fullLifetimes) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, ∀ z ∈ Z, z ∉ τ.fullLifetimes := by
  intro τ hτm z hz
  rw [TypeDecl.fieldTypes_eq_substDecl] at hτm
  obtain ⟨τ₀, -, rfl⟩ := List.mem_map.mp hτm
  refine Ty.not_mem_fullLifetimes_substDecl τ₀ (fun α hαm hm => ?_) (fun v hv => hτ v hv z hz)
  obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hαm
  rcases α₀ with _ | a
  · simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
  · simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
    exact hα _ hα₀ z hz (by rw [hm])

private theorem avoid_list {Z : Finset Lifetime} {τs : List Ty}
    (h : ∀ z ∈ Z, z ∉ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅) :
    ∀ τ ∈ τs, ∀ z ∈ Z, z ∉ τ.fullLifetimes :=
  fun _ hτ z hz hm => h z hz (Tys.mem_foldl_fullLifetimes hτ hm)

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
  simp only [LftVarConstraint.openFree, LftVarConstraint.open,
    List.map_map, List.mem_map, Function.comp] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  have key : ∀ (y : Option LftVar), (∀ a ∈ LftVar.freeLifetimes y,
      a ∈ LftVarConstraint.lifetimes C) →
      ∀ x, LftVar.toFree? (y.bind (LftVar.open (βs.map some) 0)) = some x →
        x ∈ βs ∨ x ∈ LftVarConstraint.lifetimes C := by
    intro y hy x hx
    rcases y with _ | (a | ⟨d, i⟩)
    · simp [LftVar.toFree?] at hx
    · simp only [Option.bind_some, LftVar.open, LftVar.toFree?, Option.some.injEq] at hx
      subst hx
      exact Or.inr (hy _ (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
    · simp only [Option.bind_some, LftVar.open] at hx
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

/-! ### The function-pointer rules -/

/-- The renaming of a function-pointer premise for a weakening except on `Z`: the
    opened lifetimes `β⃗` are exchanged with lifetimes `β⃗'` fresh for the weakening and
    for `Z`; the weakening, renamed back, is a weakening of the opened context except
    on `Z₂ = ρ⁻¹(Z)`, which avoids `β⃗`. -/
theorem fnPtr_leExcept_setup {Γ Γ'' : LftCtx} {Z : Finset Lifetime}
    (hle : Ctx.LeExcept Z Γ Γ'') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live) {n : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs : List Lifetime}
    (hz₀ : ∀ z ∈ Z, z ∉ (Ty.fnPtr n C τs τ).fullLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ (Ty.fnPtr n C' τs' τ').fullLifetimes)
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
      (Ty.fnPtr n C' τs' τ').fullLifetimes)) :
    ∃ (βs' : List Lifetime) (ρ : Equiv.Perm Lifetime) (Z₂ : Finset Lifetime),
      Fresh n βs' (Γ''.lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
        (Ty.fnPtr n C' τs' τ').fullLifetimes) ∧ βs.map ρ = βs' ∧
      (∀ x ∈ (Ty.fnPtr n C τs τ).fullLifetimes, ρ x = x) ∧
      (∀ x ∈ (Ty.fnPtr n C' τs' τ').fullLifetimes, ρ x = x) ∧
      Ctx.LeExcept Z₂ (Γ.extend βs (LftVarConstraint.openFree (βs.map some) C'))
        ((Γ''.substLifetimes ρ.symm).extend βs (LftVarConstraint.openFree (βs.map some) C')) ∧
      (∀ z ∈ Z₂, z ∉ βs) ∧ (∀ z ∈ Z₂, z ∉ Γ.live) ∧
      (∀ z ∈ Z₂, z ∉ (Ty.fnPtr n C τs τ).fullLifetimes) ∧
      (∀ z ∈ Z₂, z ∉ (Ty.fnPtr n C' τs' τ').fullLifetimes) ∧
      ((Γ''.substLifetimes ρ.symm).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).substLifetimes ρ =
        Γ''.extend βs' (LftVarConstraint.openFree (βs'.map some) C') := by
  obtain ⟨βs', ρ, hfr', hmap, hfixX, hβ'X, -⟩ := Fresh.exists_swap
    (Y := Γ''.lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes ∪
      (Ty.fnPtr n C' τs' τ').fullLifetimes ∪ Z) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx =>
    hfixX x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hfix₀ : ∀ x ∈ (Ty.fnPtr n C τs τ).fullLifetimes, ρ x = x := fun x hx =>
    hfixX x (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hfix₁ : ∀ x ∈ (Ty.fnPtr n C' τs' τ').fullLifetimes, ρ x = x := fun x hx =>
    hfixX x (Finset.mem_union_right _ hx)
  have hsymm : ∀ x, ρ x = x → ρ.symm x = x := fun x hx => by
    conv_lhs => rw [← hx]
    simp
  have hfixΓ' : ∀ x ∈ Γ.lifetimes, ρ.symm x = x := fun x hx => hsymm x (hfixΓ x hx)
  have hle₂ : Ctx.LeExcept (Z.image ρ.symm) Γ (Γ''.substLifetimes ρ.symm) := by
    have := hle.substLifetimes ρ.symm
    rwa [LftCtx.substLifetimes_eq_self ρ.symm hfixΓ'] at this
  have hliveL : ∀ x ∈ Γ.live, x ∈ Γ.lifetimes := fun x hx => by
    simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx
  have hβΓ : ∀ β ∈ βs, β ∉ Γ.live := fun β hβ hl =>
    hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (hliveL β hl)))
  have hβ₀ : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C τs τ).fullLifetimes := fun β hβ hl =>
    hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_right _ hl))
  have hβ₁ : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C' τs' τ').fullLifetimes := fun β hβ hl =>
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
    obtain ⟨hC₁, -, -⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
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
  · simp only [LftCtx.lifetimes, Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact hΓZ y hy hm
    · exact hΓZ y hy (Γ.frozenLive hm)
  · obtain ⟨hC₁, -, -⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C') (τs := τs')
      (τ := τ')
    rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, hmap,
      LftVarConstraint.substLifetimes_eq_self (fun x hx => hfix₁ x (hC₁ x hx)),
      LftCtx.substLifetimes_symm']

/-- A weakening except on `Z` (with `Z` dead in the source) is a collapse morphism:
    the lifetimes of `Z` are sent to a lifetime `z` dead in the target. -/
theorem LftMorph.ofLeExcept {Z : Finset Lifetime} {Γ Γ'' : LftCtx}
    (hle : Ctx.LeExcept Z Γ Γ'') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live) {z : Lifetime}
    (hz : z ∉ Γ''.live) :
    LftMorph (Option.map (fun x => if x ∈ Z then z else x)) Γ Γ'' := by
  refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ⟨insert z Z, fun x hx => ?_⟩⟩
  · have h1 : k.shorter ∉ Z := fun hm => hΓZ _ hm (Γ.liveValid _ hk).1
    have h2 : k.longer ∉ Z := fun hm => hΓZ _ hm (Γ.liveValid _ hk).2
    simp only [Option.map_some, ite_eq_right h1, ite_eq_right h2]
    exact hle.1 k hk
  · by_cases hxZ : x ∈ Z
    · simp only [Option.map_some, ite_eq_left hxZ]
      exact .dead rfl hz
    · simp only [Option.map_some, ite_eq_right hxZ]
      exact hle.2 x hxZ hx
  · simp only [Finset.mem_insert, not_or] at hx
    refine ⟨by simp only [Option.map_some, ite_eq_right hx.2], fun a ha => ?_⟩
    rcases a with _ | a
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      split at ha
      · exact absurd ha.symm hx.1
      · rw [ha]

/-- **`Subtype-FnPtr` across a weakening except on `Z`.** -/
theorem SubtypeM.fnPtr_of_leExcept {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ'' : LftCtx}
    {Z : Finset Lifetime} {m : SubtypeMode}
    (hle : Ctx.LeExcept Z Γ Γ'') (hΓZ : ∀ z ∈ Z, z ∉ Γ.live) {τ_fn τ'_fn : Ty}
    {γ δ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime}
    (hz₀ : ∀ z ∈ Z, z ∉ τ_fn.fullLifetimes)
    (hz₁ : ∀ z ∈ Z, z ∉ τ'_fn.fullLifetimes)
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hv₀ : Ty.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Ty.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ.freshBelow γ).lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes))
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
        (τ.open (ιs.map some)) (τ'.open (βs.map some))) :
    ∀ {Α : LftSet}, SubtypeM D Δ Γ'' Α m τ_fn τ'_fn := by
  intro Α
  -- the rule instance, collapsed along `Z ↦ z` (`LftMorph.ofLeExcept`)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset Γ''.live
  have := SubtypeM.fnPtr_collapse (Α := Α) (m := m) (LftMorph.ofLeExcept hle hΓZ hz) hγ hv₀
    hv₁ hlen hfr hC' hδ hιlen hιlive hC hsat hargs hret
  rwa [Ty.substLifetimes_eq_self (fun x hx => ite_eq_right fun hm => hz₀ x hm hx),
    Ty.substLifetimes_eq_self (fun x hx => ite_eq_right fun hm => hz₁ x hm hx)] at this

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
  simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hx

theorem LftCtx.lifetimes_sub_live (Γ : LftCtx) : ∀ x ∈ Γ.lifetimes, x ∈ Γ.live := by
  intro x hx
  simp only [LftCtx.lifetimes, Finset.mem_union] at hx
  rcases hx with hx | hx
  · exact hx
  · exact Γ.frozenLive hx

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
theorem subtypeMBlock_leExcept {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      (h : SubtypeM D Δ Γ Α m v₀ v₁),
      (fun Γ Α m v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.fullLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.fullLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        SubtypeM D Δ Γ' Α m v₀ v₁) Γ Α m v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.fullLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v) Γ Α inside v h) := by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.fullLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.fullLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        SubtypeM D Δ Γ' Α m v₀ v₁)
      (fun Γ m p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.fullLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.fullLifetimes) → SubtypeMV D Δ Γ' m p τ τ')
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.fullLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v)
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
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants,
    @Forgettable.recAll D Δ
      (fun Γ Α m v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.fullLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.fullLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        SubtypeM D Δ Γ' Α m v₀ v₁)
      (fun Γ m p τ τ' _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ τ.fullLifetimes) →
        (∀ z ∈ Z, z ∉ τ'.fullLifetimes) → SubtypeMV D Δ Γ' m p τ τ')
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.fullLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v)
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
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants⟩
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case symbolicElim =>
      intros; exact .symbolicElim (by assumption) (by assumption) (by assumption)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hm _ ih Γ' Z hΓ hΓZ _ _ hzA
      exact .symbolicSubtype he₀ he₁ hm
        (ih Γ' Z hΓ hΓZ (by simp [Ty.fullLifetimes]) (by simp [Ty.fullLifetimes]) hzA)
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
  case refl => intros; rename_i he₀ _ _ _ _ _ _ _; exact .reflOld he₀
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
      intros; rename_i he₀ he₁ hm hd hcf _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resLoanActivate rfl rfl hm (hΓ.lftDead hd (by avoid_lft hz₀)) hcf
        (ih Γ' Z hΓ hΓZ (fun z hz hm => hz₀ z hz (by
          simp only [Ty.fullLifetimes, Finset.mem_union] at hm ⊢; tauto))
          LftSet.lifetimes_empty)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hm hd Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resBorrowActivate rfl rfl hm (hΓ.lftDead hd (by avoid_lft hz₀))
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hm hd hpc hcf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .resLoanDeadRight rfl rfl hm (hΓ.lftDead hd (by avoid_lft hz₁)) hpc hcf
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _
      exact .resBorrowRight he₀ he₁
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .resLoan rfl
        (ihc Γ' Z hΓ hΓZ (fun z hz hm => hzv z hz (by
          simp only [Ty.fullLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
        (ihf Γ' Z hΓ hΓZ (fun z hz hm => hzv z hz (by
          simp only [Ty.fullLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case fResBorrow =>
      intros; rename_i hv _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .resBorrow rfl (ih Γ' Z hΓ hΓZ (fun z hz hm => hzv z hz (by
          simp only [Ty.fullLifetimes, Finset.mem_union] at hm ⊢; tauto)) hzA)
  case transRule =>
      intros; rename_i Γ Α m τ₀ τ₁ τ₂ _ _ ih₀ ih₁ Γ' Z hΓ hΓZ hz₀ hz₂ hzA
      obtain ⟨ρ, hfix, hfix', hle', hZ'⟩ := hΓ.rename_away
        (Γ.lifetimes ∪ τ₀.fullLifetimes ∪ τ₂.fullLifetimes ∪ Α.lifetimes) τ₁.fullLifetimes
        (fun z hz hm => by
          simp only [Finset.mem_union] at hm
          rcases hm with ((hm | hm) | hm) | hm
          · exact hΓZ z hz (LftCtx.lifetimes_sub_live _ z hm)
          · exact hz₀ z hz hm
          · exact hz₂ z hz hm
          · exact hzA z hz hm)
        (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ hx)))
      have hX : ∀ z ∈ Z.image ρ, z ∉ Γ.lifetimes ∪ τ₀.fullLifetimes ∪ τ₂.fullLifetimes ∪
          Α.lifetimes := fun z hz => (hZ' z hz).2
      have hΓ' : ∀ z ∈ Z.image ρ, z ∉ Γ.live := fun z hz hl => hX z hz (by
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (LftCtx.live_sub_lifetimes _ z hl))))
      have hA' : ∀ z ∈ Z.image ρ, z ∉ Α.lifetimes := fun z hz hm => hX z hz (by simp [hm])
      have h := SubtypeM.trans
        (ih₀ _ _ hle' hΓ' (fun z hz hm => hX z hz (by simp [hm])) (fun z hz => (hZ' z hz).1)
          hA')
        (ih₁ _ _ hle' hΓ' (fun z hz => (hZ' z hz).1) (fun z hz hm => hX z hz (by simp [hm]))
          hA')
      have h' := subtypeMBlock_substLifetimes.1 h (σ := ρ.symm)
      rwa [LftCtx.substLifetimes_symm,
        Ty.substLifetimes_eq_self fun x hx => hfix' x (by simp [hx]),
        Ty.substLifetimes_eq_self fun x hx => hfix' x (by simp [hx]),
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
        (ihs Γ' Z hΓ hΓZ (by avoid_sub hz₀)
          (by avoid_sub hz₁) LftSet.lifetimes_empty)
  case mutLoan =>
      intros; rename_i he0 he1 hle _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoan rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case shrLoan =>
      intros; rename_i he0 he1 hle _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoanOld rfl rfl (hΓ.lftLe hle (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case shrLoanSubsumed =>
      intros; rename_i he0 he1 hne hmem hle _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoanSubsumedOld rfl rfl hne hmem (hΓ.lftLe hle (by avoid_lft hz₀))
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
      intros; rename_i he0 he1 _ hcompat hbot ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .botOld rfl rfl (ih Γ' Z hΓ hΓZ hz₀ hzA) hcompat hbot
  case mutLoanDeadLeft =>
      intros; rename_i he0 he1 hm hdead _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoanDeadLeftOld rfl rfl hm (hΓ.lftDead hdead (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  case shrLoanDeadLeft =>
      intros; rename_i he0 he1 hm hdead _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoanDeadLeftOld rfl rfl hm (hΓ.lftDead hdead (by avoid_lft hz₀))
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  case mutLoanRightForget =>
      intros; rename_i α _ _ he0 he1 hm _ _ ih ihf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoanRightForgetOld rfl rfl hm
        (ih _ Z (hΓ.kill α) (LftCtx.avoids_kill hΓZ α) hz₀
          (by avoid_sub hz₁) hzA)
        (ihf Γ' Z hΓ hΓZ hz₀ hzA)
  case mutLoanRight =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutLoanRightOld rfl rfl (ih Γ' Z hΓ hΓZ hz₀ (by avoid_sub hz₁) hzA)
  case shrLoanRight =>
      intros; rename_i he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrLoanRightOld rfl rfl (ih Γ' Z hΓ hΓZ hz₀ (by avoid_sub hz₁)
        (LftSet.lifetimes_insert hzA (by avoid_lft hz₁)))
  case mutBorrowDeadRight =>
      intros; rename_i he0 he1 hm hdead _ hpc hc ihf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .mutBorrowDeadRightOld rfl rfl hm (hΓ.lftDead hdead (by avoid_lft hz₁))
        (ihf Γ' Z hΓ hΓZ hz₀ hzA) hpc hc
  case shrBorrowDeadRight =>
      intros; rename_i he0 he1 hm hdead _ hc ihf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .shrBorrowDeadRightOld rfl rfl hm (hΓ.lftDead hdead (by avoid_lft hz₁))
        (ihf Γ' Z hΓ hΓZ hz₀ hzA) hc
  case adt =>
      intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he0 he1 hd hlenα hlft hlenτ _ ih Γ' Z hΓ hΓZ
        hz₀ hz₁ hzA
      subst he0 he1
      refine .adtOld rfl rfl hd hlenα
        (fun i hi => (hlft i hi).leExcept hΓ (avoid_lfts hz₀ _ (List.getElem_mem _))
          (avoid_lfts hz₁ _ (List.getElem_mem _)))
        hlenτ (fun j hj => ih j hj Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁))
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact .cons rfl rfl hlenτ hargs hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ (by avoid_get hz₀) (by avoid_get hz₁) hzA)
  case consAdt =>
      intros
      rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ harity hex Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1 hfields
      exact .consAdtOld rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ (by avoid_get hz₀)
          (avoid_fieldTypes (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
            simp only [Ty.fullLifetimes, Finset.mem_union]
            exact Or.inr (Tys.mem_foldl_fullLifetimes hτ hm))) _ (List.getElem_mem _)) hzA)
        (by simpa using harity) hex
  case adtStruct =>
      intros
      rename_i he0 he1 hd hlenα hone hlenτ hargs hfields hlenυ _ ihυ harity hex Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1 hfields
      exact .adtStructOld rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
        (fun k hk => ihυ k hk Γ' Z hΓ hΓZ
          (avoid_fieldTypes (avoid_lfts hz₀) (fun τ hτ z hz hm => hz₀ z hz (by
            simp only [Ty.fullLifetimes, Finset.mem_union]
            exact Or.inr (Tys.mem_foldl_fullLifetimes hτ hm))) _ (List.getElem_mem _))
          (by avoid_get hz₁) hzA) (by simpa using harity) hex
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hlenτ harity hτs hV hV' hnone hlenυ _ hσ hlen
        hcomp ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .variants rfl rfl hT hlenτ harity hτs hV hV' hnone hlenυ
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' Γ' Z hΓ hΓZ
          (fun z hz hm => hz₀ z hz (Ty.mem_fullLifetimes_variants.mpr
            (Or.inr ⟨υs, Variants.lookup_mem h.1, _, List.getElem_mem hk, hm⟩)))
          (fun z hz hm => hz₁ z hz (Ty.mem_fullLifetimes_variants.mpr
            (Or.inr ⟨υs', Variants.lookup_mem h.2, _, List.getElem_mem hk', hm⟩))) hzA)
        hσ hlen hcomp
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hT hV hn hnone _ _ _ _ _ _ _
      exact .consVariants he₀ he₁ hT hV hn hnone
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ υs _ _ he₀ he₁ hT hV hlenτ hτs hn hnone hlenυ _ ih Γ' Z hΓ hΓZ hz₀
        hz₁ hzA
      subst he₀ he₁
      exact .variantsCons rfl rfl hT hV hlenτ hτs hn hnone hlenυ
        (fun k hk => ih k hk Γ' Z hΓ hΓZ
          (fun z hz hm => hz₀ z hz (Ty.mem_fullLifetimes_variants.mpr
            (Or.inr ⟨υs, Variants.lookup_mem hn, _, List.getElem_mem hk, hm⟩)))
          (by avoid_get hz₁) hzA)
  case variantsAdt =>
      intro _ _ _ _ _ _ T_d αs' _ τs' _ _ he₀ he₁ hT hα hlenτ harity hτs hV hex hσ hlen _ ih Γ' Z
        hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁ hσ
      refine .variantsAdt rfl rfl hT hα hlenτ harity hτs hV hex rfl hlen
        (fun n υs hn k hk hk' => ih n υs hn k hk hk' Γ' Z hΓ hΓZ
          (fun z hz hm => hz₀ z hz (Ty.mem_fullLifetimes_variants.mpr
            (Or.inr ⟨υs, Variants.lookup_mem hn, _, List.getElem_mem hk, hm⟩))) ?_ hzA)
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      have h := avoid_fieldTypes (n := n) (avoid_lfts hz₁) (fun τ hτ z hz hm => hz₁ z hz (by
          simp only [Ty.fullLifetimes, Finset.mem_union]
          exact Or.inr (Tys.mem_foldl_fullLifetimes hτ hm))) _ (List.getElem_mem hkf)
      rwa [TypeDecl.getElem_fieldTypes hkf hk'] at h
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
  case fSubtype =>
      /- The supertype may mention `Z`: as for `Subtype-Trans`, rename `Z` away
         from it first. -/
      intros; rename_i Γ Α inside τ τ' _ _ ihs ihf Γ' Z hΓ hΓZ hzv hzA
      obtain ⟨ρ, hfix, hfix', hle', hZ'⟩ := hΓ.rename_away
        (Γ.lifetimes ∪ τ.fullLifetimes ∪ Α.lifetimes) τ'.fullLifetimes
        (fun z hz hm => by
          simp only [Finset.mem_union] at hm
          rcases hm with (hm | hm) | hm
          · exact hΓZ z hz (LftCtx.lifetimes_sub_live _ z hm)
          · exact hzv z hz hm
          · exact hzA z hz hm)
        (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      have hX : ∀ z ∈ Z.image ρ, z ∉ Γ.lifetimes ∪ τ.fullLifetimes ∪ Α.lifetimes :=
        fun z hz => (hZ' z hz).2
      have hΓ' : ∀ z ∈ Z.image ρ, z ∉ Γ.live := fun z hz hl => hX z hz (by
        simp only [Finset.mem_union]
        exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes _ z hl)))
      have hA' : ∀ z ∈ Z.image ρ, z ∉ Α.lifetimes := fun z hz hm => hX z hz (by simp [hm])
      have h := Forgettable.subtype
        (ihs _ _ hle' hΓ' (fun z hz hm => hX z hz (by simp [hm])) (fun z hz => (hZ' z hz).1)
          hA')
        (ihf _ _ hle' hΓ' (fun z hz => (hZ' z hz).1) hA')
      have h' := subtypeMBlock_substLifetimes.2 h (σ := ρ.symm)
      rwa [LftCtx.substLifetimes_symm,
        Ty.substLifetimes_eq_self fun x hx => hfix' x (by simp [hx]),
        LftSet.image_eq_self fun x hx => hfix' x (by simp [hx])] at h'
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
        ((ihc Γ' Z hΓ hΓZ (by avoid_sub hzv) (LftSet.lifetimes_filterLe hΓZ _ _)).change_alpha
          (LftSet.Retarget.of_mem_or_dead (LftSet.filterLe_leExcept hΓ hΓZ)))
  case fShrBorrow => intros; rename_i hv _ _ _ _ _ _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ hallow ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .mutLoan rfl (ih Γ' Z hΓ hΓZ (by avoid_sub hzv) hzA)
        (hallow.imp_right fun hd => hΓ.lftDead hd (by avoid_lft hzv))
  case fShrLoan =>
      intros; rename_i hv _ hallow ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      refine .shrLoanOld rfl
        (ih Γ' Z hΓ hΓZ (by avoid_sub hzv) (LftSet.lifetimes_insert hzA (by avoid_lft hzv)))
        (hallow.imp_right ?_)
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
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hex Γ' Z hΓ hΓZ hzv hzA
      subst hv hτf
      exact .structOld rfl hd hlenα hlenτ hone rfl (fun k hk => ih k hk Γ' Z hΓ hΓZ
        (avoid_fieldTypes (avoid_lfts hzv) (fun τ hτ z hz hm => hzv z hz (by
            simp only [Ty.fullLifetimes, Finset.mem_union]
            exact Or.inr (Tys.mem_foldl_fullLifetimes hτ hm))) _ (List.getElem_mem _)) hzA) hex
  case fBot => intros; rename_i hv _ _ _ _ _ _; exact .bot hv
  case fVariants =>
      intro _ _ _ _ _ _ _ _ hv hT hτ hV hlen _ ih Γ' Z hΓ hΓZ hzv hzA
      subst hv
      exact .variants rfl hT hτ hV hlen (fun n υs hn k hk => ih n υs hn k hk Γ' Z hΓ hΓZ
        (fun z hz hm => hzv z hz (Ty.mem_fullLifetimes_variants.mpr
          (Or.inr ⟨υs, Variants.lookup_mem hn, _, List.getElem_mem hk, hm⟩))) hzA)
  case fnPtr =>
      intro Γ Γ_fb Γ' Γ₃ Α _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen
        hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ Γ'' Z hle hΓZ hz₀ hz₁ _
      subst hΓ_fb hΓ' hΓ₃
      exact SubtypeM.fnPtr_of_leExcept hle hΓZ hz₀ hz₁ hγ hv₀ hv₁ hlen hfr hC' hδ hιlen
        hιlive hC hsat hargs hret
  case fFnPtr => intros; exact .fnPtr (by assumption)
  case sharedResLoan =>
      intros; rename_i hm he₀ he₁ hα hβ hp _ _ ihc ihf Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he₀ he₁
      exact .sharedResLoan hm rfl rfl (hΓ.lftLe hα (by avoid_lft hz₁))
        (hΓ.lftLe hβ (by avoid_lft hz₀)) hp
        ((ihc Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁)
          (LftSet.lifetimes_filterLe hΓZ _ _)).change_alpha
          (LftSet.filterLe_leExcept hΓ hΓZ))
        (ihf Γ' Z hΓ hΓZ (by avoid_sub hz₀) (by avoid_sub hz₁) hzA)
  case sharedResLoanActivate =>
      intros; rename_i hm he₀ he₁ hd hpc hcf Γ' Z hΓ hΓZ hz₀ hz₁ _
      subst he₀ he₁
      exact .sharedResLoanActivate hm rfl rfl (hΓ.lftDead hd (by avoid_lft hz₀)) hpc hcf
  case sharedBot =>
      intros; rename_i hm he0 he1 hcompat _ _ _ _ _ _ _
      exact SubtypeM.sharedBotOld hm he0 he1 hcompat
  case sharedMutBorrowDeadRight =>
      intros; rename_i hm he0 he1 hdead hc Γ' Z hΓ hΓZ hz₀ hz₁ _
      subst he0 he1
      exact .sharedMutBorrowDeadRightOld hm rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₁)) hc
  case sharedShrBorrowDeadRight =>
      intros; rename_i hm he0 he1 hdead hc Γ' Z hΓ hΓZ hz₀ hz₁ _
      subst he0 he1
      exact .sharedShrBorrowDeadRightOld hm rfl rfl (hΓ.lftDead hdead (by avoid_lft hz₁)) hc
  case sharedShrLoanLeft =>
      intros; rename_i hm he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact SubtypeM.sharedShrLoanLeftOld hm rfl rfl
        (ih Γ' Z hΓ hΓZ (by avoid_sub hz₀) hz₁ hzA)
  case sharedMutLoanRight =>
      intros; rename_i α _ _ hm he0 he1 _ ih Γ' Z hΓ hΓZ hz₀ hz₁ hzA
      subst he0 he1
      exact SubtypeM.sharedMutLoanRightOld hm rfl rfl
        (ih _ Z (hΓ.kill α) (LftCtx.avoids_kill hΓZ α) hz₀ (by avoid_sub hz₁) hzA)

/-- The block of `subtypeMBlock_leExcept`, with shared subtyping at `Α = ∅`. -/
theorem subtypeBlock_leExcept {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun Γ v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.fullLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.fullLifetimes) → SharedSubtype D Δ Γ' v₀ v₁) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun Γ Α v₀ v₁ _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v₀.fullLifetimes) →
        (∀ z ∈ Z, z ∉ v₁.fullLifetimes) → (∀ z ∈ Z, z ∉ Α.lifetimes) →
        Subtype D Δ Γ' Α v₀ v₁) Γ Α v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => ∀ Γ' (Z : Finset Lifetime), Ctx.LeExcept Z Γ Γ' →
        (∀ z ∈ Z, z ∉ Γ.live) → (∀ z ∈ Z, z ∉ v.fullLifetimes) →
        (∀ z ∈ Z, z ∉ Α.lifetimes) → Forgettable D Δ Γ' Α inside v) Γ Α inside v h) := by
  refine ⟨fun h => ?_, fun h Γ' Z hΓ => subtypeMBlock_leExcept.1 h Γ' Z hΓ,
    fun h => subtypeMBlock_leExcept.2 h⟩
  intro Γ' Z hΓ hΓZ hz₀ hz₁
  exact subtypeMBlock_leExcept.1 h Γ' Z hΓ hΓZ hz₀ hz₁ LftSet.lifetimes_empty


/-- **(W) Weakening along a fresh extension.** -/
theorem Ctx.LeExcept.extend_self (Γ : LftCtx) {βs : List Lifetime} (C : List LftOptConstraint) :
    Ctx.LeExcept βs.toFinset Γ (Γ.extend βs C) := by
  refine (Ctx.LeExcept.trans_le ⟨fun c hc => .assum ?_, fun x hx hl => .dead rfl fun hl' => ?_⟩
    (Ctx.Le.addLives_extend Γ βs C))
  · simp only [LftCtx.addLives, LftCtx.extend_eq_killSet]
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, ?_⟩
    rintro ⟨γ, hγ, -⟩
    simp [LftCtx.extendKilled] at hγ
  · rcases (LftLive.addLives_iff.mp hl') with h | h
    · exact hl h
    · exact hx (List.mem_toFinset.mpr h)


theorem SubtypeM.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m :
    SubtypeMode}
    {v₀ v₁ : Ty} (h : SubtypeM D Δ Γ Α m v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.fullLifetimes ∧ β ∉ v₁.fullLifetimes ∧
      some β ∉ Α) (C : List LftOptConstraint) :
    SubtypeM D Δ (Γ.extend βs C) Α m v₀ v₁ :=
  subtypeMBlock_leExcept.1 h _ _ (Ctx.LeExcept.extend_self Γ C)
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

theorem SharedSubtype.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ Γ v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.fullLifetimes ∧ β ∉ v₁.fullLifetimes)
    (C : List LftOptConstraint) : SharedSubtype D Δ (Γ.extend βs C) v₀ v₁ :=
  (subtypeBlock_leExcept (D := D) (Δ := Δ)).1 h _ _ (Ctx.LeExcept.extend_self Γ C)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).1)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).2.1)
    (fun z hz => (hβ z (List.mem_toFinset.mp hz)).2.2)

theorem Subtype.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (h : Subtype D Δ Γ Α v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.fullLifetimes ∧ β ∉ v₁.fullLifetimes ∧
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
    {inside : Bool} {v : Ty} (h : Forgettable D Δ Γ Α inside v) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v.fullLifetimes ∧ some β ∉ Α)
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


theorem SubtypeMV.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode} {p :
    Variance}
    {v₀ v₁ : Ty} (h : SubtypeMV D Δ Γ m p v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.fullLifetimes ∧ β ∉ v₁.fullLifetimes)
    (C : List LftOptConstraint) :
    SubtypeMV D Δ (Γ.extend βs C) m p v₀ v₁ := by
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

theorem SharedSubtypeV.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {v₀ v₁ : Ty} (h : SharedSubtypeV D Δ Γ p v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.fullLifetimes ∧ β ∉ v₁.fullLifetimes)
    (C : List LftOptConstraint) : SharedSubtypeV D Δ (Γ.extend βs C) p v₀ v₁ := by
  cases h with
  | covariant h => exact .covariant (SharedSubtype.weaken_extend h hβ C)
  | contravariant h =>
      exact .contravariant (SharedSubtype.weaken_extend h (fun β hβ' => ⟨(hβ β hβ').1, (hβ β
          hβ').2.2,
        (hβ β hβ').2.1⟩) C)
  | invariant h h' =>
      exact .invariant (SharedSubtype.weaken_extend h hβ C) (SharedSubtype.weaken_extend h' (fun β
          hβ' =>
        ⟨(hβ β hβ').1, (hβ β hβ').2.2, (hβ β hβ').2.1⟩) C)

theorem SubtypeV.weaken_extend {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {v₀ v₁ : Ty} (h : SubtypeV D Δ Γ p v₀ v₁) {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ∉ v₀.fullLifetimes ∧ β ∉ v₁.fullLifetimes)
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
