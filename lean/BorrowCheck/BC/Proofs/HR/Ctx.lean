/-
  BorrowCheck.BC.Proofs.HR.Ctx — lifetime-context facts about opening a
  function-pointer binder (`LftCtx.extend`).

  `Γ.extend βs C` first adds the fresh lifetimes `βs` and the free–free
  constraints of `C` between live lifetimes (`LftCtx.extendPre`), then kills
  every live lifetime constrained by `C` to be below a dead one. The main result
  is that this construction is monotone in the ambient context, in the sense of
  context weakening (`Ctx.Le`, stated here unfolded since `Ctx.Le` is defined
  downstream).
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.BC.Proofs.Binders

@[expose] public section

namespace BorrowCheck.BC

open Classical in
/-- `Γ.extend βs C` before its final kill: `βs` made live and the free–free
    constraints of `C` between live lifetimes added. -/
noncomputable def LftCtx.extendPre (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) : LftCtx :=
  let live₁ := Γ.live ∪ βs.toFinset
  let added : Finset LftConstraint :=
    (C.filterMap (fun c =>
      match c.shorter, c.longer with
      | some γ, some γ' => some (⟨γ, γ'⟩ : LftConstraint)
      | _, _ => none)).toFinset.filter (fun c => c.shorter ∈ live₁ ∧ c.longer ∈ live₁)
  { live := live₁
    frozen := Γ.frozen
    constraints := Γ.constraints ∪ added
    frozenLive := by
      intro α hα
      exact Finset.mem_union_left _ (Γ.frozenLive hα)
    liveValid := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
          Finset.mem_union_left _ (Γ.liveValid c hc).2⟩
      · exact (Finset.mem_filter.mp hc).2 }

open Classical in
/-- The lifetimes `Γ.extend βs C` kills. -/
noncomputable def LftCtx.extendKilled (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) : Finset Lifetime :=
  (Γ.extendPre βs C).live.filter (fun γ =>
    ∃ c ∈ C, c.shorter = some γ ∧ LftDead (Γ.extendPre βs C) c.longer)

theorem LftCtx.extend_eq_killSet (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    Γ.extend βs C = (Γ.extendPre βs C).kill (Γ.extendKilled βs C) := rfl

theorem LftCtx.mem_extendPre_live {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint} {x : Lifetime} :
    x ∈ (Γ.extendPre βs C).live ↔ x ∈ Γ.live ∨ x ∈ βs := by
  simp only [LftCtx.extendPre, Finset.mem_union, List.mem_toFinset]

theorem LftCtx.mem_extendKilled {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint} {x : Lifetime} :
    x ∈ Γ.extendKilled βs C ↔ x ∈ (Γ.extendPre βs C).live ∧
      ∃ c ∈ C, c.shorter = some x ∧ LftDead (Γ.extendPre βs C) c.longer := by
  simp only [LftCtx.extendKilled, Finset.mem_filter]

/-- A stored constraint of `extendPre` is either an ambient one, or a free–free
    constraint of `C` between live lifetimes. -/
theorem LftCtx.mem_extendPre_constraints {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint} {u v : Lifetime}
    (h : (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints) :
    ⟨u, v⟩ ∈ Γ.constraints ∨
      ((∃ c ∈ C, c.shorter = some u ∧ c.longer = some v) ∧
        u ∈ (Γ.extendPre βs C).live ∧ v ∈ (Γ.extendPre βs C).live) := by
  simp only [LftCtx.extendPre, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
    List.mem_filterMap] at h ⊢
  rcases h with h | ⟨⟨c, hc, hm⟩, hl⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨c, hc, ?_⟩, hl⟩
    split at hm
    · rename_i hs hl'
      cases hm
      exact ⟨hs, hl'⟩
    · cases hm

/-- Conversely, a free–free constraint of `C` between live lifetimes is stored. -/
theorem LftCtx.mem_extendPre_constraints_of {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftOptConstraint} {c : LftOptConstraint} (hc : c ∈ C) {u v : Lifetime}
    (hu : c.shorter = some u) (hv : c.longer = some v)
    (hul : u ∈ (Γ.extendPre βs C).live) (hvl : v ∈ (Γ.extendPre βs C).live) :
    (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints := by
  rw [LftCtx.mem_extendPre_live] at hul hvl
  simp only [LftCtx.extendPre, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
    List.mem_filterMap]
  exact Or.inr ⟨⟨c, hc, by rw [hu, hv]⟩, hul, hvl⟩

/-- A derivable ordering survives adding constraints, unless its source was dead
    to begin with (a dead intermediate may come back to life). -/
theorem LftLe.dead_or_of_constraints_subset {Γ Γ' : LftCtx}
    (hsub : Γ.constraints ⊆ Γ'.constraints) {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftDead Γ a ∨ LftLe Γ' a b := by
  induction h with
  | refl heq => exact Or.inr (.reflOld heq)
  | assum hc => exact Or.inr (.assum (hsub hc))
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₁ with hd | h₁'
      · exact Or.inl hd
      · rcases ih₂ with hd | h₂'
        · exact Or.inl (hd.leDead h₁)
        · exact Or.inr (.trans h₁' h₂')
  | deadLe hd => exact Or.inl hd

/-- Orderings transfer to a context deriving every stored edge and killing every
    non-live lifetime. -/
private theorem LftLe.lift {Q R : LftCtx}
    (hedge : ∀ u v, (⟨u, v⟩ : LftConstraint) ∈ Q.constraints →
      LftLe R (some u) (some v))
    (hdead : ∀ x, x ∉ Q.live → LftDead R (some x))
    {a b : Option Lifetime} (h : LftLe Q a b) : LftLe R a b := by
  induction h with
  | refl heq => exact .reflOld heq
  | assum hc => exact hedge _ _ hc
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      cases hd with
      | dead hα hn => subst hα; exact .deadLe (hdead _ hn)
      | emptyDead hα => subst hα; exact .deadLe (.emptyDead rfl)

open Classical in
/-- **Opening a binder is monotone in the ambient context.** If `Γ'` weakens `Γ`
    (it derives every stored constraint of `Γ` and kills every lifetime `Γ` does
    not keep live), then `Γ'.extend βs C` weakens `Γ.extend βs C`, for `βs`
    fresh in `Γ`. This is `Ctx.Le.extend`, stated unfolded. -/
theorem LftCtx.extend_le {Γ Γ' : LftCtx} {βs : List Lifetime} {C : List LftOptConstraint}
    (hc : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer))
    (hd : ∀ x, ¬ LftLive Γ x → LftDead Γ' (some x))
    (hfresh : ∀ β ∈ βs, β ∉ Γ.live) :
    (∀ c ∈ (Γ.extend βs C).constraints,
        LftLe (Γ'.extend βs C) (some c.shorter) (some c.longer)) ∧
      (∀ x, ¬ LftLive (Γ.extend βs C) x → LftDead (Γ'.extend βs C) (some x)) := by
  have hE' := LftCtx.extend_eq_killSet Γ' βs C
  have hsubl : ∀ x, x ∈ Γ'.live → x ∈ Γ.live :=
    fun x hx => Classical.byContradiction fun hn => (hd x hn).not_live hx
  have hpre : ∀ x, x ∈ (Γ'.extendPre βs C).live → x ∈ (Γ.extendPre βs C).live := by
    intro x hx
    rw [LftCtx.mem_extendPre_live] at hx ⊢
    exact hx.imp_left (hsubl x)
  have hdP' : ∀ x, x ∉ (Γ'.extendPre βs C).live →
      LftDead (Γ'.extend βs C) (some x) := by
    intro x hx
    rw [hE']
    exact LftDead.killSet_mono _ (.dead rfl hx)
  have hii : ∀ x, x ∉ (Γ.extendPre βs C).live →
      LftDead (Γ'.extend βs C) (some x) :=
    fun x hx => hdP' x fun hx' => hx (hpre x hx')
  have hiii : ∀ k ∈ Γ.extendKilled βs C, LftDead (Γ'.extend βs C) (some k) := by
    intro k hk
    obtain ⟨_, c, hcC, hcs, hcl⟩ := LftCtx.mem_extendKilled.mp hk
    by_cases hk' : k ∈ (Γ'.extendPre βs C).live
    · rw [hE']
      refine LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr ⟨hk', c, hcC, hcs, ?_⟩)
      generalize c.longer = l at hcl
      cases hcl with
      | dead hα hn => exact .dead hα fun h => hn (hpre _ h)
      | emptyDead hα => exact .emptyDead hα
    · exact hdP' k hk'
  have hi : ∀ u v, (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints →
      LftLe (Γ'.extend βs C) (some u) (some v) := by
    intro u v huv
    rcases LftCtx.mem_extendPre_constraints huv with hΓ | ⟨⟨c, hcC, hcs, hcl⟩, _, _⟩
    · have hsub : Γ'.constraints ⊆ (Γ'.extendPre βs C).constraints :=
        fun _ h => Finset.mem_union_left _ h
      rcases LftLe.dead_or_of_constraints_subset hsub (hc _ hΓ) with hdu | hle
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
  refine ⟨fun c hcm => hi _ _ (Finset.mem_filter.mp hcm).1, fun x hx => ?_⟩
  by_cases hxP : x ∈ (Γ.extendPre βs C).live
  · have hk : ∃ k ∈ Γ.extendKilled βs C,
        LftLe (Γ.extendPre βs C) (some x) (some k) :=
      Classical.byContradiction fun hn => hx (Finset.mem_filter.mpr ⟨hxP, hn⟩)
    obtain ⟨k, hkK, hle⟩ := hk
    exact LftDead.leDead (hiii k hkK) (LftLe.lift hi hii hle)
  · exact hii x hxP

/-! ### Self-entailment of opened constraints -/

open Classical in
/-- **Constraints entail themselves.** A list of constraints holds in the
    context it extends: live–live constraints are added, a constraint with a
    dead longer end kills its shorter end, and a dead shorter end is below
    everything. -/
theorem LftCtx.extend_satisfies_of_mem (Γ : LftCtx) (βs : List Lifetime)
    {C : List LftOptConstraint} {c : LftOptConstraint} (hc : c ∈ C) :
    LftLe (Γ.extend βs C) c.shorter c.longer := by
  rw [LftCtx.extend_eq_killSet]
  rcases hcs : c.shorter with _ | u
  · exact .deadLe (.emptyDead rfl)
  · by_cases hu : u ∈ ((Γ.extendPre βs C).kill (Γ.extendKilled βs C)).live
    · have huP : u ∈ (Γ.extendPre βs C).live := (Finset.mem_filter.mp hu).1
      have hnk : u ∉ Γ.extendKilled βs C :=
        fun hk => (Finset.mem_filter.mp hu).2 ⟨u, hk, .refl⟩
      rcases hcl : c.longer with _ | v
      · exact (hnk (LftCtx.mem_extendKilled.mpr
          ⟨huP, c, hc, hcs, by rw [hcl]; exact .emptyDead rfl⟩)).elim
      · by_cases hv : v ∈ (Γ.extendPre βs C).live
        · exact (LftLe.assum
            (LftCtx.mem_extendPre_constraints_of hc hcs hcl huP hv)).killSet_mono _
        · exact (hnk (LftCtx.mem_extendKilled.mpr
            ⟨huP, c, hc, hcs, by rw [hcl]; exact .dead rfl hv⟩)).elim
    · exact .deadLe (.dead rfl hu)

/-- `LftCtx.extend_satisfies_of_mem`, for the whole list. -/
theorem LftCtx.extend_satisfiesList_self (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    (Γ.extend βs C).SatisfiesList C :=
  fun _ hc => LftCtx.extend_satisfies_of_mem Γ βs hc

/-! ### Opening and local closure -/

/-- Opening a binder beyond those of a locally closed lifetime is the identity. -/
theorem LftVar.openLft_of_LC {A : List Nat} {k : Nat}
    {βs : List (Option Lifetime)} {a : Option LftVar} (h : LftVar.ClosedIn A a)
    (hk : A.length ≤ k) : a.bind (LftVar.open βs k) = a := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · have hd : d < A.length := h.1
    simp [LftVar.open, show d ≠ k by omega]

/-- Opening a binder beyond those of a locally closed value is the identity. -/
theorem Ty.openLft_of_LC (βs : List (Option Lifetime))
    (τ : Ty) :
    ∀ (A : List Nat) (k : Nat), τ.ClosedIn A → A.length ≤ k → τ.open βs k = τ := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (k : Nat), τ.ClosedIn A → A.length ≤ k →
      τ.open βs k = τ)
    (motive_2 := fun τs => ∀ (A : List Nat) (k : Nat), Tys.ClosedIn A τs → A.length ≤ k →
      τs.map (Ty.open βs k) = τs)
    (motive_3 := fun V => ∀ (A : List Nat) (k : Nat), Variants.ClosedIn A V → A.length ≤ k →
      V.map (Option.map (List.map (Ty.open βs k))) = V)
    (motive_4 := fun υs? => ∀ (A : List Nat) (k : Nat), OptTys.ClosedIn A υs? → A.length ≤ k →
      υs?.map (List.map (Ty.open βs k)) = υs?)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.open]
  case tuple =>
    intro τs ih A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ih A k h hk]
  case mutBorrow =>
    intro α p q ihp ihq A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ihp A k h.2.1 hk, ihq A k h.2.2 hk,
      LftVar.openLft_of_LC h.1 hk]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ih A k h.2 hk, LftVar.openLft_of_LC h.1 hk]
  case box | bot =>
    intros
    rename_i ih A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ih A k h hk]
  case resBorrow =>
    intro α p β f ihp ihf A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ihp A k h.2.1 hk, ihf A k h.2.2.2 hk,
      LftVar.openLft_of_LC h.1 hk, LftVar.openLft_of_LC h.2.2.1 hk]
  case resLoan =>
    intro α p q β f ihp ihq ihf A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ihp A k h.2.1 hk, ihq A k h.2.2.1 hk, ihf A k h.2.2.2.2 hk,
      LftVar.openLft_of_LC h.1 hk, LftVar.openLft_of_LC h.2.2.2.1 hk]
  case adt =>
    intro T αs τs ih A k h hk
    simp only [Ty.ClosedIn] at h
    have hα : αs.map (·.bind (LftVar.open βs k)) = αs :=
      (List.map_congr_left (fun a ha => LftVar.openLft_of_LC (h.1 a ha) hk)).trans
        (List.map_id' αs)
    simp only [Ty.open, ih A k h.2 hk, hα]
  case cons =>
    intro T n τs υs ih ihυ A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ih A k h.1 hk, ihυ A k h.2 hk]
  case fnPtr =>
    intro n C τs τ ihs ih A k h hk
    simp only [Ty.ClosedIn] at h
    have hk' : (n :: A).length ≤ k + 1 := by simpa using hk
    have hC : LftVarConstraint.open βs (k + 1) C = C := by
      simp only [LftVarConstraint.open]
      refine (List.map_congr_left (fun γ hγ => ?_)).trans (List.map_id' C)
      rw [LftVar.openLft_of_LC (h.1 γ hγ).1 hk', LftVar.openLft_of_LC (h.1 γ hγ).2 hk']
    simp only [Ty.open, ihs (n :: A) (k + 1) h.2.1 hk',
      ih (n :: A) (k + 1) h.2.2 hk', hC]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A k h hk
    simp only [Ty.ClosedIn] at h
    simp only [Ty.open, ih₀ A k h.1 hk, ih₁ A k h.2 hk]
  case variants =>
    intro T τs V ih ihV A k h hk
    simp only [Ty.ClosedIn] at h
    rw [Ty.open_variants, ih A k h.1 hk, ihV A k h.2 hk]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs A k h hk
    simp only [Tys.ClosedIn] at h
    simp only [List.map_cons, ih A k h.1 hk, ihs A k h.2 hk]
  case nil => intros; rfl
  case cons =>
    intro υs? V h₀ h A k hc hk
    simp only [Variants.ClosedIn] at hc
    simp only [List.map_cons, h₀ A k hc.1 hk, h A k hc.2 hk]
  case none => intros; rfl
  case some =>
    intro υs ih A k hc hk
    simp only [OptTys.ClosedIn] at hc
    simp only [Option.map_some, ih A k hc hk]

/-- Opening a lifetime commutes with renaming its free lifetimes. -/
theorem LftVar.openLft_rename (f : Lifetime → Lifetime) (k : Nat)
    (βs : List (Option Lifetime)) (a : Option LftVar) :
    (a.bind (LftVar.open βs k)).map (LftVar.rename f) =
      (a.map (LftVar.rename f)).bind (LftVar.open (βs.map (·.map f)) k) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : d = k
    · rcases hβ : βs[i]? with _ | β
      · simp [LftVar.open, LftVar.rename, hd, hβ]
      · rcases β with _ | β
        · simp [LftVar.open, LftVar.rename, hd, hβ, LftVar.ofOpt]
        · simp [LftVar.open, LftVar.rename, hd, hβ, LftVar.ofOpt]
    · simp [LftVar.open, LftVar.rename, hd]

/-- Opening constraints commutes with renaming their free lifetimes. -/
theorem LftVarConstraint.openLft_rename (f : Lifetime → Lifetime)
    (k : Nat) (βs : List (Option Lifetime)) (C : List LftVarConstraint) :
    (LftVarConstraint.open βs k C).map
        (fun c => ⟨c.shorter.map (LftVar.rename f), c.longer.map (LftVar.rename f)⟩) =
      LftVarConstraint.open (βs.map (·.map f)) k
        (C.map (fun c => ⟨c.shorter.map (LftVar.rename f),
          c.longer.map (LftVar.rename f)⟩)) := by
  simp only [LftVarConstraint.open, List.map_map, Function.comp_def,
    LftVar.openLft_rename]

/-- Opening the outermost binder of a locally closed value with as many
lifetimes as the binder binds yields a value closed under the remaining binders. -/
theorem LftVar.LC_openLft {A : List Nat} {n : Nat}
    {βs : List (Option Lifetime)} (hβ : βs.length = n) {a : Option LftVar}
    (h : LftVar.ClosedIn (A ++ [n]) a) :
    LftVar.ClosedIn A (a.bind (LftVar.open βs A.length)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · obtain ⟨m, hA, h⟩ := (LftVar.LC_bound_iff _ ⟨d, i⟩).mp h
    · rcases Nat.lt_trichotomy d A.length with hd | rfl | hd
      · rw [List.getElem?_append_left hd] at hA
        simp only [Option.bind_some, LftVar.open, show d ≠ A.length by omega, ite_false]
        exact (LftVar.LC_bound_iff _ _).mpr ⟨m, hA, h⟩
      · rw [List.getElem?_append_right le_rfl] at hA
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hA
        subst hA
        rcases hβi : βs[i]? with _ | β
        · rw [List.getElem?_eq_none_iff] at hβi
          simp only at h
          omega
        · rcases β with _ | β
          · simp [LftVar.open, hβi, LftVar.ofOpt, LftVar.ClosedIn]
          · simp [LftVar.open, hβi, LftVar.ofOpt, LftVar.ClosedIn]
      · rw [List.getElem?_eq_none (by simp; omega)] at hA
        cases hA

/-- Opening the outermost binder of a locally closed value (see
`LftVar.LC_openLft`). -/
theorem Ty.LC_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    ∀ (A : List Nat), τ.ClosedIn (A ++ [n]) → (τ.open βs A.length).ClosedIn A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.ClosedIn (A ++ [n]) → (τ.open βs A.length).ClosedIn A)
    (motive_2 := fun τs => ∀ (A : List Nat), Tys.ClosedIn (A ++ [n]) τs →
      Tys.ClosedIn A (τs.map (Ty.open βs A.length)))
    (motive_3 := fun V => ∀ (A : List Nat), Variants.ClosedIn (A ++ [n]) V →
      Variants.ClosedIn A (V.map (Option.map (List.map (Ty.open βs A.length)))))
    (motive_4 := fun υs? => ∀ (A : List Nat), OptTys.ClosedIn (A ++ [n]) υs? →
      OptTys.ClosedIn A (υs?.map (List.map (Ty.open βs A.length))))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.open, Ty.ClosedIn]
  case tuple =>
    intro τs ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ih A h.2⟩
  case box | bot =>
    intros
    rename_i ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, LftVar.LC_openLft hβ h.2.2.1,
      ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.LC_openLft hβ h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    refine ⟨fun a ha => ?_, ih A h.2⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    exact LftVar.LC_openLft hβ (h.1 a₀ ha₀)
  case cons =>
    intro T m τs υs ih ihυ A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨ih A h.1, ihυ A h.2⟩
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    refine ⟨fun c hc => ?_, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
    simp only [LftVarConstraint.open, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).1,
      LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Ty.open, Ty.ClosedIn] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V ih ihV A h
    simp only [Ty.open_variants, Ty.ClosedIn] at h ⊢
    exact ⟨ih A h.1, ihV A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro υs? V h₀ h A hc
    exact ⟨h₀ A hc.1, h A hc.2⟩
  case none => intros; trivial
  case some =>
    intro υs ih A hc
    exact ih A hc

/-- Opening the body of a function pointer closes it. -/
theorem Ty.LC_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {τ : Ty} (h : τ.ClosedIn [n]) : (τ.open βs).ClosedIn [] :=
  Ty.LC_openLft hβ τ [] h

/-! ### A lifetime-insensitive size

Recursing into an opened function-pointer body leaves the structural order:
`τ.openBody βs` is not a subterm of `.fnPtr n C τs τ`. `Ty.nodes` counts
nodes and ignores lifetimes, so it is invariant under opening
(`Ty.nodes_openLft`) and decreases into every component. -/

mutual
/-- The number of nodes of a value, ignoring lifetimes and constraints. -/
def Ty.nodes : Ty → Nat
  | .lit _ => 1
  | .var _ => 1
  | .tuple τs => Tys.nodes τs + 1
  | .mutBorrow _ p c => p.nodes + c.nodes + 1
  | .shrBorrow _ τ => τ.nodes + 1
  | .mutLoan _ τ => τ.nodes + 1
  | .shrLoan _ τ => τ.nodes + 1
  | .resBorrow _ p _ f => p.nodes + f.nodes + 1
  | .resLoan _ p c _ f => p.nodes + c.nodes + f.nodes + 1
  | .box τ => τ.nodes + 1
  | .adt _ _ τs => Tys.nodes τs + 1
  | .cons _ _ τs υs => Tys.nodes τs + Tys.nodes υs + 1
  | .bot τ => τ.nodes + 1
  | .fnPtr _ _ τs τ => Tys.nodes τs + τ.nodes + 1
  | .symbolic _ _ => 1
  | .ifThenElse _ a b => a.nodes + b.nodes + 1
  | .variants _ τs V => Tys.nodes τs + Variants.nodes V + 1

/-- `Ty.nodes`, summed over a list. -/
def Tys.nodes : List Ty → Nat
  | [] => 0
  | τ :: τs => τ.nodes + Tys.nodes τs

/-- `Ty.nodes`, summed over the field types of a set of variants. -/
def Variants.nodes : List (Option (List Ty)) → Nat
  | [] => 0
  | υs? :: V => OptTys.nodes υs? + Variants.nodes V

/-- `Ty.nodes`, summed over optional field types. -/
def OptTys.nodes : Option (List Ty) → Nat
  | none => 0
  | some υs => Tys.nodes υs
end

/-- An element of a list has at most as many nodes as the whole list. -/
theorem Tys.nodes_getElem_le :
    ∀ (τs : List Ty) (i : Nat) (hi : i < τs.length), τs[i].nodes ≤ Tys.nodes τs
  | _ :: _, 0, _ => by
      simp only [List.getElem_cons_zero, Tys.nodes]
      omega
  | _ :: τs, i + 1, hi => by
      simp only [List.getElem_cons_succ, Tys.nodes]
      have := Tys.nodes_getElem_le τs i (by simpa using hi)
      omega

/-- Opening does not change the number of nodes. -/
theorem Ty.nodes_openLft (βs : List (Option Lifetime)) (τ : Ty) :
    ∀ k, (τ.open βs k).nodes = τ.nodes := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ k, (τ.open βs k).nodes = τ.nodes)
    (motive_2 := fun τs => ∀ k, Tys.nodes (τs.map (Ty.open βs k)) = Tys.nodes τs)
    (motive_3 := fun V => ∀ k, Variants.nodes (V.map (Option.map (List.map (Ty.open βs k)))) =
      Variants.nodes V)
    (motive_4 := fun υs? => ∀ k, OptTys.nodes (υs?.map (List.map (Ty.open βs k))) =
      OptTys.nodes υs?)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.open, Ty.nodes]
  case tuple =>
    intro τs ih k
    simp only [Ty.open, Ty.nodes, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Ty.open, Ty.nodes, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih k
    simp only [Ty.open, Ty.nodes, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Ty.open, Ty.nodes, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [Ty.open, Ty.nodes, ihp, ihq, ihf]
  case adt =>
    intro T αs τs ih k
    simp only [Ty.open, Ty.nodes, ih]
  case cons =>
    intro T n τs υs ih ihυ k
    simp only [Ty.open, Ty.nodes, ih, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [Ty.open, Ty.nodes, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [Ty.open, Ty.nodes, ih₀, ih₁]
  case variants =>
    intro T τs V ih ihV k
    simp only [Ty.open_variants, Ty.nodes, ih, ihV]
  case nil => intro k; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, Tys.nodes, ih, ihs]
  case nil => intro k; rfl
  case cons =>
    intro υs? V h₀ h k
    simp only [List.map_cons, Variants.nodes, h₀, h]
  case none => intro k; rfl
  case some =>
    intro υs ih k
    simp only [Option.map_some, OptTys.nodes, ih]

@[simp] theorem Ty.nodes_openBody (βs : List (Option Lifetime)) (τ : Ty) :
    (τ.open βs).nodes = τ.nodes :=
  Ty.nodes_openLft βs τ 0

/-- Extending a lifetime context with no lifetime and no constraint leaves it unchanged. -/
theorem LftCtx.extend_nil_nil (Γ : LftCtx) : Γ.extend [] [] = Γ := by
  cases Γ
  simp [LftCtx.extend, LftCtx.kill]

end BorrowCheck.BC

end
