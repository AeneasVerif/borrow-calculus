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

@[expose] public section

namespace BorrowCheck.BC

open Classical in
/-- `Γ.extend βs C` before its final kill: `βs` made live and the free–free
    constraints of `C` between live lifetimes added. -/
noncomputable def LftCtx.extendPre (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftVarConstraint) : LftCtx :=
  let live₁ := Γ.live ∪ βs.toFinset
  let added : Finset LftConstraint :=
    (C.filterMap (fun c =>
      match c.shorter, c.longer with
      | some (.free γ), some (.free γ') => some (⟨γ, γ'⟩ : LftConstraint)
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
    (C : List LftVarConstraint) : Finset Lifetime :=
  (Γ.extendPre βs C).live.filter (fun γ =>
    ∃ c ∈ C, c.shorter = some (.free γ) ∧ LftDead (Γ.extendPre βs C) c.longer)

theorem LftCtx.extend_eq_killSet (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftVarConstraint) :
    Γ.extend βs C = (Γ.extendPre βs C).killSet (Γ.extendKilled βs C) := rfl

theorem LftCtx.mem_extendPre_live {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftVarConstraint} {x : Lifetime} :
    x ∈ (Γ.extendPre βs C).live ↔ x ∈ Γ.live ∨ x ∈ βs := by
  simp only [LftCtx.extendPre, Finset.mem_union, List.mem_toFinset]

theorem LftCtx.mem_extendKilled {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftVarConstraint} {x : Lifetime} :
    x ∈ Γ.extendKilled βs C ↔ x ∈ (Γ.extendPre βs C).live ∧
      ∃ c ∈ C, c.shorter = some (.free x) ∧ LftDead (Γ.extendPre βs C) c.longer := by
  simp only [LftCtx.extendKilled, Finset.mem_filter]

/-- A stored constraint of `extendPre` is either an ambient one, or a free–free
    constraint of `C` between live lifetimes. -/
theorem LftCtx.mem_extendPre_constraints {Γ : LftCtx} {βs : List Lifetime}
    {C : List LftVarConstraint} {u v : Lifetime}
    (h : (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints) :
    ⟨u, v⟩ ∈ Γ.constraints ∨
      ((∃ c ∈ C, c.shorter = some (.free u) ∧ c.longer = some (.free v)) ∧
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
    {C : List LftVarConstraint} {c : LftVarConstraint} (hc : c ∈ C) {u v : Lifetime}
    (hu : c.shorter = some (.free u)) (hv : c.longer = some (.free v))
    (hul : u ∈ (Γ.extendPre βs C).live) (hvl : v ∈ (Γ.extendPre βs C).live) :
    (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints := by
  rw [LftCtx.mem_extendPre_live] at hul hvl
  simp only [LftCtx.extendPre, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
    List.mem_filterMap]
  exact Or.inr ⟨⟨c, hc, by rw [hu, hv]⟩, hul, hvl⟩

/-- A derivable ordering survives adding constraints, unless its source was dead
    to begin with (a dead intermediate may come back to life). -/
theorem LftLe.dead_or_of_constraints_subset {Γ Γ' : LftCtx}
    (hsub : Γ.constraints ⊆ Γ'.constraints) {a b : Option LftVar} (h : LftLe Γ a b) :
    LftDead Γ a ∨ LftLe Γ' a b := by
  induction h with
  | refl heq => exact Or.inr (.refl heq)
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
      LftLe R (some (.free u)) (some (.free v)))
    (hdead : ∀ x, x ∉ Q.live → LftDead R (some (.free x)))
    {a b : Option LftVar} (h : LftLe Q a b) : LftLe R a b := by
  induction h with
  | refl heq => exact .refl heq
  | assum hc => exact hedge _ _ hc
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      cases hd with
      | mem hn => exact .deadLe (hdead _ hn)
      | empty => exact .deadLe .empty

open Classical in
/-- **Opening a binder is monotone in the ambient context.** If `Γ'` weakens `Γ`
    (it derives every stored constraint of `Γ` and kills every lifetime `Γ` does
    not keep live), then `Γ'.extend βs C` weakens `Γ.extend βs C`, for `βs`
    fresh in `Γ`. This is `Ctx.Le.extend`, stated unfolded. -/
theorem LftCtx.extend_le {Γ Γ' : LftCtx} {βs : List Lifetime} {C : List LftVarConstraint}
    (hc : ∀ c ∈ Γ.constraints, LftLe Γ' (some (.free c.shorter)) (some (.free c.longer)))
    (hd : ∀ x, ¬ LftLive Γ x → LftDead Γ' (some (.free x)))
    (hfresh : ∀ β ∈ βs, β ∉ Γ.live) :
    (∀ c ∈ (Γ.extend βs C).constraints,
        LftLe (Γ'.extend βs C) (some (.free c.shorter)) (some (.free c.longer))) ∧
      (∀ x, ¬ LftLive (Γ.extend βs C) x → LftDead (Γ'.extend βs C) (some (.free x))) := by
  have hE' := LftCtx.extend_eq_killSet Γ' βs C
  have hsubl : ∀ x, x ∈ Γ'.live → x ∈ Γ.live :=
    fun x hx => Classical.byContradiction fun hn => (hd x hn).not_live hx
  have hpre : ∀ x, x ∈ (Γ'.extendPre βs C).live → x ∈ (Γ.extendPre βs C).live := by
    intro x hx
    rw [LftCtx.mem_extendPre_live] at hx ⊢
    exact hx.imp_left (hsubl x)
  have hdP' : ∀ x, x ∉ (Γ'.extendPre βs C).live →
      LftDead (Γ'.extend βs C) (some (.free x)) := by
    intro x hx
    rw [hE']
    exact LftDead.killSet_mono _ (.mem hx)
  have hii : ∀ x, x ∉ (Γ.extendPre βs C).live →
      LftDead (Γ'.extend βs C) (some (.free x)) :=
    fun x hx => hdP' x fun hx' => hx (hpre x hx')
  have hiii : ∀ k ∈ Γ.extendKilled βs C, LftDead (Γ'.extend βs C) (some (.free k)) := by
    intro k hk
    obtain ⟨_, c, hcC, hcs, hcl⟩ := LftCtx.mem_extendKilled.mp hk
    by_cases hk' : k ∈ (Γ'.extendPre βs C).live
    · rw [hE']
      refine LftDead.killSet_mem _ (LftCtx.mem_extendKilled.mpr ⟨hk', c, hcC, hcs, ?_⟩)
      generalize c.longer = l at hcl
      cases hcl with
      | mem hn => exact .mem fun h => hn (hpre _ h)
      | empty => exact .empty
    · exact hdP' k hk'
  have hi : ∀ u v, (⟨u, v⟩ : LftConstraint) ∈ (Γ.extendPre βs C).constraints →
      LftLe (Γ'.extend βs C) (some (.free u)) (some (.free v)) := by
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
            (LftCtx.mem_extendKilled.mpr ⟨hu', c, hcC, hcs, by rw [hcl]; exact .mem hv'⟩)
      · exact .deadLe (hdP' u hu')
  rw [LftCtx.extend_eq_killSet Γ βs C]
  refine ⟨fun c hcm => hi _ _ (Finset.mem_filter.mp hcm).1, fun x hx => ?_⟩
  by_cases hxP : x ∈ (Γ.extendPre βs C).live
  · have hk : ∃ k ∈ Γ.extendKilled βs C,
        LftLe (Γ.extendPre βs C) (some (.free x)) (some (.free k)) :=
      Classical.byContradiction fun hn => hx (Finset.mem_filter.mpr ⟨hxP, hn⟩)
    obtain ⟨k, hkK, hle⟩ := hk
    exact LftDead.leDead (hiii k hkK) (LftLe.lift hi hii hle)
  · exact hii x hxP

/-! ### Self-entailment of opened constraints -/

/-- Opening a lifetime that is locally closed under one binder of arity `n`
    with `n` lifetimes leaves no bound lifetime. -/
theorem LftVar.openLft_zero_ne_bound {n : Nat} {βs : List (Option Lifetime)}
    (hlen : βs.length = n) {α : Option LftVar} (h : LftVar.ClosedIn [n] α) (b : BoundLft) :
    α.bind (LftVar.openLft 0 βs) ≠ some (.bound b) := by
  rcases α with _ | ⟨a | ⟨d, i⟩⟩
  · simp
  · simp [LftVar.openLft]
  · rcases d with _ | d
    · have hi : i < βs.length := by simpa [LftVar.ClosedIn, hlen] using h
      simp only [Option.bind_some, LftVar.openLft, List.getElem?_eq_getElem hi]
      cases βs[i] <;> simp [LftVar.ofOpt]
    · simp [LftVar.ClosedIn] at h

open Classical in
/-- **Opened constraints entail themselves.** A constraint list without bound
    lifetimes holds in the context it extends: live–live constraints are added,
    a constraint with a dead longer end kills its shorter end, and a dead
    shorter end is below everything. -/
theorem LftCtx.extend_satisfiesList_self (Γ : LftCtx) (βs : List Lifetime)
    {C : List LftVarConstraint}
    (hC : ∀ c ∈ C,
      (∀ b, c.shorter ≠ some (.bound b)) ∧ (∀ b, c.longer ≠ some (.bound b))) :
    (Γ.extend βs C).SatisfiesList C := by
  intro c hc
  rw [LftCtx.extend_eq_killSet]
  obtain ⟨hs, hl⟩ := hC c hc
  rcases hcs : c.shorter with _ | ⟨u | b⟩
  · exact .deadLe .empty
  · by_cases hu : u ∈ ((Γ.extendPre βs C).killSet (Γ.extendKilled βs C)).live
    · have huP : u ∈ (Γ.extendPre βs C).live := (Finset.mem_filter.mp hu).1
      have hnk : u ∉ Γ.extendKilled βs C :=
        fun hk => (Finset.mem_filter.mp hu).2 ⟨u, hk, .refl rfl⟩
      rcases hcl : c.longer with _ | ⟨v | b⟩
      · exact (hnk (LftCtx.mem_extendKilled.mpr
          ⟨huP, c, hc, hcs, by rw [hcl]; exact .empty⟩)).elim
      · by_cases hv : v ∈ (Γ.extendPre βs C).live
        · exact (LftLe.assum
            (LftCtx.mem_extendPre_constraints_of hc hcs hcl huP hv)).killSet_mono _
        · exact (hnk (LftCtx.mem_extendKilled.mpr
            ⟨huP, c, hc, hcs, by rw [hcl]; exact .mem hv⟩)).elim
      · exact (hl b hcl).elim
    · exact .deadLe (.mem hu)
  · exact (hs b hcs).elim

open Classical in
/-- A constraint without bound lifetimes holds in the context extended with the
    constraints it belongs to (see `LftCtx.extend_satisfiesList_self`). -/
theorem LftCtx.extend_satisfies_of_mem (Γ : LftCtx) (βs : List Lifetime)
    {C : List LftVarConstraint} {c : LftVarConstraint} (hc : c ∈ C)
    (hs : ∀ b, c.shorter ≠ some (.bound b)) (hl : ∀ b, c.longer ≠ some (.bound b)) :
    LftLe (Γ.extend βs C) c.shorter c.longer := by
  rw [LftCtx.extend_eq_killSet]
  rcases hcs : c.shorter with _ | ⟨u | b⟩
  · exact .deadLe .empty
  · by_cases hu : u ∈ ((Γ.extendPre βs C).killSet (Γ.extendKilled βs C)).live
    · have huP : u ∈ (Γ.extendPre βs C).live := (Finset.mem_filter.mp hu).1
      have hnk : u ∉ Γ.extendKilled βs C :=
        fun hk => (Finset.mem_filter.mp hu).2 ⟨u, hk, .refl rfl⟩
      rcases hcl : c.longer with _ | ⟨v | b⟩
      · exact (hnk (LftCtx.mem_extendKilled.mpr
          ⟨huP, c, hc, hcs, by rw [hcl]; exact .empty⟩)).elim
      · by_cases hv : v ∈ (Γ.extendPre βs C).live
        · exact (LftLe.assum
            (LftCtx.mem_extendPre_constraints_of hc hcs hcl huP hv)).killSet_mono _
        · exact (hnk (LftCtx.mem_extendKilled.mpr
            ⟨huP, c, hc, hcs, by rw [hcl]; exact .mem hv⟩)).elim
      · exact (hl b hcl).elim
    · exact .deadLe (.mem hu)
  · exact (hs b hcs).elim

/-- The constraints of a locally closed function pointer, opened with fresh
    lifetimes, hold in the context they extend. -/
theorem LftCtx.extend_satisfiesList_openBody (Γ : LftCtx) {n : Nat}
    {C : List LftVarConstraint}
    (hC : ∀ c ∈ C, LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer)
    {βs : List Lifetime} (hlen : βs.length = n) :
    (Γ.extend βs (LftVarConstraint.openBody (βs.map some) C)).SatisfiesList
      (LftVarConstraint.openBody (βs.map some) C) := by
  have hlen' : (βs.map some).length = n := by rw [List.length_map]; exact hlen
  apply LftCtx.extend_satisfiesList_self
  intro c hc
  simp only [LftVarConstraint.openBody, LftVarConstraint.openLft, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨LftVar.openLft_zero_ne_bound hlen' (hC c₀ hc₀).1,
    LftVar.openLft_zero_ne_bound hlen' (hC c₀ hc₀).2⟩

/-! ### Opening and local closure -/

/-- Opening a binder beyond those of a locally closed lifetime is the identity. -/
theorem LftVar.openLft_of_LC {A : List Nat} {k : Nat}
    {βs : List (Option Lifetime)} {a : Option LftVar} (h : LftVar.ClosedIn A a)
    (hk : A.length ≤ k) : a.bind (LftVar.openLft k βs) = a := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · have hd : d < A.length := by
      simp only [LftVar.ClosedIn] at h
      split at h
      · rename_i m hA
        exact (List.getElem?_eq_some_iff.mp hA).1
      · exact h.elim
    simp [LftVar.openLft, show d ≠ k by omega]

/-- Opening a binder beyond those of a locally closed value is the identity. -/
theorem Value.openLft_of_LC (βs : List (Option Lifetime))
    (τ : Value) :
    ∀ (A : List Nat) (k : Nat), τ.ClosedIn A → A.length ≤ k → τ.openLft k βs = τ := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (k : Nat), τ.ClosedIn A → A.length ≤ k →
      τ.openLft k βs = τ)
    (motive_2 := fun τs => ∀ (A : List Nat) (k : Nat), Values.ClosedIn A τs → A.length ≤ k →
      τs.map (Value.openLft k βs) = τs)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft]
  case tuple =>
    intro τs ih A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ih A k h hk]
  case mutBorrow =>
    intro α p q ihp ihq A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ihp A k h.2.1 hk, ihq A k h.2.2 hk,
      LftVar.openLft_of_LC h.1 hk]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ih A k h.2 hk, LftVar.openLft_of_LC h.1 hk]
  case box | bot =>
    intros
    rename_i ih A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ih A k h hk]
  case resBorrow =>
    intro α p β f ihp ihf A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ihp A k h.2.1 hk, ihf A k h.2.2.2 hk,
      LftVar.openLft_of_LC h.1 hk, LftVar.openLft_of_LC h.2.2.1 hk]
  case resLoan =>
    intro α p q β f ihp ihq ihf A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ihp A k h.2.1 hk, ihq A k h.2.2.1 hk, ihf A k h.2.2.2.2 hk,
      LftVar.openLft_of_LC h.1 hk, LftVar.openLft_of_LC h.2.2.2.1 hk]
  case adt =>
    intro T αs τs ih A k h hk
    simp only [Value.ClosedIn] at h
    have hα : αs.map (·.bind (LftVar.openLft k βs)) = αs :=
      (List.map_congr_left (fun a ha => LftVar.openLft_of_LC (h.1 a ha) hk)).trans
        (List.map_id' αs)
    simp only [Value.openLft, ih A k h.2 hk, hα]
  case cons =>
    intro T n τs υs ih ihυ A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ih A k h.1 hk, ihυ A k h.2 hk]
  case fnPtr =>
    intro n C τs τ ihs ih A k h hk
    simp only [Value.ClosedIn] at h
    have hk' : (n :: A).length ≤ k + 1 := by simpa using hk
    have hC : LftVarConstraint.openLft (k + 1) βs C = C := by
      simp only [LftVarConstraint.openLft]
      refine (List.map_congr_left (fun γ hγ => ?_)).trans (List.map_id' C)
      rw [LftVar.openLft_of_LC (h.1 γ hγ).1 hk', LftVar.openLft_of_LC (h.1 γ hγ).2 hk']
    simp only [Value.openLft, ihs (n :: A) (k + 1) h.2.1 hk',
      ih (n :: A) (k + 1) h.2.2 hk', hC]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A k h hk
    simp only [Value.ClosedIn] at h
    simp only [Value.openLft, ih₀ A k h.1 hk, ih₁ A k h.2 hk]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs A k h hk
    simp only [Values.ClosedIn] at h
    simp only [List.map_cons, ih A k h.1 hk, ihs A k h.2 hk]

/-- Opening a lifetime commutes with renaming its free lifetimes. -/
theorem LftVar.openLft_rename (f : Lifetime → Lifetime) (k : Nat)
    (βs : List (Option Lifetime)) (a : Option LftVar) :
    (a.bind (LftVar.openLft k βs)).map (LftVar.rename f) =
      (a.map (LftVar.rename f)).bind (LftVar.openLft k (βs.map (·.map f))) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · by_cases hd : d = k
    · rcases hβ : βs[i]? with _ | β
      · simp [LftVar.openLft, LftVar.rename, hd, hβ]
      · rcases β with _ | β
        · simp [LftVar.openLft, LftVar.rename, hd, hβ, LftVar.ofOpt]
        · simp [LftVar.openLft, LftVar.rename, hd, hβ, LftVar.ofOpt]
    · simp [LftVar.openLft, LftVar.rename, hd]

/-- Opening constraints commutes with renaming their free lifetimes. -/
theorem LftVarConstraint.openLft_rename (f : Lifetime → Lifetime)
    (k : Nat) (βs : List (Option Lifetime)) (C : List LftVarConstraint) :
    (LftVarConstraint.openLft k βs C).map
        (fun c => ⟨c.shorter.map (LftVar.rename f), c.longer.map (LftVar.rename f)⟩) =
      LftVarConstraint.openLft k (βs.map (·.map f))
        (C.map (fun c => ⟨c.shorter.map (LftVar.rename f),
          c.longer.map (LftVar.rename f)⟩)) := by
  simp only [LftVarConstraint.openLft, List.map_map, Function.comp_def,
    LftVar.openLft_rename]

/-- Opening the outermost binder of a locally closed value with as many
lifetimes as the binder binds yields a value closed under the remaining binders. -/
theorem LftVar.LC_openLft {A : List Nat} {n : Nat}
    {βs : List (Option Lifetime)} (hβ : βs.length = n) {a : Option LftVar}
    (h : LftVar.ClosedIn (A ++ [n]) a) :
    LftVar.ClosedIn A (a.bind (LftVar.openLft A.length βs)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · simp only [LftVar.ClosedIn] at h
    split at h
    · rename_i m hA
      rcases Nat.lt_trichotomy d A.length with hd | rfl | hd
      · rw [List.getElem?_append_left hd] at hA
        simpa [LftVar.openLft, show d ≠ A.length by omega, LftVar.ClosedIn, hA] using h
      · rw [List.getElem?_append_right le_rfl] at hA
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hA
        subst hA
        rcases hβi : βs[i]? with _ | β
        · rw [List.getElem?_eq_none_iff] at hβi
          omega
        · rcases β with _ | β
          · simp [LftVar.openLft, hβi, LftVar.ofOpt, LftVar.ClosedIn]
          · simp [LftVar.openLft, hβi, LftVar.ofOpt, LftVar.ClosedIn]
      · rw [List.getElem?_eq_none (by simp; omega)] at hA
        cases hA
    · exact h.elim

/-- Opening the outermost binder of a locally closed value (see
`LftVar.LC_openLft`). -/
theorem Value.LC_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Value) :
    ∀ (A : List Nat), τ.ClosedIn (A ++ [n]) → (τ.openLft A.length βs).ClosedIn A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.ClosedIn (A ++ [n]) → (τ.openLft A.length βs).ClosedIn A)
    (motive_2 := fun τs => ∀ (A : List Nat), Values.ClosedIn (A ++ [n]) τs →
      Values.ClosedIn A (τs.map (Value.openLft A.length βs)))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft, Value.ClosedIn]
  case tuple =>
    intro τs ih A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ih A h.2⟩
  case box | bot =>
    intros
    rename_i ih A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, LftVar.LC_openLft hβ h.2.2.1,
      ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.LC_openLft hβ h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    refine ⟨fun a ha => ?_, ih A h.2⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    exact LftVar.LC_openLft hβ (h.1 a₀ ha₀)
  case cons =>
    intro T m τs υs ih ihυ A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ⟨ih A h.1, ihυ A h.2⟩
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    refine ⟨fun c hc => ?_, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
    simp only [LftVarConstraint.openLft, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).1,
      LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Value.openLft, Value.ClosedIn] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩

/-- Opening the body of a function pointer closes it. -/
theorem Value.LC_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {τ : Value} (h : τ.ClosedIn [n]) : (τ.openBody βs).ClosedIn [] :=
  Value.LC_openLft hβ τ [] h

/-! ### A lifetime-insensitive size

Recursing into an opened function-pointer body leaves the structural order:
`τ.openBody βs` is not a subterm of `.fnPtr n C τs τ`. `Value.nodes` counts
nodes and ignores lifetimes, so it is invariant under opening
(`Value.nodes_openLft`) and decreases into every component. -/

mutual
/-- The number of nodes of a value, ignoring lifetimes and constraints. -/
def Value.nodes : Value → Nat
  | .lit _ => 1
  | .var _ => 1
  | .tuple τs => Values.nodes τs + 1
  | .mutBorrow _ p c => p.nodes + c.nodes + 1
  | .shrBorrow _ τ => τ.nodes + 1
  | .mutLoan _ τ => τ.nodes + 1
  | .shrLoan _ τ => τ.nodes + 1
  | .resBorrow _ p _ f => p.nodes + f.nodes + 1
  | .resLoan _ p c _ f => p.nodes + c.nodes + f.nodes + 1
  | .box τ => τ.nodes + 1
  | .adt _ _ τs => Values.nodes τs + 1
  | .cons _ _ τs υs => Values.nodes τs + Values.nodes υs + 1
  | .bot τ => τ.nodes + 1
  | .fnPtr _ _ τs τ => Values.nodes τs + τ.nodes + 1
  | .symbolic _ _ => 1
  | .ifThenElse _ a b => a.nodes + b.nodes + 1

/-- `Value.nodes`, summed over a list. -/
def Values.nodes : List Value → Nat
  | [] => 0
  | τ :: τs => τ.nodes + Values.nodes τs
end

/-- An element of a list has at most as many nodes as the whole list. -/
theorem Values.nodes_getElem_le :
    ∀ (τs : List Value) (i : Nat) (hi : i < τs.length), τs[i].nodes ≤ Values.nodes τs
  | _ :: _, 0, _ => by
      simp only [List.getElem_cons_zero, Values.nodes]
      omega
  | _ :: τs, i + 1, hi => by
      simp only [List.getElem_cons_succ, Values.nodes]
      have := Values.nodes_getElem_le τs i (by simpa using hi)
      omega

/-- Opening does not change the number of nodes. -/
theorem Value.nodes_openLft (βs : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k βs).nodes = τ.nodes := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k, (τ.openLft k βs).nodes = τ.nodes)
    (motive_2 := fun τs => ∀ k, Values.nodes (τs.map (Value.openLft k βs)) = Values.nodes τs)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft, Value.nodes]
  case tuple =>
    intro τs ih k
    simp only [Value.openLft, Value.nodes, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Value.openLft, Value.nodes, ihp, ihq]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    rename_i ih k
    simp only [Value.openLft, Value.nodes, ih]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Value.openLft, Value.nodes, ihp, ihf]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [Value.openLft, Value.nodes, ihp, ihq, ihf]
  case adt =>
    intro T αs τs ih k
    simp only [Value.openLft, Value.nodes, ih]
  case cons =>
    intro T n τs υs ih ihυ k
    simp only [Value.openLft, Value.nodes, ih, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [Value.openLft, Value.nodes, ihs, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [Value.openLft, Value.nodes, ih₀, ih₁]
  case nil => intro k; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, Values.nodes, ih, ihs]

@[simp] theorem Value.nodes_openBody (βs : List (Option Lifetime)) (τ : Value) :
    (τ.openBody βs).nodes = τ.nodes :=
  Value.nodes_openLft βs τ 0

end BorrowCheck.BC

end
