module

public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.BC.Proofs.ExtAddLive
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept

/-!
# Pinned relations with aliases

A pinned relation `pin(𝒟, Δ, Γ, Α, m, τ_a, τ_b)` (`doc/Proofs/llbca.typ`, § Basic) takes its
steps in `Γ' = (Γ ∪ {f⃗}) ∪ {f_i ≤ κ_i, κ_i ≤ f_i | i}` for some aliases `f_i`, not in `Γ`,
`τ_a` and `τ_b`, of live lifetimes `κ_i`, chosen once for the whole chain (`Pin.aliasCtx`).
This file describes the alias context when the aliased lifetimes are live
(`Pin.aliasLft_live`, `Pin.mem_aliasLft_constraints`), carries a pinned relation to a one-way
weakening of `Γ` (`Pin.aliasLft_le_prune`), renames the aliases of a pinned relation
(`Pin.Steps.rename`), lifts a step into an alias context (`Pin.lift_step`), and concatenates
pinned relations (`Pin.trans`, `Pin.snoc`, `Pin.cons`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

open BorrowCheck.BC (LftLe LftDead LftLive)

/-! ### The alias context -/

/-- The stored alias constraints `{⟨f_i, κ_i⟩, ⟨κ_i, f_i⟩ | i}`. -/
def Pin.AliasPair (fs κs : List Lifetime) (c : BC.LftConstraint) : Prop :=
  ∃ p ∈ fs.zip κs, c = ⟨p.1, p.2⟩ ∨ c = ⟨p.2, p.1⟩

theorem Pin.mem_aliasCs {fs κs : List Lifetime} {c : BC.LftOptConstraint} :
    c ∈ Pin.aliasCs fs κs ↔ ∃ p ∈ fs.zip κs,
      c = ⟨some p.1, some p.2⟩ ∨ c = ⟨some p.2, some p.1⟩ := by
  simp only [Pin.aliasCs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

/-- Extending with no new lifetime and no constraint kills nothing. -/
theorem Pin.extend_nil_components (Γ₀ : BC.LftCtx) (fs : List Lifetime) :
    (Γ₀.extend fs []).live = Γ₀.live ∪ fs.toFinset ∧ (Γ₀.extend fs []).frozen = Γ₀.frozen ∧
      (Γ₀.extend fs []).constraints = Γ₀.constraints := by
  refine ⟨?_, ?_, ?_⟩
  · simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  · simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  · simp [BC.LftCtx.extend, BC.LftCtx.killSet]

/-- Extending with constraints between live lifetimes kills nothing. -/
theorem Pin.extendC_components (Γ₁ : BC.LftCtx) (C : List BC.LftOptConstraint)
    (hC : ∀ c ∈ C, ∃ u v, c.shorter = some u ∧ c.longer = some v ∧ u ∈ Γ₁.live ∧
      v ∈ Γ₁.live) :
    (Γ₁.extend [] C).live = Γ₁.live ∧ (Γ₁.extend [] C).frozen = Γ₁.frozen ∧
      ∀ c : BC.LftConstraint, c ∈ (Γ₁.extend [] C).constraints ↔
        c ∈ Γ₁.constraints ∨ ∃ c' ∈ C, c'.shorter = some c.shorter ∧ c'.longer = some c.longer := by
  have hK : Γ₁.extendKilled [] C = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    obtain ⟨_, c, hc, hs, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨u, v, hu, hv, -, hvl⟩ := hC c hc
    rw [hv] at hd
    cases hd with
    | mem hn =>
      exact hn (BC.LftCtx.mem_extendPre_live.mpr (Or.inl hvl))
  have hE : Γ₁.extend [] C = Γ₁.extendPre [] C := by
    rw [BC.LftCtx.extend_eq_killSet, hK]
    ext x
    · simp [BC.LftCtx.killSet]
    · simp [BC.LftCtx.killSet]
    · simp [BC.LftCtx.killSet]
  rw [hE]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp [BC.LftCtx.mem_extendPre_live]
  · rfl
  · rintro ⟨u, v⟩
    constructor
    · intro h
      rcases BC.LftCtx.mem_extendPre_constraints h with h | ⟨⟨c, hc, hs, hl⟩, -⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, hc, hs, hl⟩
    · rintro (h | ⟨c, hc, hs, hl⟩)
      · simp only [BC.LftCtx.extendPre, Finset.mem_union]
        exact Or.inl h
      · obtain ⟨u', v', hu', hv', hul, hvl⟩ := hC c hc
        rw [hs] at hu'
        rw [hl] at hv'
        cases hu'
        cases hv'
        exact BC.LftCtx.mem_extendPre_constraints_of hc hs hl
          (BC.LftCtx.mem_extendPre_live.mpr (Or.inl hul))
          (BC.LftCtx.mem_extendPre_live.mpr (Or.inl hvl))

/-- The alias constraints are between live lifetimes of `Γ₀ ∪ {f⃗}`. -/
theorem Pin.aliasCs_live {Γ₀ : BC.LftCtx} {fs κs : List Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live) :
    ∀ c ∈ Pin.aliasCs fs κs, ∃ u v, c.shorter = some u ∧ c.longer = some v ∧
      u ∈ (Γ₀.extend fs []).live ∧ v ∈ (Γ₀.extend fs []).live := by
  intro c hc
  obtain ⟨p, hp, hc⟩ := Pin.mem_aliasCs.mp hc
  have hf : p.1 ∈ (Γ₀.extend fs []).live := by
    rw [(Pin.extend_nil_components Γ₀ fs).1]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.of_mem_zip hp).1)
  have hk : p.2 ∈ (Γ₀.extend fs []).live := by
    rw [(Pin.extend_nil_components Γ₀ fs).1]
    exact Finset.mem_union_left _ (hκ _ (List.of_mem_zip hp).2)
  rcases hc with rfl | rfl
  · exact ⟨p.1, p.2, rfl, rfl, hf, hk⟩
  · exact ⟨p.2, p.1, rfl, rfl, hk, hf⟩

/-- The live lifetimes of the alias context, for live aliased lifetimes. -/
theorem Pin.aliasLft_live {Γ₀ : BC.LftCtx} {fs κs : List Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live) :
    (Pin.aliasLft Γ₀ fs κs).live = Γ₀.live ∪ fs.toFinset := by
  rw [Pin.aliasLft, (Pin.extendC_components _ _ (Pin.aliasCs_live hκ)).1,
    (Pin.extend_nil_components Γ₀ fs).1]

/-- The stored constraints of the alias context, for live aliased lifetimes. -/
theorem Pin.mem_aliasLft_constraints {Γ₀ : BC.LftCtx} {fs κs : List Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live) {c : BC.LftConstraint} :
    c ∈ (Pin.aliasLft Γ₀ fs κs).constraints ↔ c ∈ Γ₀.constraints ∨ Pin.AliasPair fs κs c := by
  obtain ⟨u, v⟩ := c
  rw [Pin.aliasLft, (Pin.extendC_components _ _ (Pin.aliasCs_live hκ)).2.2,
    (Pin.extend_nil_components Γ₀ fs).2.2]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c', hc', hs, hl⟩
    obtain ⟨p, hp, hc'⟩ := Pin.mem_aliasCs.mp hc'
    refine ⟨p, hp, ?_⟩
    rcases hc' with rfl | rfl
    · simp only [Option.some.injEq] at hs hl
      subst hs
      subst hl
      exact Or.inl rfl
    · simp only [Option.some.injEq] at hs hl
      subst hs
      subst hl
      exact Or.inr rfl
  · rintro ⟨p, hp, he | he⟩
    · simp only [BC.LftConstraint.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨some p.1, some p.2⟩, Pin.mem_aliasCs.mpr ⟨p, hp, Or.inl rfl⟩, rfl, rfl⟩
    · simp only [BC.LftConstraint.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨some p.2, some p.1⟩, Pin.mem_aliasCs.mpr ⟨p, hp, Or.inr rfl⟩, rfl, rfl⟩

/-- The frozen lifetimes of the alias context, for live aliased lifetimes. -/
theorem Pin.aliasLft_frozen {Γ₀ : BC.LftCtx} {fs κs : List Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live) : (Pin.aliasLft Γ₀ fs κs).frozen = Γ₀.frozen := by
  rw [Pin.aliasLft, (Pin.extendC_components _ _ (Pin.aliasCs_live hκ)).2.1,
    (Pin.extend_nil_components Γ₀ fs).2.1]

/-- Adding a live lifetime other than an alias commutes with the alias context. -/
theorem Pin.aliasLft_addLive {Γ₀ : BC.LftCtx} {fs κs : List Lifetime} {α : Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live) :
    (Pin.aliasLft Γ₀ fs κs).addLive α = Pin.aliasLft (Γ₀.addLive α) fs κs := by
  have hκ' : ∀ κ ∈ κs, κ ∈ (Γ₀.addLive α).live :=
    fun κ h => Finset.mem_insert_of_mem (hκ κ h)
  ext x
  · change x ∈ insert α (Pin.aliasLft Γ₀ fs κs).live ↔ _
    rw [Pin.aliasLft_live hκ, Pin.aliasLft_live hκ']
    simp only [BC.LftCtx.addLive, Finset.mem_insert, Finset.mem_union]
    tauto
  · change x ∈ (Pin.aliasLft Γ₀ fs κs).frozen ↔ _
    rw [Pin.aliasLft_frozen hκ, Pin.aliasLft_frozen hκ']
    rfl
  · change x ∈ (Pin.aliasLft Γ₀ fs κs).constraints ↔ _
    rw [Pin.mem_aliasLft_constraints hκ, Pin.mem_aliasLft_constraints hκ']
    rfl

/-- A lifetime fresh for a context and other than the aliases is fresh for the alias
    context. -/
theorem Pin.aliasLft_fresh {Γ₀ : BC.LftCtx} {fs κs : List Lifetime} {α : Lifetime}
    (hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live) (hfs : α ∉ fs) (hfresh : Γ₀.fresh α) :
    (Pin.aliasLft Γ₀ fs κs).fresh α := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Pin.aliasLft_live hκ, Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hfresh.1, hfs⟩
  · rw [Pin.aliasLft_frozen hκ]
    exact hfresh.2.1
  · intro c hc
    rcases (Pin.mem_aliasLft_constraints hκ).mp hc with hc | ⟨p, hp, rfl | rfl⟩
    · exact hfresh.2.2 c hc
    · refine ⟨fun he => hfs (he ▸ (List.of_mem_zip hp).1), fun he => hfresh.1 ?_⟩
      exact he ▸ hκ _ (List.of_mem_zip hp).2
    · refine ⟨fun he => hfresh.1 ?_, fun he => hfs (he ▸ (List.of_mem_zip hp).1)⟩
      exact he ▸ hκ _ (List.of_mem_zip hp).2

/-- `Γ₀ ∪ {f⃗}` weakens to the alias context. -/
theorem Pin.extend_le_aliasLft (Γ₀ : BC.LftCtx) (fs κs : List Lifetime) :
    BC.Ctx.Le (Γ₀.extend fs []) (Pin.aliasLft Γ₀ fs κs) := by
  have h := BC.LftCtx.extend_ctxLe_of_satisfies (Γ₀.extend fs []) [] (C₁ := [])
    (C₂ := Pin.aliasCs fs κs) (fun _ hc => absurd hc List.not_mem_nil)
  rwa [Pin.extend_nil_nil] at h

/-! ### Weakening the context of a pinned relation -/

theorem Pin.zip_map_fst_snd : ∀ P : List (Lifetime × Lifetime),
    (P.map Prod.fst).zip (P.map Prod.snd) = P
  | [] => rfl
  | p :: P => by
    simp only [List.map_cons, List.zip_cons_cons, Pin.zip_map_fst_snd P]

/-- With pairwise distinct aliases, an alias determines its pair. -/
theorem Pin.eq_of_mem_zip_fst : ∀ {fs κs : List Lifetime} (_ : fs.Nodup)
    {p q : Lifetime × Lifetime} (_ : q ∈ fs.zip κs) (_ : p ∈ fs.zip κs), q.1 = p.1 → q = p
  | [], _, _, _, _, hq, _, _ => by simp at hq
  | _ :: _, [], _, _, _, hq, _, _ => by simp at hq
  | f :: fs, κ :: κs, hnd, p, q, hq, hp, he => by
    rw [List.zip_cons_cons, List.mem_cons] at hq hp
    have hf : f ∉ fs := (List.nodup_cons.mp hnd).1
    rcases hq with rfl | hq
    · rcases hp with rfl | hp
      · rfl
      · have h1 := (List.of_mem_zip hp).1
        rw [← he] at h1
        exact absurd h1 hf
    · rcases hp with rfl | hp
      · have h1 := (List.of_mem_zip hq).1
        rw [he] at h1
        exact absurd h1 hf
      · exact Pin.eq_of_mem_zip_fst (List.nodup_cons.mp hnd).2 hq hp he

/-- The aliases of `fs`/`κs` whose aliased lifetime is live in `Γ₀'`. -/
noncomputable def Pin.prune (Γ₀' : BC.LftCtx) (fs κs : List Lifetime) :
    List (Lifetime × Lifetime) :=
  (fs.zip κs).filter (fun p => decide (p.2 ∈ Γ₀'.live))

/-- **The alias context of a one-way weakening, keeping the aliases of the lifetimes that
    stay live**, weakens the alias context, for pairwise distinct aliases. -/
theorem Pin.aliasLft_le_prune {Γ₀ Γ₀' : BC.LftCtx} (hle : BC.Ctx.Le Γ₀ Γ₀')
    {fs κs : List Lifetime} (hfs : ∀ f ∈ fs, f ∉ Γ₀.lifetimes) (hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live)
    (hnd : fs.Nodup) :
    BC.Ctx.Le (Pin.aliasLft Γ₀ fs κs)
      (Pin.aliasLft Γ₀' ((Pin.prune Γ₀' fs κs).map Prod.fst)
        ((Pin.prune Γ₀' fs κs).map Prod.snd)) := by
  set P := Pin.prune Γ₀' fs κs with hP
  have hzip : (P.map Prod.fst).zip (P.map Prod.snd) = P := Pin.zip_map_fst_snd P
  have hκ' : ∀ κ ∈ P.map Prod.snd, κ ∈ Γ₀'.live := by
    intro κ hκm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hκm
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  have hP_sub : ∀ p ∈ P, p ∈ fs.zip κs := fun p hp => (List.mem_filter.mp hp).1
  have hlive' := Pin.aliasLft_live (fs := P.map Prod.fst) hκ'
  have hlive := Pin.aliasLft_live (fs := fs) hκ
  have hΓlive : ∀ x ∈ Γ₀'.live, x ∈ Γ₀.live := fun x hx => hle.live_of hx
  have hfresh : ∀ f ∈ fs, f ∉ Γ₀.live := fun f hf hl =>
    hfs f hf (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
  -- a lifetime that is live in neither `Γ₀'` nor the kept aliases is dead in the target
  have hdead : ∀ x, x ∉ Γ₀'.live → x ∉ P.map Prod.fst →
      LftDead (Pin.aliasLft Γ₀' (P.map Prod.fst) (P.map Prod.snd)) (some x) := by
    intro x hx hxP
    refine .mem fun hl => ?_
    change x ∈ (Pin.aliasLft Γ₀' (P.map Prod.fst) (P.map Prod.snd)).live at hl
    rw [hlive', Finset.mem_union, List.mem_toFinset] at hl
    rcases hl with hl | hl
    · exact hx hl
    · exact hxP hl
  refine ⟨?_, ?_⟩
  · intro c hc
    rcases (Pin.mem_aliasLft_constraints hκ).mp hc with hc | ⟨p, hp, hcp⟩
    · -- a constraint of `Γ₀`
      have hc' := hle.1 c hc
      have hsub : Γ₀'.constraints ⊆
          (Pin.aliasLft Γ₀' (P.map Prod.fst) (P.map Prod.snd)).constraints :=
        fun c hc => (Pin.mem_aliasLft_constraints hκ').mpr (Or.inl hc)
      rcases BC.LftLe.dead_or_of_constraints_subset hsub hc' with hd | hok
      · refine .deadLe (hdead _ (hd.not_live) fun hm => ?_)
        obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
        exact hfresh _ (List.of_mem_zip (hP_sub p hp)).1 (hpe ▸ (Γ₀.liveValid c hc).1)
      · exact hok
    · -- an alias constraint
      have hpf := (List.of_mem_zip hp).1
      have hpk := (List.of_mem_zip hp).2
      by_cases hk : p.2 ∈ Γ₀'.live
      · have hpP : p ∈ P := List.mem_filter.mpr ⟨hp, decide_eq_true hk⟩
        refine .assum ((Pin.mem_aliasLft_constraints hκ').mpr (Or.inr ⟨p, ?_, hcp⟩))
        rw [hzip]
        exact hpP
      · -- the aliased lifetime dies: so does its (only) alias
        have hfd : LftDead (Pin.aliasLft Γ₀' (P.map Prod.fst) (P.map Prod.snd)) (some p.1) := by
          refine hdead _ (fun hl => hfresh _ hpf (hΓlive _ hl)) fun hm => ?_
          obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
          have hq' := hP_sub q hq
          have hqk : q.2 ∈ Γ₀'.live := of_decide_eq_true (List.mem_filter.mp hq).2
          have heq : q = p := Pin.eq_of_mem_zip_fst hnd hq' hp hqp
          exact hk (heq ▸ hqk)
        have hkd : LftDead (Pin.aliasLft Γ₀' (P.map Prod.fst) (P.map Prod.snd)) (some p.2) := by
          refine hdead _ hk fun hm => ?_
          obtain ⟨q, hq, hqp⟩ := List.mem_map.mp hm
          exact hfresh _ (List.of_mem_zip (hP_sub q hq)).1 (hqp ▸ hκ _ hpk)
        rcases hcp with rfl | rfl
        · exact .deadLe hfd
        · exact .deadLe hkd
  · intro x hx
    refine hdead x (fun hl => hx ?_) fun hm => hx ?_
    · change x ∈ (Pin.aliasLft Γ₀ fs κs).live
      rw [hlive]
      exact Finset.mem_union_left _ (hΓlive _ hl)
    · change x ∈ (Pin.aliasLft Γ₀ fs κs).live
      rw [hlive]
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.of_mem_zip (hP_sub p hp)).1)

/-- A `shared-strict` step binding `X` carried to a weakening of its lifetime context. -/
theorem Pin.step_mono_sharedStrict {Δ : TyVarCtx} (hD : D.WellFormed) {Θ Θ' : BC.LftCtx}
    (hle : BC.Ctx.Le Θ Θ') {X : Finset Lifetime} {Α : BC.LftSet} {a b : BC.Value}
    (hwa : BC.Value.WellFormed D Δ.toBC a) (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ Α .sharedStrict a b) :
    BC.ExtSubtype D Δ.toBC ⟨Θ', X, ∅⟩ Α .sharedStrict a b :=
  BC.ExtSubtype.mono_gen.1 h hD hwa hwb ⟨Θ', X, ∅⟩ Α .sharedStrict
    ⟨hle, subset_rfl, subset_rfl, subset_rfl, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
    (Or.inl BC.ExtSubtypeMode.isShared_sharedStrict) (fun _ hβ => Or.inl hβ) (.refl _)
    (fun _ hm => by cases hm)

/-- The steps of a pinned relation in `shared-strict` over `ext(Γ₀)` carried to the alias
    context of another context `Γ₀'` that weakens theirs, for a well-formed target. -/
theorem Pin.steps_mono_sharedStrict {Δ : TyVarCtx} (hD : D.WellFormed) {Γ₀ Γ₀' : BC.LftCtx}
    {fs κs fs' κs' : List Lifetime}
    (hle : BC.Ctx.Le (Pin.aliasLft Γ₀ fs κs) (Pin.aliasLft Γ₀' fs' κs')) {Α : BC.LftSet}
    {a b : BC.Value} (hw : BC.Value.WellFormed D Δ.toBC b)
    (h : Relation.ReflTransGen (Pin.Step D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) Α
      .sharedStrict) a b) :
    Relation.ReflTransGen (Pin.Step D Δ (.ext Γ₀') (Pin.aliasCtx (.ext Γ₀') fs' κs') Α
      .sharedStrict) a b := by
  have H : BC.Value.WellFormed D Δ.toBC a ∧ Relation.ReflTransGen (Pin.Step D Δ (.ext Γ₀')
      (Pin.aliasCtx (.ext Γ₀') fs' κs') Α .sharedStrict) a b := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨hw, .refl⟩
    | @head x y hstep _ ih =>
      obtain ⟨X, m', hm, hab⟩ := hstep
      obtain rfl := hm.eq_sharedStrict
      rw [Pin.ext_ctx] at hab
      have hwa := hab.wf_bwd hD ih.1
      have hstep := Pin.step_mono_sharedStrict hD hle hwa ih.1 hab
      have hs' : Pin.Step D Δ (.ext Γ₀') (Pin.aliasCtx (.ext Γ₀') fs' κs') Α .sharedStrict x y :=
        ⟨X, .sharedStrict, Or.inl rfl, by rw [Pin.ext_ctx]; exact hstep⟩
      exact ⟨hwa, Relation.ReflTransGen.head hs' ih.2⟩
  exact H.2

/-- A live lifetime of a context is one of its lifetimes. -/
theorem Pin.live_lifetimes (Γ₀ : BC.LftCtx) {x : Lifetime} (hx : x ∈ Γ₀.live) :
    x ∈ Γ₀.lifetimes := by
  simp only [BC.LftCtx.lifetimes, Finset.mem_union]
  exact Or.inl (Or.inl hx)

/-! ### Renaming the aliases -/

/-- Below a dead lifetime, only dead lifetimes. -/
theorem Pin.dead_of_le_dead {Θ : BC.LftCtx} {a b : Option Lifetime} (h : LftLe Θ a b)
    (hb : LftDead Θ b) : LftDead Θ a := by
  induction h with
  | refl he => exact he ▸ hb
  | assum hc =>
    cases hb with
    | mem hn => exact absurd (Θ.liveValid _ hc).2 hn
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ hb)
  | deadLe hd => exact hd

/-- A pinned step mode renamed along a permutation fixing the live lifetimes is a pinned step
    mode: a moved lifetime is dead, and so is every lifetime below it. -/
theorem Pin.StepMode.substLifetimes (ρ : Equiv.Perm Lifetime) {Γ : BC.ExtLftCtx}
    (hΓ : ∀ x ∈ Γ.ctx.live, ρ x = x) {m m' : BC.ExtSubtypeMode} (h : Pin.StepMode Γ m m') :
    Pin.StepMode Γ m (m'.substLifetimes ρ) := by
  have hdead : ∀ o : Option Lifetime, o.map ρ ≠ o → LftDead Γ.ctx o := by
    intro o ho
    rcases o with _ | x
    · exact absurd rfl ho
    · exact .mem fun hl => ho (by simp only [Option.map_some, hΓ x hl])
  rcases h with rfl | ⟨r, μ, rfl, rfl, hrμ⟩
  · cases m' with
    | regular => exact Or.inl rfl
    | fnptr => exact Or.inl rfl
    | sharedStrict => exact Or.inl rfl
    | sharedExists r =>
      by_cases hr : r.map ρ = r
      · left
        simp only [BC.ExtSubtypeMode.substLifetimes, hr]
      · exact Or.inr ⟨r, r.map ρ, rfl, rfl, .deadLe (hdead r hr)⟩
  · by_cases hμ : μ.map ρ = μ
    · exact Or.inr ⟨r, μ, rfl, by simp only [BC.ExtSubtypeMode.substLifetimes, hμ], hrμ⟩
    · exact Or.inr ⟨r, μ.map ρ, rfl, rfl,
        .deadLe (Pin.dead_of_le_dead hrμ (hdead μ hμ))⟩

theorem Pin.aliasCs_substLifetimes (ρ : Equiv.Perm Lifetime) :
    ∀ {fs κs : List Lifetime}, (∀ κ ∈ κs, ρ κ = κ) →
      BC.LftOptConstraint.substLifetimes ρ (Pin.aliasCs fs κs) = Pin.aliasCs (fs.map ρ) κs
  | [], _, _ => by simp [Pin.aliasCs, BC.LftOptConstraint.substLifetimes]
  | _ :: _, [], _ => by simp [Pin.aliasCs, BC.LftOptConstraint.substLifetimes]
  | f :: fs, κ :: κs, hκ => by
    have ih := Pin.aliasCs_substLifetimes ρ (fs := fs) (κs := κs)
      (fun κ' h => hκ κ' (List.mem_cons_of_mem _ h))
    simp only [Pin.aliasCs, BC.LftOptConstraint.substLifetimes] at ih ⊢
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, Option.map_some, hκ κ List.mem_cons_self, ih]

theorem Pin.aliasCs_substLifetimes_gen (ρ : Equiv.Perm Lifetime) :
    ∀ (fs κs : List Lifetime),
      BC.LftOptConstraint.substLifetimes ρ (Pin.aliasCs fs κs) =
        Pin.aliasCs (fs.map ρ) (κs.map ρ)
  | [], _ => by simp [Pin.aliasCs, BC.LftOptConstraint.substLifetimes]
  | _ :: _, [] => by simp [Pin.aliasCs, BC.LftOptConstraint.substLifetimes]
  | f :: fs, κ :: κs => by
    have ih := Pin.aliasCs_substLifetimes_gen ρ fs κs
    simp only [Pin.aliasCs, BC.LftOptConstraint.substLifetimes] at ih ⊢
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, Option.map_some, ih]

/-- **Renaming the alias context** along a permutation renames the context, the aliases and
    the aliased lifetimes. -/
theorem Pin.aliasLft_substLifetimes_gen (ρ : Equiv.Perm Lifetime) (Γ₀ : BC.LftCtx)
    (fs κs : List Lifetime) :
    (Pin.aliasLft Γ₀ fs κs).substLifetimes ρ =
      Pin.aliasLft (Γ₀.substLifetimes ρ) (fs.map ρ) (κs.map ρ) := by
  rw [Pin.aliasLft, BC.LftCtx.extend_substLifetimes, BC.LftCtx.extend_substLifetimes,
    Pin.aliasCs_substLifetimes_gen ρ]
  simp [BC.LftOptConstraint.substLifetimes, Pin.aliasLft]

/-- Renaming the alias context along a permutation fixing the context and the aliased
    lifetimes renames its aliases. -/
theorem Pin.aliasLft_substLifetimes (ρ : Equiv.Perm Lifetime) {Γ₀ : BC.LftCtx}
    {fs κs : List Lifetime} (hΓ : ∀ x ∈ Γ₀.lifetimes, ρ x = x) (hκ : ∀ κ ∈ κs, ρ κ = κ) :
    (Pin.aliasLft Γ₀ fs κs).substLifetimes ρ = Pin.aliasLft Γ₀ (fs.map ρ) κs := by
  rw [Pin.aliasLft, BC.LftCtx.extend_substLifetimes, BC.LftCtx.extend_substLifetimes,
    BC.LftCtx.substLifetimes_eq_self ρ hΓ, Pin.aliasCs_substLifetimes ρ hκ]
  simp [BC.LftOptConstraint.substLifetimes, Pin.aliasLft]

/-- Renaming a step binding `X` in `⟨Θ, X, ∅⟩`. -/
theorem Pin.ext_step_rename (ρ : Equiv.Perm Lifetime) {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {X : Finset Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hΑ : ∀ x ∈ Α.lifetimes, ρ x = x)
    (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ Α m a b) :
    BC.ExtSubtype D Δ.toBC ⟨Θ.substLifetimes ρ, X.image ρ, ∅⟩ Α (m.substLifetimes ρ)
      (a.substLifetimes ρ) (b.substLifetimes ρ) := by
  have h' := (BC.ExtSubtype.substLifetimes (ρ := ρ) (D := D) (Δ := Δ.toBC)).1 h
  rw [BC.LftSet.image_eq_self hΑ] at h'
  simpa [BC.ExtLftCtx.substLifetimes] using h'

/-- A mode condition closed under the renamings fixing the live lifetimes of `Γ₀`. -/
def Pin.ModeStable (Γ₀ : BC.LftCtx) (M : BC.ExtSubtypeMode → Prop) : Prop :=
  ∀ ρ : Equiv.Perm Lifetime, (∀ x ∈ Γ₀.live, ρ x = x) → ∀ m', M m' → M (m'.substLifetimes ρ)

theorem Pin.StepMode.stable (Γ₀ : BC.LftCtx) (m : BC.ExtSubtypeMode) :
    Pin.ModeStable Γ₀ (Pin.StepMode (.ext Γ₀) m) :=
  fun ρ hρ _ hm => hm.substLifetimes ρ hρ

/-- **Renaming a step** over `ext(Γ₀)` along a permutation fixing the context, the aliased
    lifetimes and the enclosing set: the aliases and the endpoints are renamed. -/
theorem Pin.StepM.rename (ρ : Equiv.Perm Lifetime) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {M : BC.ExtSubtypeMode → Prop} (hM : Pin.ModeStable Γ₀ M)
    {fs κs : List Lifetime} {a b : BC.Value}
    (hΓ : ∀ x ∈ Γ₀.lifetimes, ρ x = x) (hκ : ∀ κ ∈ κs, ρ κ = κ)
    (hΑ : ∀ x ∈ Α.lifetimes, ρ x = x)
    (h : Pin.StepM D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) Α M a b) :
    Pin.StepM D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) (fs.map ρ) κs) Α M
      (a.substLifetimes ρ) (b.substLifetimes ρ) := by
  obtain ⟨X, m', hm, hab⟩ := h
  rw [Pin.ext_ctx] at hab
  have h' := Pin.ext_step_rename ρ hΑ hab
  rw [Pin.aliasLft_substLifetimes ρ hΓ hκ] at h'
  exact ⟨X.image ρ, m'.substLifetimes ρ,
    hM ρ (fun x hx => hΓ x (Pin.live_lifetimes Γ₀ hx)) m' hm, by rw [Pin.ext_ctx]; exact h'⟩

/-- `Pin.StepM.rename` along a chain. -/
theorem Pin.StepsM.rename (ρ : Equiv.Perm Lifetime) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {M : BC.ExtSubtypeMode → Prop} (hM : Pin.ModeStable Γ₀ M)
    {fs κs : List Lifetime} {a b : BC.Value}
    (hΓ : ∀ x ∈ Γ₀.lifetimes, ρ x = x) (hκ : ∀ κ ∈ κs, ρ κ = κ)
    (hΑ : ∀ x ∈ Α.lifetimes, ρ x = x)
    (h : Relation.ReflTransGen (Pin.StepM D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) Α M)
      a b) :
    Relation.ReflTransGen (Pin.StepM D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) (fs.map ρ) κs) Α M)
      (a.substLifetimes ρ) (b.substLifetimes ρ) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (Pin.StepM.rename ρ hM hΓ hκ hΑ hs)

/-- **Renaming the aliases of an alias chain** over `ext(Γ₀)` with no enclosing set away
    from a finite set `S`. -/
theorem Pin.AliasRel.rename_away {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {M : BC.ExtSubtypeMode → Prop} (hM : Pin.ModeStable Γ₀ M) {a b : BC.Value}
    (h : Pin.AliasRel D Δ (.ext Γ₀) ∅ M a b) (S : Finset Lifetime) :
    ∃ fs κs, Pin.Aliases (.ext Γ₀) fs κs a b ∧ (∀ f ∈ fs, f ∉ S) ∧
      Relation.ReflTransGen (Pin.StepM D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) ∅ M)
        a b := by
  obtain ⟨fs, κs, hA, hc⟩ := h
  have hfs : ∀ f ∈ fs, f ∉ Γ₀.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rwa [BC.ExtLftCtx.lifetimes_ext] at this
  obtain ⟨ρ, hfix, hmove⟩ := BC.exists_swap_away fs.toFinset
    (Γ₀.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes ∪ κs.toFinset) S (by
      intro f hf hm
      rw [List.mem_toFinset] at hf
      simp only [Finset.mem_union, List.mem_toFinset] at hm
      rcases hm with hm | hm
      · exact hfs f hf (by simpa only [Finset.mem_union] using hm)
      · exact hfs f hf (Finset.mem_union_left _ (Finset.mem_union_left _
          (Pin.live_lifetimes Γ₀ (hA.2.2.2 f hm)))))
  have hfixΓ : ∀ x ∈ Γ₀.lifetimes, ρ x = x := fun x hx => hfix x (by simp [hx])
  have hfixκ : ∀ κ ∈ κs, ρ κ = κ := fun κ hκ => hfix κ (by simp [hκ])
  have hc' := Pin.StepsM.rename ρ hM hfixΓ hfixκ (by simp [BC.LftSet.lifetimes]) hc
  rw [BC.Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx])),
    BC.Value.substLifetimes_eq_self (fun x hx => hfix x (by simp [hx]))] at hc'
  refine ⟨fs.map ρ, κs, ⟨by rw [List.length_map]; exact hA.1, hA.2.1.map ρ.injective,
    fun f hf hm => ?_, hA.2.2.2⟩,
    fun f hf => ?_, hc'⟩
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    refine (hmove f₀ (List.mem_toFinset.mpr hf₀)).2 ?_
    rw [BC.ExtLftCtx.lifetimes_ext] at hm
    simp only [Finset.mem_union] at hm ⊢
    exact Or.inl hm
  · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    exact (hmove f₀ (List.mem_toFinset.mpr hf₀)).1

/-- **Renaming the aliases of a pinned relation** over `ext(Γ₀)` with no enclosing set away
    from a finite set `S`. -/
theorem Pin.rename_away {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (h : Pin D Δ (.ext Γ₀) ∅ m a b) (S : Finset Lifetime) :
    ∃ fs κs, Pin.Aliases (.ext Γ₀) fs κs a b ∧ (∀ f ∈ fs, f ∉ S) ∧
      Relation.ReflTransGen (Pin.Step D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) ∅ m) a b :=
  Pin.AliasRel.rename_away (Pin.StepMode.stable Γ₀ m) (Pin.iff.1 h) S

/-! ### Lifting a step into an alias context -/

/-- A step binding `X` carried to a weakening of its lifetime context, in a shared mode or
    binding nothing (the cone condition is then vacuous). -/
theorem Pin.step_mono {Δ : TyVarCtx} (hD : D.WellFormed) {Θ Θ' : BC.LftCtx}
    (hle : BC.Ctx.Le Θ Θ') {X : Finset Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (hcone : m.IsShared ∨ X = ∅)
    (hok : BC.ExtSubtypeMode.ModeOk ⟨Θ', X, ∅⟩ m)
    (hwa : BC.Value.WellFormed D Δ.toBC a) (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ Α m a b) :
    BC.ExtSubtype D Δ.toBC ⟨Θ', X, ∅⟩ Α m a b := by
  refine BC.ExtSubtype.mono_gen.1 h hD hwa hwb ⟨Θ', X, ∅⟩ Α m
    ⟨hle, subset_rfl, subset_rfl, subset_rfl, fun _ _ h => absurd h (Finset.notMem_empty _)⟩
    ?_ (fun _ hβ => Or.inl hβ) (.refl _) hok
  rcases hcone with hsh | hX
  · exact Or.inl hsh
  · subst hX
    exact Or.inr fun γ hγ => absurd hγ (Finset.notMem_empty _)

/-- Adding a fresh live lifetime to the lifetime context of a step binding `X`. -/
theorem Pin.step_addLive {Δ : TyVarCtx} {Θ Θ' : BC.LftCtx} {f : Lifetime}
    (hΘ' : Θ' = Θ.addLive f) (hfresh : Θ.fresh f) {X : Finset Lifetime} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (hX : f ∉ X)
    (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some f) (hΑ : ∀ β ∈ Α, β ≠ some f)
    (ha : f ∉ a.allLifetimes) (hb : f ∉ b.allLifetimes)
    (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ Α m a b) :
    BC.ExtSubtype D Δ.toBC ⟨Θ', X, ∅⟩ Α m a b :=
  BC.ExtSubtype.addLive_fresh (Γ := ⟨Θ, X, ∅⟩) hfresh hX (Finset.notMem_empty _) hΘ' rfl rfl
    hm hΑ ha hb h

/-- `Θ ∪ {f :: fs}` adds `f` to `Θ ∪ {fs}`. -/
theorem Pin.extend_cons_nil (Θ : BC.LftCtx) (f : Lifetime) (fs : List Lifetime) :
    Θ.extend (f :: fs) [] = (Θ.extend fs []).addLive f := by
  have h₁ := Pin.extend_nil_components Θ (f :: fs)
  have h₂ := Pin.extend_nil_components Θ fs
  ext x
  · rw [h₁.1]
    simp only [BC.LftCtx.addLive, h₂.1, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
      List.mem_cons]
    tauto
  · rw [h₁.2.1]
    simp only [BC.LftCtx.addLive, h₂.2.1]
  · rw [h₁.2.2]
    simp only [BC.LftCtx.addLive, h₂.2.2]

/-- `Θ ∪ {f :: fs}` is `Θ ∪ {fs}` when `f` is already among `fs`. -/
theorem Pin.extend_cons_nil_of_mem (Θ : BC.LftCtx) {f : Lifetime} {fs : List Lifetime}
    (hf : f ∈ fs) : Θ.extend (f :: fs) [] = Θ.extend fs [] := by
  have h₁ := Pin.extend_nil_components Θ (f :: fs)
  have h₂ := Pin.extend_nil_components Θ fs
  ext x
  · rw [h₁.1, h₂.1]
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inr hf
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · rw [h₁.2.1, h₂.2.1]
  · rw [h₁.2.2, h₂.2.2]

/-- Making the fresh lifetimes `fs` live in the lifetime context of a step. -/
theorem Pin.step_addLives {Δ : TyVarCtx} {Θ : BC.LftCtx} {X : Finset Lifetime}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} :
    ∀ (fs : List Lifetime), (∀ f ∈ fs, f ∉ Θ.lifetimes ∧ f ∉ X ∧ f ∉ a.allLifetimes ∧
      f ∉ b.allLifetimes ∧ (∀ ρ, m = .sharedExists ρ → ρ ≠ some f) ∧ ∀ β ∈ Α, β ≠ some f) →
    BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ Α m a b →
    BC.ExtSubtype D Δ.toBC ⟨Θ.extend fs [], X, ∅⟩ Α m a b
  | [], _, h => by rw [Pin.extend_nil_nil]; exact h
  | f :: fs, hfs, h => by
    have ih := Pin.step_addLives fs (fun f' hf' => hfs f' (List.mem_cons_of_mem _ hf')) h
    by_cases hf : f ∈ fs
    · rw [Pin.extend_cons_nil_of_mem Θ hf]
      exact ih
    · obtain ⟨hΘ, hX, ha, hb, hm, hΑ⟩ := hfs f List.mem_cons_self
      have hc := Pin.extend_nil_components Θ fs
      refine Pin.step_addLive (Pin.extend_cons_nil Θ f fs) ⟨?_, ?_, ?_⟩ hX hm hΑ ha hb ih
      · rw [hc.1, Finset.mem_union, List.mem_toFinset]
        rintro (h | h)
        · exact hΘ (Pin.live_lifetimes Θ h)
        · exact hf h
      · rw [hc.2.1]
        intro h
        exact hΘ (by simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inr h))
      · rw [hc.2.2]
        intro c hc'
        refine ⟨fun he => hΘ ?_, fun he => hΘ ?_⟩
        · simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
            Finset.mem_image]
          exact Or.inr (Or.inl ⟨c, hc', he⟩)
        · simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
            Finset.mem_image]
          exact Or.inr (Or.inr ⟨c, hc', he⟩)

/-- **Lifting a step into an alias context**: a step binding `X` in `⟨Θ, X, ∅⟩`, in a shared
    mode or binding nothing, holds in `⟨(Θ ∪ {f⃗}) ∪ {f_i ≤ κ_i, κ_i ≤ f_i}, X, ∅⟩` for
    aliases `f⃗` absent from the step, for a well-formed source: the aliases are made live
    (`ExtSubtype.addLive_fresh`), then the alias constraints are added (`mono_gen`). -/
theorem Pin.lift_ext {Δ : TyVarCtx} (hD : D.WellFormed) {Θ : BC.LftCtx} {X : Finset Lifetime}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (fs κs : List Lifetime)
    (hcone : m.IsShared ∨ X = ∅) (hok : BC.ExtSubtypeMode.ModeOk ⟨Θ, X, ∅⟩ m)
    (hwa : BC.Value.WellFormed D Δ.toBC a)
    (hfs : ∀ f ∈ fs, f ∉ Θ.lifetimes ∧ f ∉ X ∧ f ∉ a.allLifetimes ∧ f ∉ b.allLifetimes ∧
      (∀ ρ, m = .sharedExists ρ → ρ ≠ some f) ∧ ∀ β ∈ Α, β ≠ some f)
    (h : BC.ExtSubtype D Δ.toBC ⟨Θ, X, ∅⟩ Α m a b) :
    BC.ExtSubtype D Δ.toBC ⟨Pin.aliasLft Θ fs κs, X, ∅⟩ Α m a b :=
  Pin.step_mono hD (Pin.extend_le_aliasLft Θ fs κs) hcone (fun ρ hρ => hok ρ hρ) hwa
    (h.wf_fwd hD hwa) (Pin.step_addLives fs hfs h)

/-- The step context `ext(Γ₀)` binding nothing. -/
theorem Pin.ext_eq (Γ₀ : BC.LftCtx) : BC.ExtLftCtx.ext Γ₀ = ⟨Γ₀, ∅, ∅⟩ := rfl

/-- A mode with no lifetime outside `S` avoids every lifetime outside `S`. -/
theorem Pin.mode_avoid {m : BC.ExtSubtypeMode} {f : Lifetime} (hf : f ∉ m.lifetimes) :
    ∀ ρ, m = .sharedExists ρ → ρ ≠ some f := by
  rintro ρ rfl rfl
  exact hf (BC.ExtSubtypeMode.mem_lifetimes rfl)

/-! ### Concatenation -/

/-- **Appending a step binding nothing to an alias chain**: the aliases are first renamed
    away from the new target and the mode, then the step is lifted into the alias context
    (`Pin.lift_ext`). -/
theorem Pin.AliasRel.snoc (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {M : BC.ExtSubtypeMode → Prop} (hM : Pin.ModeStable Γ₀ M) {m : BC.ExtSubtypeMode}
    (hm : M m) {a b c : BC.Value} (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h : Pin.AliasRel D Δ (.ext Γ₀) ∅ M a b) (h' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m b c) :
    Pin.AliasRel D Δ (.ext Γ₀) ∅ M a c := by
  obtain ⟨fs, κs, hA, hS, hc⟩ := h.rename_away hM (c.allLifetimes ∪ m.lifetimes)
  have hfs : ∀ f ∈ fs, f ∉ Γ₀.lifetimes ∧ f ∉ a.allLifetimes ∧ f ∉ b.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at this
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hstep := Pin.lift_ext hD (Θ := Γ₀) (X := ∅) fs κs (Or.inr rfl)
    (fun _ _ x _ hx => by simp [BC.ExtLftCtx.forbidden] at hx) hwb (fun f hf => by
      have hSf := hS f hf
      simp only [Finset.mem_union, not_or] at hSf
      exact ⟨(hfs f hf).1, Finset.notMem_empty _, (hfs f hf).2.2, hSf.1,
        Pin.mode_avoid hSf.2, fun _ h => absurd h (Finset.notMem_empty _)⟩)
    (Pin.ext_eq Γ₀ ▸ h')
  refine ⟨fs, κs, ⟨hA.1, hA.2.1, fun f hf => ?_, hA.2.2.2⟩,
    hc.tail ⟨∅, m, hm, by rw [Pin.ext_ctx]; exact hstep⟩⟩
  have hSf := hS f hf
  simp only [BC.ExtLftCtx.lifetimes_ext, Finset.mem_union, not_or] at hSf ⊢
  exact ⟨⟨(hfs f hf).1, (hfs f hf).2.1⟩, hSf.1⟩

/-- **Prepending a step binding nothing to an alias chain** (as `Pin.AliasRel.snoc`). -/
theorem Pin.AliasRel.cons (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {M : BC.ExtSubtypeMode → Prop} (hM : Pin.ModeStable Γ₀ M) {m : BC.ExtSubtypeMode}
    (hm : M m) {a b c : BC.Value} (hwa : BC.Value.WellFormed D Δ.toBC a)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m a b) (h : Pin.AliasRel D Δ (.ext Γ₀) ∅ M b c) :
    Pin.AliasRel D Δ (.ext Γ₀) ∅ M a c := by
  obtain ⟨fs, κs, hA, hS, hc⟩ := h.rename_away hM (a.allLifetimes ∪ m.lifetimes)
  have hfs : ∀ f ∈ fs, f ∉ Γ₀.lifetimes ∧ f ∉ b.allLifetimes ∧ f ∉ c.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at this
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hstep := Pin.lift_ext hD (Θ := Γ₀) (X := ∅) fs κs (Or.inr rfl)
    (fun _ _ x _ hx => by simp [BC.ExtLftCtx.forbidden] at hx) hwa (fun f hf => by
      have hSf := hS f hf
      simp only [Finset.mem_union, not_or] at hSf
      exact ⟨(hfs f hf).1, Finset.notMem_empty _, hSf.1, (hfs f hf).2.1,
        Pin.mode_avoid hSf.2, fun _ h => absurd h (Finset.notMem_empty _)⟩)
    (Pin.ext_eq Γ₀ ▸ h')
  refine ⟨fs, κs, ⟨hA.1, hA.2.1, fun f hf => ?_, hA.2.2.2⟩,
    Relation.ReflTransGen.head ⟨∅, m, hm, by rw [Pin.ext_ctx]; exact hstep⟩ hc⟩
  have hSf := hS f hf
  simp only [BC.ExtLftCtx.lifetimes_ext, Finset.mem_union, not_or] at hSf ⊢
  exact ⟨⟨(hfs f hf).1, hSf.1⟩, (hfs f hf).2.2⟩

/-- **Appending a step binding nothing to a pinned relation** (`Pin.AliasRel.snoc`). -/
theorem Pin.snoc (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {m : BC.ExtSubtypeMode}
    {a b c : BC.Value} (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h : Pin D Δ (.ext Γ₀) ∅ m a b) (h' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m b c) :
    Pin D Δ (.ext Γ₀) ∅ m a c :=
  Pin.iff.2 (Pin.AliasRel.snoc hD (Pin.StepMode.stable Γ₀ m) .self hwb (Pin.iff.1 h) h')

/-- **Prepending a step binding nothing to a pinned relation** (`Pin.AliasRel.cons`). -/
theorem Pin.cons (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {m : BC.ExtSubtypeMode}
    {a b c : BC.Value} (hwa : BC.Value.WellFormed D Δ.toBC a)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m a b) (h : Pin D Δ (.ext Γ₀) ∅ m b c) :
    Pin D Δ (.ext Γ₀) ∅ m a c :=
  Pin.iff.2 (Pin.AliasRel.cons hD (Pin.StepMode.stable Γ₀ m) .self hwa h' (Pin.iff.1 h))

/-- `Pin.cons` for a pinned relation to a well-formed type. -/
theorem Pin.cons_wfc (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {a b c : BC.Value} (hwc : BC.Value.WellFormed D Δ.toBC c)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ m a b) (h : Pin D Δ (.ext Γ₀) ∅ m b c) :
    Pin D Δ (.ext Γ₀) ∅ m a c :=
  Pin.cons hD (h'.wf_bwd hD (h.wf_bwd hD hwc)) h' h

/-- **Appending a regular chain to a pinned relation in `shared-strict`**, the chain being in a
    context `Γ₀` of which `Γ₀'` is a one-way weakening: the aliases are renamed away from the
    lifetimes of the chain, and each step (binding some `X`) is made `shared-strict`
    (`regular_to_shared`), carried to `⟨Γ₀', X, ∅⟩` (`mono_gen`), and lifted into the alias
    context (`Pin.lift_ext`). -/
theorem Pin.append_chain_mono (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ₀ Γ₀') {Y : LftMultiset} {a b c : BC.Value}
    (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h₁ : Pin D Δ (.ext Γ₀') ∅ .sharedStrict a b) (h₂ : Chain D Δ (.ext Γ₀) Y ∅ .regular b c) :
    Pin D Δ (.ext Γ₀') ∅ .sharedStrict a c := by
  obtain ⟨n, τs, Xs, h0, hn, -, hsteps⟩ := h₂
  set S : Finset Lifetime := Finset.univ.biUnion (fun i => (τs i).allLifetimes) ∪
    Finset.univ.biUnion Xs with hSdef
  have hτS : ∀ i x, x ∈ (τs i).allLifetimes → x ∈ S := fun i x hx =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  have hXS : ∀ i x, x ∈ Xs i → x ∈ S := fun i x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
  obtain ⟨fs, κs, hA, hS, hc⟩ := Pin.rename_away h₁ S
  have hfs : ∀ f ∈ fs, f ∉ Γ₀'.lifetimes ∧ f ∉ a.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at this
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2⟩
  have hall : ∀ i : Fin (n + 1), BC.Value.WellFormed D Δ.toBC (τs i) ∧
      Relation.ReflTransGen (Pin.Step D Δ (.ext Γ₀') (Pin.aliasCtx (.ext Γ₀') fs κs) ∅
        .sharedStrict) a (τs i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [h0]; exact ⟨hwb, hc⟩
    | succ i ih =>
      have hab := hsteps i
      rw [Chain.ext_ctx] at hab
      have hsh := BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict hab
      have hwb' := hsh.wf_fwd hD ih.1
      have hmono := Pin.step_mono hD hle (Or.inl BC.ExtSubtypeMode.isShared_sharedStrict)
        (fun _ hm => by cases hm) ih.1 hwb' hsh
      have hlift := Pin.lift_ext hD fs κs (Or.inl BC.ExtSubtypeMode.isShared_sharedStrict)
        (fun _ hm => by cases hm) ih.1 (fun f hf => ⟨(hfs f hf).1,
          fun hm => hS f hf (hXS i f hm), fun hm => hS f hf (hτS _ f hm),
          fun hm => hS f hf (hτS _ f hm), fun _ hm => (by cases hm),
          fun _ h => absurd h (Finset.notMem_empty _)⟩) hmono
      exact ⟨hwb', ih.2.tail ⟨Xs i, .sharedStrict, Or.inl rfl, by rw [Pin.ext_ctx]; exact hlift⟩⟩
  rw [← hn]
  refine Pin.intro ⟨hA.1, hA.2.1, fun f hf => ?_, hA.2.2.2⟩ (hall _).2
  simp only [BC.ExtLftCtx.lifetimes_ext, Finset.mem_union, not_or]
  exact ⟨⟨(hfs f hf).1, (hfs f hf).2⟩, fun hm => hS f hf (hτS _ f hm)⟩

end BorrowCheck.LLBCA

end
