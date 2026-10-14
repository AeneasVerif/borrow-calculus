module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.Symbols

/-!
# Lifetime renaming under a function-pointer binder

Transporting the opened premises of `Subtype-FnPtr` along a lifetime renaming
`σ` (`substLifetimesBlock`): a target premise is opened with arbitrary fresh
lifetimes `β⃗'`, whereas the source premise may be used at any fresh `β⃗`. We
pick a fresh `β⃗` and rename it to `β⃗'` with a renaming `ρ` agreeing with `σ`
on the ambient lifetimes, sending the lifetimes `σ` would clash with `β⃗'` to a
garbage lifetime `g` that is dead on both sides. The source extension then
renames, along `ρ`, to a context that the target extension weakens.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Renaming a lifetime only depends on its free lifetime. -/
theorem LftVar.map_rename_congr {f g : Lifetime → Lifetime} (α : Option LftVar)
    (h : ∀ x ∈ LftVar.freeLifetimes α, f x = g x) :
    α.map (LftVar.rename f) = α.map (LftVar.rename g) := by
  rcases α with _ | ⟨a⟩ | ⟨b⟩
  · rfl
  · simp only [LftVar.freeLifetimes, LftVar.toFree?, Option.toList_some, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, forall_eq] at h
    simp only [Option.map_some, LftVar.rename, h]
  · rfl

/-- Renaming constraints only depends on their free lifetimes. -/
theorem LftVarConstraint.map_rename_congr {f g : Lifetime → Lifetime}
    (C : List LftVarConstraint) (h : ∀ x ∈ LftVarConstraint.lifetimes C, f x = g x) :
    C.map (fun c => (⟨c.shorter.map (LftVar.rename f), c.longer.map (LftVar.rename f)⟩ :
        LftVarConstraint)) =
      C.map (fun c => ⟨c.shorter.map (LftVar.rename g), c.longer.map (LftVar.rename g)⟩) := by
  refine List.map_congr_left (fun c hc => ?_)
  rw [LftVar.map_rename_congr c.shorter (fun x hx =>
      h x (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hx⟩)),
    LftVar.map_rename_congr c.longer (fun x hx =>
      h x (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hx⟩))]

/-- Renaming a list of values only depends on their free lifetimes. -/
private theorem Values.substLifetimes_congr {f g : Lifetime → Lifetime} {τs : List Value}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.allLifetimes, f x = g x) →
      τ.substLifetimes f = τ.substLifetimes g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅, f x = g x) :
    τs.map (Value.substLifetimes f) = τs.map (Value.substLifetimes g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Values.mem_foldl_allLifetimes hτ hx)))

/-- Renaming a value only depends on its free lifetimes. -/
theorem Value.substLifetimes_congr {f g : Lifetime → Lifetime} :
    ∀ τ : Value, (∀ x ∈ τ.allLifetimes, f x = g x) →
      τ.substLifetimes f = τ.substLifetimes g := by
  intro τ
  induction τ using Value.induct with
  | lit => intro; simp only [Value.substLifetimes]
  | var => intro; simp only [Value.substLifetimes]
  | symbolic => intro; simp only [Value.substLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.substLifetimes, Values.substLifetimes_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes,
        LftVar.map_rename_congr α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes, LftVar.map_rename_congr α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes, LftVar.map_rename_congr α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes, LftVar.map_rename_congr α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes,
        LftVar.map_rename_congr α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.map_rename_congr β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes,
        LftVar.map_rename_congr α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.map_rename_congr β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.substLifetimes, ih h]
  | bot τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.substLifetimes, ih h]
  | adt T αs τs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      have hα : αs.map (fun α => α.map (LftVar.rename f)) =
          αs.map (fun α => α.map (LftVar.rename g)) := by
        refine List.map_congr_left (fun α hα => LftVar.map_rename_congr α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [Value.substLifetimes, hα,
        Values.substLifetimes_congr ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes,
        Values.substLifetimes_congr ihτ (fun x hx => h x (Or.inl hx)),
        Values.substLifetimes_congr ihυ (fun x hx => h x (Or.inr hx))]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes,
        LftVarConstraint.map_rename_congr C (fun x hx => h x (Or.inl (Or.inl hx))),
        Values.substLifetimes_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.substLifetimes, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]

/-- Opening commutes with renaming the free lifetimes. -/
theorem Value.substLifetimes_openLft (f : Lifetime → Lifetime)
    (βs : List (Option Lifetime)) (τ : Value) :
    ∀ k, (τ.openLft k βs).substLifetimes f =
      (τ.substLifetimes f).openLft k (βs.map (·.map f)) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ k, (τ.openLft k βs).substLifetimes f =
      (τ.substLifetimes f).openLft k (βs.map (·.map f)))
    (motive_2 := fun vs => ∀ k,
      (vs.map (Value.openLft k βs)).map (Value.substLifetimes f) =
        (vs.map (Value.substLifetimes f)).map (Value.openLft k (βs.map (·.map f))))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.openLft, Value.substLifetimes]
  case tuple =>
    intro vs ih k
    simp only [Value.openLft, Value.substLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [Value.openLft, Value.substLifetimes, ihp, ihq, LftVar.openLft_rename]
  case shrBorrow | mutLoan | shrLoan =>
    intro α v ih k
    simp only [Value.openLft, Value.substLifetimes, ih, LftVar.openLft_rename]
  case resBorrow =>
    intro α p β fr ihp ihf k
    simp only [Value.openLft, Value.substLifetimes, ihp, ihf, LftVar.openLft_rename]
  case resLoan =>
    intro α p q β fr ihp ihq ihf k
    simp only [Value.openLft, Value.substLifetimes, ihp, ihq, ihf, LftVar.openLft_rename]
  case box | bot =>
    intro v ih k
    simp only [Value.openLft, Value.substLifetimes, ih]
  case adt =>
    intro T αs vs ih k
    simp only [Value.openLft, Value.substLifetimes, ih, List.map_map, Function.comp_def,
      LftVar.openLft_rename]
  case cons =>
    intro T n vs ws ihv ihw k
    simp only [Value.openLft, Value.substLifetimes, ihv, ihw]
  case fnPtr =>
    intro n C vs v ihs ih k
    simp only [Value.openLft, Value.substLifetimes, ihs, ih, LftVarConstraint.openLft_rename]
  case ifThenElse =>
    intro s v w ihv ihw k
    simp only [Value.openLft, Value.substLifetimes, ihv, ihw]
  case nil => intro k; rfl
  case cons =>
    intro v vs ih ihs k
    simp only [List.map_cons, ih, ihs]

/-- Opening the body of a function pointer with `β⃗` and renaming along `ρ` is
    opening the `σ`-renamed body with `ρ(β⃗)`, when `ρ` and `σ` agree on the
    free lifetimes of the body. -/
theorem Value.substLifetimes_openBody_eq {σ ρ : Lifetime → Lifetime}
    {βs βs' : List Lifetime} (hmap : βs.map ρ = βs') (τ : Value)
    (hagree : ∀ x ∈ τ.allLifetimes, ρ x = σ x) :
    (τ.openBody (βs.map some)).substLifetimes ρ =
      (τ.substLifetimes σ).openBody (βs'.map some) := by
  have hβ : (βs.map some).map (·.map ρ) = βs'.map some := by
    rw [← hmap]
    simp only [List.map_map, Function.comp_def, Option.map_some]
  simp only [Value.openBody, Value.substLifetimes_openLft, hβ,
    Value.substLifetimes_congr τ hagree]

/-- Constraint version of `Value.substLifetimes_openBody_eq`. -/
theorem LftVarConstraint.openBody_rename_eq {σ ρ : Lifetime → Lifetime}
    {βs βs' : List Lifetime} (hmap : βs.map ρ = βs') (C : List LftVarConstraint)
    (hagree : ∀ x ∈ LftVarConstraint.lifetimes C, ρ x = σ x) :
    (LftVarConstraint.openBody (βs.map some) C).map
        (fun c => ⟨c.shorter.map (LftVar.rename ρ), c.longer.map (LftVar.rename ρ)⟩) =
      LftVarConstraint.openBody (βs'.map some)
        (C.map (fun c => ⟨c.shorter.map (LftVar.rename σ), c.longer.map (LftVar.rename σ)⟩)) := by
  have hβ : (βs.map some).map (·.map ρ) = βs'.map some := by
    rw [← hmap]
    simp only [List.map_map, Function.comp_def, Option.map_some]
  simp only [LftVarConstraint.openBody, LftVarConstraint.openLft_rename, hβ,
    LftVarConstraint.map_rename_congr C hagree]

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe LftDead LftLive LftVar LftVarConstraint)
open scoped Classical

/-- Renaming the free lifetimes of a constraint. -/
abbrev renameConstraint (ρ : Lifetime → Lifetime) (c : LftVarConstraint) :
    LftVarConstraint :=
  ⟨c.shorter.map (LftVar.rename ρ), c.longer.map (LftVar.rename ρ)⟩

/-- `ρ` extends `σ` by renaming the fresh `β⃗` (outside the live lifetimes of `Γ`)
    to `β⃗'`, which `σ` does not reach from the live lifetimes of `Γ`: it agrees
    with `σ` on the live lifetimes, is a bijection `β⃗ → β⃗'`, sends nothing else
    into `β⃗'`, and identifies a non-live lifetime with a live one only when `σ`
    does. -/
structure ExtendRenaming (σ ρ : Lifetime → Lifetime) (Γ : LftCtx)
    (βs βs' : List Lifetime) : Prop where
  fresh : ∀ β ∈ βs, β ∉ Γ.live
  mem : ∀ x ∈ βs, ρ x ∈ βs'
  surj : ∀ x' ∈ βs', ∃ x ∈ βs, ρ x = x'
  notMem : ∀ x, x ∉ βs → ρ x ∉ βs'
  inj : ∀ x ∈ βs, ∀ y ∈ βs, ρ x = ρ y → x = y
  live : ∀ y ∈ Γ.live, ρ y = σ y
  dead : ∀ x, x ∉ Γ.live → ∀ y ∈ Γ.live, ρ x = ρ y → σ x = σ y

namespace ExtendRenaming

variable {σ ρ : Lifetime → Lifetime} {Γ : LftCtx} {βs βs' : List Lifetime}

/-- A lifetime identified by `ρ` with a live lifetime of `Γ` is outside `β⃗`, and
    is identified with it by `σ`. -/
theorem sigma_eq (h : ExtendRenaming σ ρ Γ βs βs') {γ δ : Lifetime}
    (hρ : ρ γ = ρ δ) (hδ : δ ∈ Γ.live) : γ ∉ βs ∧ σ γ = σ δ := by
  have hδβ : δ ∉ βs := fun hm => h.fresh δ hm hδ
  have hγβ : γ ∉ βs := fun hm => h.notMem δ hδβ (hρ ▸ h.mem γ hm)
  refine ⟨hγβ, ?_⟩
  by_cases hγ : γ ∈ Γ.live
  · rw [← h.live γ hγ, ← h.live δ hδ, hρ]
  · exact h.dead γ hγ δ hδ hρ

theorem mem_live_killSet {Q : LftCtx} {A : Finset Lifetime} {x : Lifetime} :
    x ∈ (Q.killSet A).live ↔ x ∈ Q.live ∧ ¬ ∃ a ∈ A, LftLe Q (some (.free x)) (some (.free a)) :=
  Finset.mem_filter

/-- **The extension of a compatible renaming is compatible.** -/
theorem compat [hc : LftSubstCompat σ Γ] (h : ExtendRenaming σ ρ Γ βs βs')
    (K : List LftVarConstraint) : LftSubstCompat ρ (Γ.extend βs K) where
  live := by
    intro γ δ hρ hδ
    change δ ∈ (Γ.extend βs K).live at hδ
    change γ ∈ (Γ.extend βs K).live
    rw [LftCtx.extend_eq_killSet, mem_live_killSet] at hδ ⊢
    rcases LftCtx.mem_extendPre_live.mp hδ.1 with hδΓ | hδβ
    · obtain ⟨-, hσ⟩ := h.sigma_eq hρ hδΓ
      have hγΓ : γ ∈ Γ.live := hc.live γ δ hσ hδΓ
      have hδγ : LftLe Γ (some δ) (some γ) := hc.lftLe δ γ hσ.symm
      refine ⟨LftCtx.mem_extendPre_live.mpr (Or.inl hγΓ), ?_⟩
      rintro ⟨k, hk, hγk⟩
      have hsub : Γ.constraints ⊆ (Γ.extendPre βs K).constraints :=
        fun _ hm => Finset.mem_union_left _ hm
      rcases LftLe.dead_or_of_constraints_subset hsub hδγ with hd | hle
      · exact hd.not_live hδΓ
      · exact hδ.2 ⟨k, hk, .trans hle hγk⟩
    · have hγβ : γ ∈ βs := Classical.byContradiction fun hn =>
        h.notMem γ hn (hρ ▸ h.mem δ hδβ)
      rw [h.inj γ hγβ δ hδβ hρ]
      exact hδ
  lftLe := by
    intro γ δ hρ
    by_cases hγ : γ ∈ (Γ.extend βs K).live
    · have hγ' := hγ
      rw [LftCtx.extend_eq_killSet, mem_live_killSet] at hγ'
      rcases LftCtx.mem_extendPre_live.mp hγ'.1 with hγΓ | hγβ
      · obtain ⟨-, hσ⟩ := h.sigma_eq hρ.symm hγΓ
        have hle : LftLe Γ (some γ) (some δ) := hc.lftLe γ δ hσ.symm
        have hsub : Γ.constraints ⊆ (Γ.extendPre βs K).constraints :=
          fun _ hm => Finset.mem_union_left _ hm
        rcases LftLe.dead_or_of_constraints_subset hsub hle with hd | hle'
        · exact absurd hγΓ hd.not_live
        · rw [LftCtx.extend_eq_killSet]
          exact hle'.killSet_mono _
      · have hδβ : δ ∈ βs := Classical.byContradiction fun hn =>
          h.notMem δ hn (hρ ▸ h.mem γ hγβ)
        rw [h.inj γ hγβ δ hδβ hρ]
        exact .refl rfl
    · exact .deadLe (.mem hγ)

section Target

variable (σ ρ Γ βs βs')
variable [hc : LftSubstCompat σ Γ] (K : List LftVarConstraint)

/-- The target context `σ(Γ) ∪ {β⃗', ρ(K)}`. -/
noncomputable abbrev tgt : LftCtx :=
  (BC.LftCtx.substLifetimesTight σ Γ).extend βs' (K.map (renameConstraint ρ))

/-- The target context before its final kill. -/
noncomputable abbrev tgtPre : LftCtx :=
  (BC.LftCtx.substLifetimesTight σ Γ).extendPre βs' (K.map (renameConstraint ρ))

end Target

variable [hc : LftSubstCompat σ Γ] {K : List LftVarConstraint}

theorem live_image (h : ExtendRenaming σ ρ Γ βs βs') {x : Lifetime}
    (hx : x ∈ (Γ.extendPre βs K).live) : ρ x ∈ (tgtPre σ ρ Γ βs' K).live := by
  rw [LftCtx.mem_extendPre_live]
  rcases LftCtx.mem_extendPre_live.mp hx with hxΓ | hxβ
  · rw [h.live x hxΓ]
    exact Or.inl (BC.LftLive.substLifetimesTight hc hxΓ)
  · exact Or.inr (h.mem x hxβ)

theorem dead_image (h : ExtendRenaming σ ρ Γ βs βs') {x : Lifetime}
    (hx : x ∉ (Γ.extendPre βs K).live) : ρ x ∉ (tgtPre σ ρ Γ βs' K).live := by
  rw [LftCtx.mem_extendPre_live] at hx ⊢
  rw [not_or] at hx ⊢
  refine ⟨fun hmem => ?_, h.notMem x hx.2⟩
  obtain ⟨⟨w, hw, hσw⟩, hall⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hmem
  have hρw : ρ x = ρ w := by rw [h.live w hw, hσw]
  exact hx.1 (hall x ((h.dead x hx.1 w hw hρw).trans hσw))

theorem tgt_dead {x : Lifetime} (hx : x ∉ (tgtPre σ ρ Γ βs' K).live) :
    LftDead (tgt σ ρ Γ βs' K) (some (.free x)) := by
  rw [tgt, LftCtx.extend_eq_killSet]
  exact LftDead.killSet_mono _ (.mem hx)

theorem edge (h : ExtendRenaming σ ρ Γ βs βs') {u v : Lifetime}
    (huv : (⟨u, v⟩ : BC.LftConstraint) ∈ (Γ.extendPre βs K).constraints) :
    LftLe (tgt σ ρ Γ βs' K) (some (.free (ρ u))) (some (.free (ρ v))) := by
  rw [tgt, LftCtx.extend_eq_killSet]
  refine LftLe.killSet_mono _ (.assum ?_)
  rcases LftCtx.mem_extendPre_constraints huv with hΓ | ⟨⟨c, hcK, hcs, hcl⟩, hu, hv⟩
  · obtain ⟨hu, hv⟩ := Γ.liveValid _ hΓ
    rw [h.live u hu, h.live v hv]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hΓ, rfl⟩)
  · exact LftCtx.mem_extendPre_constraints_of (List.mem_map_of_mem hcK)
      (by simp only [hcs, Option.map_some, LftVar.rename])
      (by simp only [hcl, Option.map_some, LftVar.rename])
      (h.live_image hu) (h.live_image hv)

/-- Orderings of the source pre-extension transport, along `ρ`, to the target
    extension. -/
theorem lftLe (h : ExtendRenaming σ ρ Γ βs βs') {a b : Option LftVar}
    (hle : LftLe (Γ.extendPre βs K) a b) :
    LftLe (tgt σ ρ Γ βs' K) (a.map (LftVar.rename ρ)) (b.map (LftVar.rename ρ)) := by
  induction hle with
  | refl heq => exact .refl (congrArg _ heq)
  | assum hm => exact h.edge hm
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      cases hd with
      | mem hn => exact .deadLe (tgt_dead (h.dead_image hn))
      | empty => exact .deadLe .empty

/-- **The renamed source extension is weakened by the target extension.** -/
theorem ctxLe (h : ExtendRenaming σ ρ Γ βs βs') :
    BC.Ctx.Le (BC.LftCtx.substLifetimesTight ρ (Γ.extend βs K) (hc := h.compat K))
      (tgt σ ρ Γ βs' K) := by
  refine ⟨fun c hcm => ?_, fun x hx => ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcm
    rw [LftCtx.extend_eq_killSet] at hc₀
    exact h.edge (Finset.mem_filter.mp hc₀).1
  · by_cases hxT : x ∈ (tgtPre σ ρ Γ βs' K).live
    · have hpre : ∃ y ∈ (Γ.extendPre βs K).live, ρ y = x := by
        rcases LftCtx.mem_extendPre_live.mp hxT with hxσ | hxβ
        · obtain ⟨⟨y, hy, hσy⟩, -⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hxσ
          exact ⟨y, LftCtx.mem_extendPre_live.mpr (Or.inl hy), (h.live y hy).trans hσy⟩
        · obtain ⟨y, hy, hρy⟩ := h.surj x hxβ
          exact ⟨y, LftCtx.mem_extendPre_live.mpr (Or.inr hy), hρy⟩
      obtain ⟨y, hyP, rfl⟩ := hpre
      have hyE : y ∉ (Γ.extend βs K).live := fun hy =>
        hx (BC.LftLive.substLifetimesTight (h.compat K) hy)
      rw [LftCtx.extend_eq_killSet, mem_live_killSet] at hyE
      have hk : ∃ k ∈ Γ.extendKilled βs K,
          LftLe (Γ.extendPre βs K) (some (.free y)) (some (.free k)) :=
        Classical.byContradiction fun hn => hyE ⟨hyP, hn⟩
      obtain ⟨k, hkK, hyk⟩ := hk
      obtain ⟨hkP, c, hcK, hcs, hcl⟩ := LftCtx.mem_extendKilled.mp hkK
      have hkT : ρ k ∈ (BC.LftCtx.substLifetimesTight σ Γ).extendKilled βs'
          (K.map (renameConstraint ρ)) := by
        refine LftCtx.mem_extendKilled.mpr ⟨h.live_image hkP, renameConstraint ρ c,
          List.mem_map_of_mem hcK, by simp only [hcs, Option.map_some, LftVar.rename], ?_⟩
        change LftDead _ (c.longer.map (LftVar.rename ρ))
        generalize c.longer = l at hcl
        cases hcl with
        | mem hn => exact .mem (h.dead_image hn)
        | empty => exact .empty
      have hdk : LftDead (tgt σ ρ Γ βs' K) (some (.free (ρ k))) := by
        rw [tgt, LftCtx.extend_eq_killSet]
        exact LftDead.killSet_mem _ hkT
      exact LftDead.leDead hdk (h.lftLe hyk)
    · exact tgt_dead hxT

end ExtendRenaming

/-- **Existence of the extension renaming.** For target lifetimes `β⃗'` outside
    the `σ`-image of the live lifetimes of `Γ` and of a finite set `S`, there
    are fresh source lifetimes `β⃗` (outside any given finite set `L`) and a
    renaming `ρ` extending `σ` (agreeing with it on `S`) that sends `β⃗` to
    `β⃗'`. -/
theorem ExtendRenaming.exists_of (σ : Lifetime → Lifetime) (Γ : LftCtx)
    (S L : Finset Lifetime) {βs' : List Lifetime} (hnd' : βs'.Nodup)
    (hfr' : ∀ β ∈ βs', β ∉ (Γ.live ∪ S).image σ) :
    ∃ (βs : List Lifetime) (ρ : Lifetime → Lifetime), βs.length = βs'.length ∧ βs.Nodup ∧
      (∀ β ∈ βs, β ∉ L) ∧ βs.map ρ = βs' ∧ (∀ x ∈ S, ρ x = σ x) ∧
      ExtendRenaming σ ρ Γ βs βs' := by
  obtain ⟨βs, hlen, hnd, hfr⟩ := BC.Lifetime.exists_fresh_list (L ∪ Γ.live ∪ S) βs'.length
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset (Γ.live.image σ ∪ βs'.toFinset)
  have hgΓ : g ∉ Γ.live.image σ := fun hm => hg (Finset.mem_union_left _ hm)
  have hgβ : g ∉ βs' := fun hm => hg (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
  have hfrβ : ∀ β ∈ βs, β ∉ L ∧ β ∉ Γ.live ∧ β ∉ S := by
    intro β hβ
    have := hfr β hβ
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hσΓ : ∀ y ∈ Γ.live, σ y ∉ βs' := fun y hy hm =>
    hfr' _ hm (Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ hy, rfl⟩)
  have hσS : ∀ y ∈ S, σ y ∉ βs' := fun y hy hm =>
    hfr' _ hm (Finset.mem_image.mpr ⟨y, Finset.mem_union_right _ hy, rfl⟩)
  let ρ : Lifetime → Lifetime := fun x =>
    if x ∈ βs then βs'.getD (βs.idxOf x) g else if σ x ∈ βs' then g else σ x
  have hρβ : ∀ i (hi : i < βs.length), ρ βs[i] = βs'[i]'(hlen ▸ hi) := by
    intro i hi
    simp only [ρ, List.getElem_mem, if_true, hnd.idxOf_getElem i hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some]
  have hρout : ∀ x, x ∉ βs → ρ x = if σ x ∈ βs' then g else σ x := by
    intro x hx
    simp only [ρ, hx, if_false]
  have hmem : ∀ x ∈ βs, ρ x ∈ βs' := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [hρβ i hi]
    exact List.getElem_mem _
  have hnotMem : ∀ x, x ∉ βs → ρ x ∉ βs' := by
    intro x hx
    rw [hρout x hx]
    split
    · exact hgβ
    · assumption
  have hliveρ : ∀ y ∈ Γ.live, ρ y = σ y := by
    intro y hy
    rw [hρout y (fun hm => (hfrβ y hm).2.1 hy), if_neg (hσΓ y hy)]
  refine ⟨βs, ρ, hlen, hnd, fun β hβ => (hfrβ β hβ).1, ?_, ?_, ?_⟩
  · refine List.ext_getElem (by simp [hlen]) (fun i h₁ h₂ => ?_)
    simp only [List.getElem_map]
    exact hρβ i (by simpa using h₁)
  · intro x hx
    rw [hρout x (fun hm => (hfrβ x hm).2.2 hx), if_neg (hσS x hx)]
  · refine ⟨fun β hβ => (hfrβ β hβ).2.1, hmem, ?_, hnotMem, ?_, hliveρ, ?_⟩
    · intro x' hx'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'
      exact ⟨βs[i]'(hlen ▸ hi), List.getElem_mem _, hρβ i (hlen ▸ hi)⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      rw [hρβ i hi, hρβ j hj] at hxy
      have hij : i = j := (List.Nodup.getElem_inj_iff hnd').mp hxy
      subst hij
      rfl
    · intro x hx y hy hxy
      rw [hliveρ y hy] at hxy
      by_cases hxβ : x ∈ βs
      · exact absurd (hxy ▸ hmem x hxβ) (hσΓ y hy)
      · rw [hρout x hxβ] at hxy
        split at hxy
        · exact absurd (Finset.mem_image.mpr ⟨y, hy, hxy.symm⟩) hgΓ
        · exact hxy

/-- **Renaming the opened premises of a function-pointer rule.** Given the
    function pointers `fn<n> C τ⃗ → τ` and `fn<n> C' τ⃗' → τ'` and a finite set
    `L` of excluded source lifetimes, cofinitely many target lifetimes `β⃗'` are
    the image along some `ρ` extending `σ` of fresh source lifetimes `β⃗`
    outside `L`, `ρ` renaming the opened constraints and types as expected. -/
theorem ExtendRenaming.fnPtr (σ : Lifetime → Lifetime) (Γ : LftCtx) (n : Nat)
    (C C' : List LftVarConstraint) (τs τs' : List BC.Value) (τ τ' : BC.Value)
    (L : Finset Lifetime) :
    ∃ L' : Finset Lifetime, ∀ βs' : List Lifetime, βs'.length = n → βs'.Nodup →
      (∀ β ∈ βs', β ∉ L') →
      ∃ (βs : List Lifetime) (ρ : Lifetime → Lifetime), βs.length = n ∧ βs.Nodup ∧
        (∀ β ∈ βs, β ∉ L) ∧ ExtendRenaming σ ρ Γ βs βs' ∧
        (∀ D : List LftVarConstraint, D = C ∨ D = C' →
          (LftVarConstraint.openBody (βs.map some) D).map (renameConstraint ρ) =
            LftVarConstraint.openBody (βs'.map some) (D.map (renameConstraint σ))) ∧
        (∀ υ : BC.Value, υ ∈ τs ∨ υ ∈ τs' ∨ υ = τ ∨ υ = τ' →
          (υ.openBody (βs.map some)).substLifetimes ρ =
            (υ.substLifetimes σ).openBody (βs'.map some)) := by
  let S : Finset Lifetime :=
    (BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BC.Value.fnPtr n C' τs' τ').allLifetimes
  refine ⟨(Γ.live ∪ S).image σ, fun βs' hl hnd hfr => ?_⟩
  obtain ⟨βs, ρ, hlβ, hndβ, hfrβ, hmap, hS, hext⟩ :=
    ExtendRenaming.exists_of σ Γ S L hnd hfr
  refine ⟨βs, ρ, hlβ.trans hl, hndβ, hfrβ, hext, ?_, ?_⟩
  · rintro D (rfl | rfl)
    · refine BC.LftVarConstraint.openBody_rename_eq hmap _ (fun x hx => hS x ?_)
      refine Finset.mem_union_left _ ?_
      simp only [BC.Value.allLifetimes, Finset.mem_union]
      exact Or.inl (Or.inl hx)
    · refine BC.LftVarConstraint.openBody_rename_eq hmap _ (fun x hx => hS x ?_)
      refine Finset.mem_union_right _ ?_
      simp only [BC.Value.allLifetimes, Finset.mem_union]
      exact Or.inl (Or.inl hx)
  · intro υ hυ
    refine BC.Value.substLifetimes_openBody_eq hmap _ (fun x hx => hS x ?_)
    simp only [S, BC.Value.allLifetimes, Finset.mem_union]
    rcases hυ with hυ | hυ | rfl | rfl
    · exact Or.inl (Or.inl (Or.inr (BC.Values.mem_foldl_allLifetimes hυ hx)))
    · exact Or.inr (Or.inl (Or.inr (BC.Values.mem_foldl_allLifetimes hυ hx)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (Or.inr hx)

end BorrowCheck.LLBCA

end
