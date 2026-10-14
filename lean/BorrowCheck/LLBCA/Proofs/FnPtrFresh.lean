/-
  BorrowCheck.LLBCA.Proofs.FnPtrFresh — the move and forget clauses of a
  function pointer instantiated with a fresh lifetime.

  The last (*) condition of the function-pointer well-formedness
  (`doc/Proofs/llbca.typ`, § Function pointers) states the move and forget
  clauses of the callee for some well-formed `γ`-instances
  `τ'_j ∈ {∅ ↦ γ}^?(τ_j)` of the type arguments (`EmptyInst`), in the context
  extended with a fresh lifetime `γ` placed below every live lifetime. This
  file packages that condition (`FnPtrFresh`) and the lemmas establishing,
  preserving and using it:

  * `FnPtrFresh.of_live`: establishment at `Rv-FnPtr`, from the BC premises (the
    instance keeps every `∅` of the constraints);
  * `FnPtrFresh.transport`: the generic preservation lemma, instantiated by
    `FnPtrFresh.endDead` (context weakening and lifetime ending, where the
    killed lifetimes are mapped to the fresh lifetime) and
    `FnPtrFresh.substLifetimes` (lifetime renaming);
  * `FnPtrFresh.below`: the use at `Eval-CallPtr`, where the fresh lifetime of
    the condition is renamed into the lifetime `γ` of the call.

  The instances are transported by a single lifetime map (`emptyInst_transport`):
  the layout annotations are first normalized (`KillRel` relates types up to
  their layout annotations), then the lifetimes are renamed by
  `BC.Forgettable.mapLive`; the image is again an instance (`EmptyInst.mapOpt`).
-/
module

public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.EmptyInst

@[expose] public section

namespace BorrowCheck.BC

/-- Every lifetime context has a fresh lifetime. -/
theorem LftCtx.exists_fresh (Γ : LftCtx) : ∃ γ, Γ.fresh γ := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Lifetime, γ ∉ Γ.live := by
    refine ⟨⟨String.ofList (List.replicate (Γ.live.sup (fun α => α.name.length) + 1) '#')⟩, ?_⟩
    intro h
    have hb := Finset.le_sup (f := fun α : Lifetime => α.name.length) h
    simp only [String.length_ofList, List.length_replicate] at hb
    omega
  exact ⟨γ, hγ, fun h => hγ (Γ.frozenLive h), fun c hc =>
    ⟨fun he => hγ (he ▸ (Γ.liveValid c hc).1), fun he => hγ (he ▸ (Γ.liveValid c hc).2)⟩⟩

/-- A lifetime is fresh exactly when it is not live: frozen lifetimes and the
    endpoints of the constraints are live. -/
private theorem LftCtx.fresh_iff {Γ : LftCtx} {γ : Lifetime} : Γ.fresh γ ↔ γ ∉ Γ.live :=
  ⟨fun h => h.1, fun hγ => ⟨hγ, fun h => hγ (Γ.frozenLive h), fun c hc =>
    ⟨fun he => hγ (he ▸ (Γ.liveValid c hc).1), fun he => hγ (he ▸ (Γ.liveValid c hc).2)⟩⟩⟩

/-- An ordering of `Γ` holds in `Γ.freshBelow γ` unless its lower end is dead. -/
private theorem LftLe.freshBelow_or_dead {Γ : LftCtx} {γ : Lifetime} {α β : Option LftVar}
    (h : LftLe Γ α β) : LftDead Γ α ∨ LftLe (Γ.freshBelow γ) α β := by
  induction h with
  | refl he => exact Or.inr (.refl he)
  | assum hc => exact Or.inr (.assum (Finset.mem_union_left _ hc))
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₁ with hd | h₁'
      · exact Or.inl hd
      · rcases ih₂ with hd | h₂'
        · exact Or.inl (hd.leDead h₁)
        · exact Or.inr (.trans h₁' h₂')
  | deadLe hd => exact Or.inl hd

/-- An ordering of `Γ` between live lifetimes holds in `Γ.freshBelow γ`. -/
private theorem LftLe.freshBelow_of_live {Γ : LftCtx} {γ : Lifetime} {a b : Lifetime}
    (h : LftLe Γ (some a) (some b)) (ha : LftLive Γ a) :
    LftLe (Γ.freshBelow γ) (some a) (some b) := by
  rcases h.freshBelow_or_dead (γ := γ) with hd | h'
  · cases hd with
    | mem hn => exact absurd ha hn
  · exact h'

/-- The fresh lifetime lies below every live lifetime of `Γ`. -/
theorem LftLe.freshBelow_fresh {Γ : LftCtx} {γ l : Lifetime} (hl : LftLive Γ l) :
    LftLe (Γ.freshBelow γ) (some γ) (some l) :=
  .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open BorrowCheck.LLBCA.FrozenForget

/-- Ending the lifetimes dead in `Ξ` is a morphism from `Ξ` to itself. -/
private theorem killOptFree_self_morphism (Ξ : LftCtx) : LftMorphism (killOptFree Ξ) Ξ Ξ where
  empty := ite_self none
  le := fun h => by
    rw [mapFree_killOptFree, mapFree_killOptFree]
    exact BC.LftLe.endLifetime h
  dead := fun h => by
    rw [mapFree_killOptFree]
    exact BC.LftDead.endLifetime h

/-- An optional lifetime of a type is bound or an optional free lifetime. -/
private theorem lftVar_cases (α : Option BC.LftVar) :
    (∃ b, α = some (.bound b)) ∨ ∃ o, α = BC.LftVar.ofOpt o := by
  rcases α with _ | (a | b)
  · exact Or.inr ⟨none, rfl⟩
  · exact Or.inr ⟨some a, rfl⟩
  · exact Or.inl ⟨b, rfl⟩

/-- The free lifetimes satisfying it are live in `Ξ`. -/
private abbrev LiveFree (Ξ : LftCtx) (α : Option BC.LftVar) : Prop :=
  ∀ a, α = some (.free a) → BC.LftLive Ξ a

/-- `killOptFree` keeps a live lifetime. -/
private theorem killOptFree_live {Ξ : LftCtx} {a : Lifetime} (ha : BC.LftLive Ξ a) :
    killOptFree Ξ (some a) = some a :=
  if_neg (fun hd => BC.LftDead.some_iff.mp hd ha)

/-- `killOptFree` keeps `∅`. -/
private theorem killOptFree_none (Ξ : LftCtx) : killOptFree Ξ none = none := ite_self none

/-- `killOptFree` sends a lifetime which is not live to `∅`. -/
private theorem killOptFree_dead {Ξ : LftCtx} {a : Lifetime} (ha : ¬ BC.LftLive Ξ a) :
    killOptFree Ξ (some a) = none :=
  if_pos (BC.LftDead.some_iff.mpr ha)

/-- `killOptFree` produces `∅` or live lifetimes. -/
private theorem killOptFree_live_of_eq {Ξ : LftCtx} {α : Option Lifetime} {a : Lifetime}
    (he : killOptFree Ξ α = some a) : BC.LftLive Ξ a := by
  by_cases hd : BC.LftDead Ξ (BC.LftVar.ofOpt α)
  · have he' : (if BC.LftDead Ξ (BC.LftVar.ofOpt α) then none else α) = some a := he
    rw [if_pos hd] at he'
    cases he'
  · have he' : (if BC.LftDead Ξ (BC.LftVar.ofOpt α) then none else α) = some a := he
    rw [if_neg hd] at he'
    rw [he'] at hd
    by_contra hn
    exact hd (BC.LftDead.some_iff.mpr hn)

/-- **Forgettability along a lifetime renaming.** A forgettable type whose
    lifetimes (outside its layout annotations) are `∅` or live in `Ξ` is mapped
    by `σ` (after the lifetimes of its layout annotations which are not live in
    `Ξ` are replaced with `∅`) to a forgettable type of `Γt`, provided `σ` sends
    the constraints of `Ξ` to orderings of `Γt`. -/
private theorem forgettable_live_transport {D : BC.DeclCtx} (hD : D.WellFormed)
    {δ : BC.TyVarCtx} {Ξ Γt : LftCtx} {x : BC.Value}
    (hw : x.WellFormed D δ) (hP : x.LftsSat (LiveFree Ξ)) (σ : Lifetime → Lifetime)
    (hc : ∀ c ∈ Ξ.constraints, BC.LftLe Γt (some (σ c.shorter)) (some (σ c.longer)))
    (hF : BC.Forgettable D δ Ξ ∅ false x) :
    BC.Forgettable D δ Γt ∅ false (x.mapOptLifetimes (fun α => (killOptFree Ξ α).map σ)) := by
  have hr : BC.KillRel Ξ x (x.mapOptLifetimes (killOptFree Ξ)) := by
    have hr := BC.killRel_mapOpt (Ξ := Ξ) (P := LiveFree Ξ) (f := fun α => α)
      (g := fun α => α) (h := killOptFree Ξ)
      (fun α _ => by rw [BC.LftVar.mapFree_id]; exact (mapFree_killOptFree Ξ α).symm)
      (fun a h => by cases h)
      (fun α hα a he => by
        rw [BC.LftVar.mapFree_id] at he
        exact hα a he) x hP
    rwa [BC.Value.mapOptLifetimes_id, BC.Value.mapOptLifetimesNoLayout_id] at hr
  have hw₁ := BC.Value.wellFormed_mapOptLifetimes hD (killOptFree Ξ) hw
  have hF₁ : BC.Forgettable D δ Ξ ∅ false (x.mapOptLifetimes (killOptFree Ξ)) := by
    have hm := forgettable_morphism hD hF Ξ (killOptFree_self_morphism Ξ) hw hw₁ hr
    rwa [Finset.image_empty] at hm
  exact BC.Forgettable.mapLive hD (killOptFree Ξ) σ (fun _ _ he => killOptFree_live_of_eq he)
    hc hw₁.arityOk hF₁

/-- **Moveability along a lifetime renaming.** The image of a moveable type
    whose lifetimes (outside its layout annotations) are `∅` or live in `Ξ`. -/
private theorem moveable_live_transport {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Ξ : LftCtx}
    {x : BC.Value} (hP : x.LftsSat (LiveFree Ξ)) (σ : Lifetime → Lifetime)
    (hm : x.isMoveable D δ) :
    (x.mapOptLifetimes (fun α => (killOptFree Ξ α).map σ)).isMoveable D δ := by
  have h := BC.Value.isMoveable_mapOpt_transport (P := LiveFree Ξ) (f := fun α => α)
    (g := fun α => α) (h := fun α => (killOptFree Ξ α).map σ) ?_ x hP
    (by rwa [BC.Value.mapOptLifetimes_id])
  · rwa [BC.Value.mapOptLifetimesNoLayout_id] at h
  · intro α hα
    rcases α with _ | (a | b)
    · show BC.LftVar.ofOpt none = none ↔ BC.LftVar.ofOpt ((killOptFree Ξ none).map σ) = none
      rw [killOptFree_none]
      exact Iff.rfl
    · show BC.LftVar.ofOpt (some a) = none ↔
        BC.LftVar.ofOpt ((killOptFree Ξ (some a)).map σ) = none
      rw [killOptFree_live (hα a rfl)]
      simp only [Option.map_some, BC.LftVar.ofOpt_some, reduceCtorEq]
    · exact Iff.rfl

/-- The move and forget clauses of `f_d` for some well-formed `γ`-instances
    `τ'_j ∈ {∅ ↦ γ}^?(τ_j)` of the type arguments, in `Γ.freshBelow γ`, for every
    fresh `γ`: the last (*) condition of the function-pointer well-formedness
    (`doc/Proofs/llbca.typ`, § Function pointers). Proof-side packaging. -/
def FnPtrFresh (D : BC.DeclCtx) (δ : BC.TyVarCtx) (Γ : LftCtx) (f_d : BC.FunDecl)
    (τs : List BC.Value) : Prop :=
  ∀ γ, Γ.fresh γ → ∀ j τ_j, τs[j]? = some τ_j → ∃ τ'_j,
    EmptyInst γ τ_j τ'_j ∧ BC.Value.WellFormed D δ τ'_j ∧
    (f_d.moveClause j = true → τ'_j.isMoveable D δ) ∧
    (f_d.forgetClause j = true →
      BC.Forgettable D δ (Γ.freshBelow γ) ∅ false τ'_j)

/-- A valid free optional lifetime is empty or live. -/
private theorem liveOpt_of_validOrBound {Γ : LftCtx} {o : Option Lifetime}
    (h : ∃ A, BC.LftValidOrBound Γ (BC.LftVar.ofOpt o) A) :
    BC.LftLiveOpt Γ (BC.LftVar.ofOpt o) := by
  obtain ⟨_, h⟩ := h
  cases o with
  | none => trivial
  | some a => exact h

/-- **Transport of a `γ₁`-instance.** `τ`, valid in `Γ`, has a well-formed
    `γ₁`-instance `τ₁` satisfying the move and forget clauses in
    `Γ.freshBelow γ₁`. The renaming `σ` sends `γ₁` to `γ` and the constraints of
    `Γ.freshBelow γ₁` to orderings of `Γt`; on the lifetimes of `τ`, the
    image map of `τ` (`g` outside the layout annotations, then `t`) agrees with
    `∅ ↦ γ₁` followed by `σ`, except that a constraint lifetime may also become
    `∅` when `σ` sends it to `γ`. Then the image of `τ₁` is a `γ`-instance of the
    image of `τ` satisfying the clauses in `Γt`. -/
private theorem emptyInst_transport {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ Γt : LftCtx} {f_d : BC.FunDecl} {j : Nat} {τ τ₁ : BC.Value} {γ₁ γ : Lifetime}
    (g t : Option Lifetime → Option Lifetime) (σ : Lifetime → Lifetime)
    (hv : τ.AllValidLifetimes Γ)
    (hσ : σ γ₁ = γ) (h0 : t (g none) = none)
    (hty : ∀ o : Option Lifetime, BC.LftLiveOpt Γ (BC.LftVar.ofOpt o) →
      σ (BC.Lifetime.substEmpty γ₁ o) = BC.Lifetime.substEmpty γ (t (g o)))
    (hcon : ∀ a, BC.LftLive Γ a → t (g (some a)) = some (σ a) ∨
      (t (g (some a)) = none ∧ σ a = γ))
    (hc : ∀ c ∈ (Γ.freshBelow γ₁).constraints,
      BC.LftLe Γt (some (σ c.shorter)) (some (σ c.longer)))
    (hinst : EmptyInst γ₁ τ τ₁) (hw₁ : τ₁.WellFormed D δ)
    (hmove : f_d.moveClause j = true → τ₁.isMoveable D δ)
    (hforget : f_d.forgetClause j = true → BC.Forgettable D δ (Γ.freshBelow γ₁) ∅ false τ₁) :
    ∃ τ', EmptyInst γ ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes t) τ' ∧
      τ'.WellFormed D δ ∧
      (f_d.moveClause j = true → τ'.isMoveable D δ) ∧
      (f_d.forgetClause j = true → BC.Forgettable D δ Γt ∅ false τ') := by
  let Ξ := Γ.freshBelow γ₁
  let m : Option Lifetime → Option Lifetime := fun α => (killOptFree Ξ α).map σ
  have hP := BC.Value.AllValidLifetimes.lftsSat hv
  have hlΞ : ∀ {a}, BC.LftLive Γ a → BC.LftLive Ξ a := fun ha => Finset.mem_insert_of_mem ha
  have hγ₁Ξ : BC.LftLive Ξ γ₁ := Finset.mem_insert_self _ _
  have hm₁ : ∀ o : Option Lifetime, BC.LftLiveOpt Γ (BC.LftVar.ofOpt o) →
      m (some (BC.Lifetime.substEmpty γ₁ o)) = some (σ (BC.Lifetime.substEmpty γ₁ o)) := by
    intro o ho
    cases o with
    | none => exact congrArg (Option.map σ) (killOptFree_live hγ₁Ξ)
    | some a => exact congrArg (Option.map σ) (killOptFree_live (hlΞ ho))
  have hlive : τ₁.LftsSat (LiveFree Ξ) := by
    refine EmptyInst.lftsSat (P := fun α => ∃ A, BC.LftValidOrBound Γ α A) ?_ ?_ ?_ τ τ₁ hP hinst
    · intro α hα a he
      rcases α with _ | (b | b)
      · cases he
        exact hγ₁Ξ
      · cases he
        obtain ⟨_, hb⟩ := hα
        exact hlΞ hb
      · cases he
    · intro a ha b he
      cases he
      obtain ⟨_, hb⟩ := ha
      exact hlΞ hb
    · intro b he
      cases he
      exact hγ₁Ξ
  have hinst' : EmptyInst γ ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes t)
      (τ₁.mapOptLifetimes m) := by
    refine EmptyInst.mapOpt (P := fun α => ∃ A, BC.LftValidOrBound Γ α A) ?_ ?_ τ τ₁ hP hinst
    · intro α hα
      rcases lftVar_cases α with ⟨b, rfl⟩ | ⟨o, rfl⟩
      · rfl
      · have ho := liveOpt_of_validOrBound hα
        simp only [substEmptyLft, BC.LftVar.mapFree_ofOpt, hm₁ o ho, hty o ho]
    · intro α e hα he
      have ht0 : BC.LftVar.mapFree t (BC.LftVar.mapFree g none) = none := by
        rw [← BC.LftVar.ofOpt_none, BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt, h0]
      rcases hα with rfl | ⟨a, rfl, ha⟩
      · rw [ht0]
        rcases he with rfl | ⟨-, rfl⟩
        · left
          rw [← BC.LftVar.ofOpt_none, BC.LftVar.mapFree_ofOpt]
          show BC.LftVar.ofOpt ((killOptFree Ξ none).map σ) = _
          rw [killOptFree_none]
          rfl
        · right
          refine ⟨rfl, ?_⟩
          rw [← BC.LftVar.ofOpt_some, BC.LftVar.mapFree_ofOpt]
          show BC.LftVar.ofOpt ((killOptFree Ξ (some γ₁)).map σ) = _
          rw [killOptFree_live hγ₁Ξ, Option.map_some, hσ]
          rfl
      · obtain ⟨_, ha⟩ := ha
        rcases he with rfl | ⟨hn, -⟩
        · have hma : BC.LftVar.mapFree m (some (.free a)) = some (.free (σ a)) := by
            rw [← BC.LftVar.ofOpt_some, BC.LftVar.mapFree_ofOpt]
            show BC.LftVar.ofOpt ((killOptFree Ξ (some a)).map σ) = _
            rw [killOptFree_live (hlΞ ha)]
            rfl
          rw [hma, ← BC.LftVar.ofOpt_some, BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt]
          rcases hcon a ha with he | ⟨he, hγ⟩
          · left
            rw [he]
            rfl
          · right
            rw [he, hγ]
            exact ⟨rfl, rfl⟩
        · cases hn
  refine ⟨τ₁.mapOptLifetimes m, hinst', BC.Value.wellFormed_mapOptLifetimes hD m hw₁,
    fun hm => moveable_live_transport hlive σ (hmove hm), fun hf => ?_⟩
  exact forgettable_live_transport hD hw₁ hlive σ hc (hforget hf)

/-- **Generic preservation of `FnPtrFresh`.** The type arguments `τs`, valid in
    `Γ`, become `τs.map T`, the image of `τ` by `g` outside the layout
    annotations followed by `t`. For every lifetime `γ` fresh for the new
    context `Γ'` and every lifetime `γ₁` fresh for `Γ`, a renaming `σ` sends
    `γ₁` to `γ` and the constraints of `Γ.freshBelow γ₁` to orderings of
    `Γ'.freshBelow γ`, and agrees with the image map as in
    `emptyInst_transport`. -/
private theorem FnPtrFresh.transport {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ Γ' : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value} (T : BC.Value → BC.Value)
    (g t : Option Lifetime → Option Lifetime)
    (hT : ∀ τ ∈ τs, T τ = (τ.mapOptLifetimesNoLayout g).mapOptLifetimes t)
    (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) (h0 : t (g none) = none)
    (H : ∀ γ, Γ'.fresh γ → ∀ γ₁, Γ.fresh γ₁ → ∃ σ : Lifetime → Lifetime, σ γ₁ = γ ∧
      (∀ o : Option Lifetime, BC.LftLiveOpt Γ (BC.LftVar.ofOpt o) →
        σ (BC.Lifetime.substEmpty γ₁ o) = BC.Lifetime.substEmpty γ (t (g o))) ∧
      (∀ a, BC.LftLive Γ a → t (g (some a)) = some (σ a) ∨
        (t (g (some a)) = none ∧ σ a = γ)) ∧
      (∀ c ∈ (Γ.freshBelow γ₁).constraints,
        BC.LftLe (Γ'.freshBelow γ) (some (σ c.shorter)) (some (σ c.longer))))
    (hfresh : FnPtrFresh D δ Γ f_d τs) : FnPtrFresh D δ Γ' f_d (τs.map T) := by
  intro γ hγ j τ_j hj
  rw [List.getElem?_map] at hj
  cases hτ₀ : τs[j]? with
  | none => simp [hτ₀] at hj
  | some τ =>
      simp only [hτ₀, Option.map_some, Option.some.injEq] at hj
      subst hj
      have hmem : τ ∈ τs := List.mem_of_getElem? hτ₀
      obtain ⟨γ₁, hγ₁⟩ := Γ.exists_fresh
      obtain ⟨σ, hσ, hty, hcon, hc⟩ := H γ hγ γ₁ hγ₁
      obtain ⟨τ₁, hinst, hw₁, hmove, hforget⟩ := hfresh γ₁ hγ₁ j τ hτ₀
      rw [hT τ hmem]
      exact emptyInst_transport hD g t σ (hv τ hmem) hσ h0 hty hcon hc hinst hw₁ hmove hforget

open Classical in
/-- **`FnPtrFresh` across a context change that may end lifetimes.** The
    constraints of `Γ` hold in `Γ'`, and the type arguments, valid in `Γ`, have
    the lifetimes dead in `Γ'` replaced with `∅`. The fresh lifetime of the
    source and the lifetimes live in `Γ` but not in `Γ'` are all mapped to the
    fresh lifetime of the target, which lies below every live lifetime of
    `Γ'`. -/
theorem FnPtrFresh.endDead {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ Γ' : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value}
    (hle : ∀ c ∈ Γ.constraints, BC.LftLe Γ' (some c.shorter) (some c.longer))
    (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hfresh : FnPtrFresh D δ Γ f_d τs) :
    FnPtrFresh D δ Γ' f_d (τs.map (BC.Value.endDeadLifetimes Γ')) := by
  let g : Option Lifetime → Option Lifetime := fun α => if BC.LftDead Γ' α then none else α
  refine FnPtrFresh.transport hD _ g (fun α => α)
    (fun τ _ => (BC.Value.mapOptLifetimes_id _).symm) hv (if_pos BC.LftDead.empty) ?_ hfresh
  intro γ _ γ₁ hγ₁
  have hγ₁' : γ₁ ∉ Γ.live := BC.LftCtx.fresh_iff.mp hγ₁
  let K : Lifetime → Prop := fun a => a = γ₁ ∨ (BC.LftLive Γ a ∧ ¬ BC.LftLive Γ' a)
  let σ : Lifetime → Lifetime := fun a => if K a then γ else a
  have hK : ∀ {a}, K a → σ a = γ := fun h => if_pos h
  have hnK : ∀ {a}, ¬ K a → σ a = a := fun h => if_neg h
  have hlive' : ∀ {a}, BC.LftLive Γ a → BC.LftLive Γ' a → σ a = a := by
    intro a ha ha'
    refine hnK ?_
    rintro (he | ⟨_, hn⟩)
    · exact hγ₁' (he ▸ ha)
    · exact hn ha'
  have hdead' : ∀ {a}, BC.LftLive Γ a → ¬ BC.LftLive Γ' a → σ a = γ :=
    fun ha ha' => hK (Or.inr ⟨ha, ha'⟩)
  have hgl : ∀ {a}, BC.LftLive Γ' a → g (some a) = some a :=
    fun ha => if_neg (fun hd => BC.LftDead.some_iff.mp hd ha)
  have hgd : ∀ {a}, ¬ BC.LftLive Γ' a → g (some a) = none :=
    fun ha => if_pos (BC.LftDead.some_iff.mpr ha)
  refine ⟨σ, hK (Or.inl rfl), ?_, ?_, ?_⟩
  · intro o ho
    cases o with
    | none =>
        show σ γ₁ = BC.Lifetime.substEmpty γ (g none)
        rw [hK (Or.inl rfl), show g none = none from if_pos BC.LftDead.empty]
        rfl
    | some a =>
        have ha : BC.LftLive Γ a := ho
        by_cases ha' : BC.LftLive Γ' a
        · show σ a = BC.Lifetime.substEmpty γ (g (some a))
          rw [hlive' ha ha', hgl ha']
          rfl
        · show σ a = BC.Lifetime.substEmpty γ (g (some a))
          rw [hdead' ha ha', hgd ha']
          rfl
  · intro a ha
    by_cases ha' : BC.LftLive Γ' a
    · left
      show g (some a) = some (σ a)
      rw [hgl ha', hlive' ha ha']
    · right
      exact ⟨hgd ha', hdead' ha ha'⟩
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · have ha : BC.LftLive Γ c.shorter := (Γ.liveValid c hc).1
      have hb : BC.LftLive Γ c.longer := (Γ.liveValid c hc).2
      have hab := hle c hc
      by_cases hb' : BC.LftLive Γ' c.longer
      · rw [hlive' hb hb']
        by_cases ha' : BC.LftLive Γ' c.shorter
        · rw [hlive' ha ha']
          exact hab.freshBelow_of_live ha'
        · rw [hdead' ha ha']
          exact BC.LftLe.freshBelow_fresh hb'
      · have hda : BC.LftDead Γ' (some c.shorter) := (BC.LftDead.mem hb').leDead hab
        have ha' : ¬ BC.LftLive Γ' c.shorter := by
          cases hda with
          | mem hn => exact hn
        rw [hdead' ha ha', hdead' hb hb']
        exact .refl rfl
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      rw [hK (Or.inl rfl)]
      by_cases hl' : BC.LftLive Γ' l
      · rw [hlive' hl hl']
        exact BC.LftLe.freshBelow_fresh hl'
      · rw [hdead' hl hl']
        exact .refl rfl

open Classical in
/-- **`FnPtrFresh` across a lifetime renaming.** The renaming `σ₀` sends live
    lifetimes of `Γ` to live lifetimes of `Γ'` and the constraints of `Γ` to
    orderings of `Γ'`; the fresh lifetime of the source is mapped to the fresh
    lifetime of the target. -/
theorem FnPtrFresh.substLifetimes {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ Γ' : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value} (σ₀ : Lifetime → Lifetime)
    (hlive : ∀ a, BC.LftLive Γ a → BC.LftLive Γ' (σ₀ a))
    (hle : ∀ c ∈ Γ.constraints, BC.LftLe Γ' (some (σ₀ c.shorter)) (some (σ₀ c.longer)))
    (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hfresh : FnPtrFresh D δ Γ f_d τs) :
    FnPtrFresh D δ Γ' f_d (τs.map (BC.Value.substLifetimes σ₀)) := by
  refine FnPtrFresh.transport hD _ (fun α => α) (fun α => α.map σ₀) (fun τ _ => ?_) hv rfl ?_
    hfresh
  · rw [BC.Value.mapOptLifetimesNoLayout_id, BC.Value.substLifetimes_eq_mapOpt]
  intro γ _ γ₁ hγ₁
  have hγ₁' : γ₁ ∉ Γ.live := BC.LftCtx.fresh_iff.mp hγ₁
  let σ : Lifetime → Lifetime := fun a => if a = γ₁ then γ else σ₀ a
  have hσl : ∀ {a}, BC.LftLive Γ a → σ a = σ₀ a :=
    fun {a} ha => if_neg (fun he : a = γ₁ => hγ₁' (he ▸ ha))
  refine ⟨σ, if_pos rfl, ?_, fun a ha => Or.inl (congrArg some (hσl ha).symm), ?_⟩
  · intro o ho
    cases o with
    | none => exact if_pos rfl
    | some a =>
        show σ a = σ₀ a
        exact hσl ho
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · have ha : BC.LftLive Γ c.shorter := (Γ.liveValid c hc).1
      have hb : BC.LftLive Γ c.longer := (Γ.liveValid c hc).2
      rw [hσl ha, hσl hb]
      exact (hle c hc).freshBelow_of_live (hlive _ ha)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      show BC.LftLe _ (some (σ γ₁)) (some (σ l))
      rw [show σ γ₁ = γ from if_pos rfl, hσl hl]
      exact BC.LftLe.freshBelow_fresh (hlive l hl)

/-- **Establishment of `FnPtrFresh`** (`Rv-FnPtr`): type arguments whose
    lifetimes are all live, and which satisfy the move and forget clauses in
    `Γ`, satisfy them in `Γ.freshBelow γ` for the `γ`-instance which keeps every
    `∅` of their constraints (the lifetimes of the layout annotations which are
    not live are replaced with `∅`; `∅` does not occur elsewhere). -/
theorem FnPtrFresh.of_live {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value}
    (hw : ∀ τ ∈ τs, τ.WellFormed D δ) (hl : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true → τ_j.isMoveable D δ)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D δ Γ ∅ false τ_j) :
    FnPtrFresh D δ Γ f_d τs := by
  intro γ hγ j τ hj
  have hmem : τ ∈ τs := List.mem_of_getElem? hj
  have hγd : ¬ BC.LftLive Γ γ := BC.LftCtx.fresh_iff.mp hγ
  have hP := BC.Value.AllLiveLifetimes.lftsSat (hl τ hmem)
  let m : Option Lifetime → Option Lifetime := fun α => (killOptFree Γ α).map (fun a => a)
  have hlive : τ.LftsSat (LiveFree Γ) := by
    refine lftsSat_mono (fun α hα a he => ?_) hP
    obtain ⟨_, hα⟩ := hα
    subst he
    exact hα
  have hrefl : EmptyInst γ τ τ := by
    refine EmptyInst.refl γ τ (lftsSat_mono (fun α hα he => ?_) hP)
    subst he
    obtain ⟨_, hα⟩ := hα
    exact hα
  have hinst : EmptyInst γ τ (τ.mapOptLifetimes m) := by
    have h := EmptyInst.mapOpt (γ := γ) (P := fun α => ∃ A, BC.LftLiveOrBound Γ α A) (g := fun α => α)
      (t := fun α => α) (m := m) ?_ ?_ τ τ hP hrefl
    · rwa [BC.Value.mapOptLifetimesNoLayout_id, BC.Value.mapOptLifetimes_id] at h
    · intro α hα
      rcases α with _ | (a | b)
      · obtain ⟨_, hα⟩ := hα
        exact hα.elim
      · obtain ⟨_, ha⟩ := hα
        rw [substEmptyLft, ← BC.LftVar.ofOpt_some, BC.LftVar.mapFree_ofOpt,
          BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt]
        show BC.LftVar.ofOpt ((killOptFree Γ (some a)).map (fun a => a)) = _
        rw [killOptFree_live ha]
        rfl
      · rfl
    · intro α e hα he
      rcases hα with rfl | ⟨a, rfl, ha⟩
      · left
        rcases he with rfl | ⟨-, rfl⟩
        · rw [← BC.LftVar.ofOpt_none, BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt,
            BC.LftVar.mapFree_ofOpt]
          show BC.LftVar.ofOpt ((killOptFree Γ none).map (fun a => a)) = _
          rw [killOptFree_none]
          rfl
        · rw [← BC.LftVar.ofOpt_some, BC.LftVar.mapFree_ofOpt, ← BC.LftVar.ofOpt_none,
            BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt]
          show BC.LftVar.ofOpt ((killOptFree Γ (some γ)).map (fun a => a)) = _
          rw [killOptFree_dead hγd]
          rfl
      · obtain ⟨_, ha⟩ := ha
        rcases he with rfl | ⟨hn, -⟩
        · left
          rw [← BC.LftVar.ofOpt_some, BC.LftVar.mapFree_ofOpt, BC.LftVar.mapFree_ofOpt,
            BC.LftVar.mapFree_ofOpt]
          show BC.LftVar.ofOpt ((killOptFree Γ (some a)).map (fun a => a)) = _
          rw [killOptFree_live ha]
          rfl
        · cases hn
  refine ⟨τ.mapOptLifetimes m, hinst, BC.Value.wellFormed_mapOptLifetimes hD m (hw τ hmem),
    fun hm => moveable_live_transport hlive (fun a => a) (hmove j τ hj hm), fun hf => ?_⟩
  exact forgettable_live_transport hD (hw τ hmem) hlive (fun a => a)
    (fun c hc => .assum (Finset.mem_union_left _ hc)) (hforget j τ hj hf)

open Classical in
/-- **Use of `FnPtrFresh`** (`Eval-CallPtr`): in a context where `γ` is live and
    below every live lifetime, some well-formed `γ`-instances of the type
    arguments satisfy the move and forget clauses. The fresh lifetime of the
    condition is renamed into `γ`. -/
theorem FnPtrFresh.below {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value} {γ : Lifetime}
    (hbelow : ∀ l, BC.LftLive Γ l → BC.LftLe Γ (some γ) (some l))
    (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hfresh : FnPtrFresh D δ Γ f_d τs) :
    ∀ j τ_j, τs[j]? = some τ_j → ∃ τ'_j,
      EmptyInst γ τ_j τ'_j ∧ BC.Value.WellFormed D δ τ'_j ∧
      (f_d.moveClause j = true → τ'_j.isMoveable D δ) ∧
      (f_d.forgetClause j = true → BC.Forgettable D δ Γ ∅ false τ'_j) := by
  intro j τ hj
  have hmem : τ ∈ τs := List.mem_of_getElem? hj
  obtain ⟨γ₁, hγ₁⟩ := Γ.exists_fresh
  have hγ₁' : γ₁ ∉ Γ.live := BC.LftCtx.fresh_iff.mp hγ₁
  obtain ⟨τ₁, hinst, hw₁, hmove, hforget⟩ := hfresh γ₁ hγ₁ j τ hj
  let σ : Lifetime → Lifetime := fun a => if a = γ₁ then γ else a
  have hσl : ∀ {a}, BC.LftLive Γ a → σ a = a :=
    fun {a} ha => if_neg (fun he : a = γ₁ => hγ₁' (he ▸ ha))
  have h := emptyInst_transport (Γt := Γ) hD (fun α => α) (fun α => α) σ (hv τ hmem) (if_pos rfl)
    rfl ?_ (fun a ha => Or.inl (congrArg some (hσl ha).symm)) ?_ hinst hw₁ hmove hforget
  · rwa [BC.Value.mapOptLifetimesNoLayout_id, BC.Value.mapOptLifetimes_id] at h
  · intro o ho
    cases o with
    | none => exact if_pos rfl
    | some a => exact hσl ho
  · intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · have ha : BC.LftLive Γ c.shorter := (Γ.liveValid c hc).1
      have hb : BC.LftLive Γ c.longer := (Γ.liveValid c hc).2
      rw [hσl ha, hσl hb]
      exact .assum hc
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      show BC.LftLe _ (some (σ γ₁)) (some (σ l))
      rw [show σ γ₁ = γ from if_pos rfl, hσl hl]
      exact hbelow l hl

end BorrowCheck.LLBCA

end
