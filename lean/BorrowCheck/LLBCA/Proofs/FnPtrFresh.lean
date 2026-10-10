/-
  BorrowCheck.LLBCA.Proofs.FnPtrFresh — the move and forget clauses of a
  function pointer instantiated with a fresh lifetime.

  The last (*) condition of the function-pointer well-formedness
  (`doc/Proofs/llbca.typ`, § Function pointers) states the move and forget
  clauses of the callee for the type arguments `{∅ ↦ γ}(τ_j)`, in the context
  extended with a fresh lifetime `γ` placed below every live lifetime. This
  file packages that condition (`FnPtrFresh`) and the lemmas establishing,
  preserving and using it:

  * `FnPtrFresh.of_live`: establishment at `Rv-FnPtr`, from the BC premises;
  * `FnPtrFresh.transport`: the generic preservation lemma, instantiated by
    `FnPtrFresh.endDead` (context weakening and lifetime ending, where the
    killed lifetimes are mapped to the fresh lifetime) and
    `FnPtrFresh.substLifetimes` (lifetime renaming);
  * `FnPtrFresh.below`: the use at `Eval-CallPtr`, where the fresh lifetime of
    the condition is renamed into the lifetime `γ` of the call.

  The transport goes through `forgettable_fresh_transport`: the layout
  annotations are first normalized (`KillRel` relates types up to their layout
  annotations), the lifetimes are then renamed by `BC.Forgettable.mapLive`, and
  the layout annotations of the target are restored.
-/
module

public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.WellFormed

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
private theorem LftLe.freshBelow_or_dead {Γ : LftCtx} {γ : Lifetime} {α β : Option Lifetime}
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
private theorem killOpt_self_morphism (Ξ : LftCtx) : LftMorphism Ξ.killOpt Ξ Ξ := by
  have hdead : ∀ {α}, BC.LftDead Ξ α → Ξ.killOpt α = none := by
    intro α hd
    cases hd with
    | empty => rfl
    | mem hn => simp only [BC.LftCtx.killOpt, if_neg (show ¬ BC.LftLive Ξ _ from hn)]
  refine ⟨rfl, ?_, fun hd => by rw [hdead hd]; exact .empty⟩
  intro α β h
  by_cases hα : BC.LftDead Ξ α
  · rw [hdead hα]
    exact .deadLe .empty
  · cases α with
    | none => exact absurd .empty hα
    | some a =>
        have ha : BC.LftLive Ξ a := by
          by_contra hn
          exact hα (.mem hn)
        cases β with
        | none => exact absurd ((BC.LftDead.empty).leDead h) hα
        | some b =>
            have hb : BC.LftLive Ξ b := by
              by_contra hn
              exact hα ((BC.LftDead.mem hn).leDead h)
            simp only [BC.LftCtx.killOpt, if_pos ha, if_pos hb]
            exact h

/-- **Forgettability across a lifetime renaming, up to layout annotations.**
    The source type is the image of `τ` by `s`, forgettable in `Ξ`; the
    target is the image of `τ` by `g` outside its layout annotations followed
    by `h` everywhere, in `Γt`. On the lifetimes of `τ` outside its layout
    annotations (those satisfying `P`), the target map is `s` followed by `σ`;
    `σ` must send the constraints of `Ξ` to orderings of `Γt`. -/
private theorem forgettable_fresh_transport {D : BC.DeclCtx} (hD : D.WellFormed)
    {δ : BC.TyVarCtx} {P : Option Lifetime → Prop} {Ξ Γt : LftCtx} {τ : BC.Value}
    (hw : τ.WellFormed D δ) (hP : τ.LftsSat P)
    (s : Option Lifetime → Option Lifetime) (σ : Lifetime → Lifetime)
    (g h : Option Lifetime → Option Lifetime)
    (hs : ∀ α a, P α → s α = some a → BC.LftLive Ξ a)
    (hc : ∀ c ∈ Ξ.constraints, BC.LftLe Γt (some (σ c.shorter)) (some (σ c.longer)))
    (hgh : ∀ α, P α → (s α).map σ = h (g α))
    (hlive : ∀ α a, P α → h (g α) = some a → BC.LftLive Γt a)
    (hF : BC.Forgettable D δ Ξ ∅ false (τ.mapOptLifetimes s)) :
    BC.Forgettable D δ Γt ∅ false ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes h) := by
  have hwm : ∀ k, (τ.mapOptLifetimes k).WellFormed D δ := fun k =>
    (BC.Compat.wellFormed_iff hD (BC.Value.compat_mapOptLifetimes hD k hw)).mp hw
  have hwt : ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes h).WellFormed D δ := by
    have hw' := (BC.Compat.wellFormed_iff hD
      (BC.Value.compat_mapOptLifetimesNoLayout hD g hw)).mp hw
    exact (BC.Compat.wellFormed_iff hD (BC.Value.compat_mapOptLifetimes hD h hw')).mp hw'
  -- normalize the layout annotations of the source: their dead lifetimes become `∅`
  let s₁ : Option Lifetime → Option Lifetime := fun α => Ξ.killOpt (s α)
  have hr₁ : BC.KillRel Ξ (τ.mapOptLifetimes s) (τ.mapOptLifetimes s₁) := by
    have hr := BC.killRel_mapOpt (Ξ := Ξ) (P := P) (f := s) (g := fun α => α) (h := s₁)
      (fun _ _ => rfl) τ hP
    rwa [BC.Value.mapOptLifetimesNoLayout_id] at hr
  have hF₁ : BC.Forgettable D δ Ξ ∅ false (τ.mapOptLifetimes s₁) := by
    have hm := forgettable_morphism hD hF Ξ (killOpt_self_morphism Ξ) (hwm s) (hwm s₁) hr₁
    rwa [Finset.image_empty] at hm
  -- rename the lifetimes, which are now all live in `Ξ`
  have hs₁ : ∀ α a, s₁ α = some a → BC.LftLive Ξ a := by
    intro α a he
    cases hsα : s α with
    | none => simp only [s₁, hsα, BC.LftCtx.killOpt_none, reduceCtorEq] at he
    | some b =>
        by_cases hb : BC.LftLive Ξ b
        · simp only [s₁, hsα, BC.LftCtx.killOpt, if_pos hb, Option.some.injEq] at he
          exact he ▸ hb
        · simp only [s₁, hsα, BC.LftCtx.killOpt, if_neg hb, reduceCtorEq] at he
  have hF₂ := BC.Forgettable.mapLive hD s₁ σ hs₁ hc (hwm s₁).arityOk hF₁
  -- restore the layout annotations of the target
  have hr₃ : BC.KillRel Γt (τ.mapOptLifetimes (fun α => (s₁ α).map σ))
      ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes h) := by
    refine BC.killRel_mapOpt (P := P) (fun α hα => ?_) τ hP
    cases hsα : s α with
    | none =>
        have he := hgh α hα
        rw [hsα] at he
        simp only [s₁, hsα, BC.LftCtx.killOpt_none, Option.map_none]
        exact he
    | some a =>
        have ha : BC.LftLive Ξ a := hs α a hα hsα
        have he := hgh α hα
        rw [hsα, Option.map_some] at he
        have hσ : BC.LftLive Γt (σ a) := hlive α (σ a) hα he.symm
        simp only [s₁, hsα, BC.LftCtx.killOpt, if_pos ha, Option.map_some, if_pos hσ]
        exact he
  have hm := forgettable_morphism hD hF₂ Γt (killOpt_self_morphism Γt) (hwm _) hwt hr₃
  rwa [Finset.image_empty] at hm

/-- The move and forget clauses of `f_d` for the type arguments `{∅ ↦ γ}(τ_j)`,
    in `Γ.freshBelow γ`, for every fresh `γ`: the last (*) condition of the
    function-pointer well-formedness (`doc/Proofs/llbca.typ`, § Function
    pointers). Proof-side packaging. -/
def FnPtrFresh (D : BC.DeclCtx) (δ : BC.TyVarCtx) (Γ : LftCtx) (f_d : BC.FunDecl)
    (τs : List BC.Value) : Prop :=
  ∀ γ, Γ.fresh γ → ∀ j τ_j, τs[j]? = some τ_j →
    (f_d.moveClause j = true → (τ_j.substEmpty γ).isMoveable D δ) ∧
    (f_d.forgetClause j = true →
      BC.Forgettable D δ (Γ.freshBelow γ) ∅ false (τ_j.substEmpty γ))

/-- The `∅ ↦ γ` map on optional lifetimes. -/
private theorem substEmpty_eq {γ : Lifetime} {τ : BC.Value} :
    τ.substEmpty γ = τ.mapOptLifetimes (fun α => some (BC.Lifetime.substEmpty γ α)) := rfl

/-- **Generic preservation of `FnPtrFresh`.** The type arguments `τs`, valid in
    `Γ`, become `τs.map T`. For every lifetime `γ` fresh for the new context
    `Γ'` and every lifetime `γ₁` fresh for `Γ`, the instantiated target
    `{∅ ↦ γ}(T τ)` must be a lifetime image of `τ` which agrees, outside the
    layout annotations, with `{∅ ↦ γ₁}(τ)` followed by a map `σ` sending the
    constraints of `Γ.freshBelow γ₁` to orderings of `Γ'.freshBelow γ`. -/
private theorem FnPtrFresh.transport {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ Γ' : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value} (T : BC.Value → BC.Value)
    (hw : ∀ τ ∈ τs, τ.WellFormed D δ) (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (H : ∀ γ, Γ'.fresh γ → ∀ γ₁, Γ.fresh γ₁ →
      ∃ (σ : Lifetime → Lifetime) (g h : Option Lifetime → Option Lifetime),
        (∀ τ ∈ τs, (T τ).substEmpty γ = (τ.mapOptLifetimesNoLayout g).mapOptLifetimes h) ∧
        (∀ c ∈ (Γ.freshBelow γ₁).constraints,
          BC.LftLe (Γ'.freshBelow γ) (some (σ c.shorter)) (some (σ c.longer))) ∧
        (∀ α, BC.LftLiveOpt Γ α →
          some (σ (BC.Lifetime.substEmpty γ₁ α)) = h (g α) ∧
          ∀ a, h (g α) = some a → BC.LftLive (Γ'.freshBelow γ) a))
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
      obtain ⟨σ, g, h, heq, hc, hgh⟩ := H γ hγ γ₁ hγ₁
      have hP := BC.Value.AllValidLifetimes.lftsSat (hv τ hmem)
      obtain ⟨hmove, hforget⟩ := hfresh γ₁ hγ₁ j τ hτ₀
      rw [heq τ hmem]
      refine ⟨fun hm => ?_, fun hf => ?_⟩
      · refine BC.Value.isMoveable_mapOpt_transport (P := BC.LftLiveOpt Γ)
          (fun α hα => ?_) τ hP (by rw [← substEmpty_eq]; exact hmove hm)
        rw [← (hgh α hα).1]
        simp
      · refine forgettable_fresh_transport hD (hw τ hmem) hP
          (fun α => some (BC.Lifetime.substEmpty γ₁ α)) σ g h ?_ hc
          (fun α hα => (hgh α hα).1) (fun α a hα => (hgh α hα).2 a) (hforget hf)
        intro α a hα he
        simp only [Option.some.injEq] at he
        subst he
        cases α with
        | none => exact Finset.mem_insert_self _ _
        | some b => exact Finset.mem_insert_of_mem hα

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
    (hw : ∀ τ ∈ τs, τ.WellFormed D δ) (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hfresh : FnPtrFresh D δ Γ f_d τs) :
    FnPtrFresh D δ Γ' f_d (τs.map (BC.Value.endDeadLifetimes Γ')) := by
  refine FnPtrFresh.transport hD _ hw hv ?_ hfresh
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
  refine ⟨σ, fun α => if BC.LftDead Γ' α then none else α,
    fun α => some (BC.Lifetime.substEmpty γ α), fun τ _ => rfl, ?_, ?_⟩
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
  · intro α hα
    cases α with
    | none =>
        simp only [BC.Lifetime.substEmpty, Option.getD_none, if_pos BC.LftDead.empty]
        exact ⟨congrArg some (hK (Or.inl rfl)), fun a he => by
          simp only [Option.some.injEq] at he
          exact he ▸ Finset.mem_insert_self _ _⟩
    | some a =>
        have ha : BC.LftLive Γ a := hα
        by_cases ha' : BC.LftLive Γ' a
        · have hnd : ¬ BC.LftDead Γ' (some a) := fun hd => hd.not_live ha'
          simp only [BC.Lifetime.substEmpty, Option.getD_some, if_neg hnd]
          exact ⟨congrArg some (hlive' ha ha'), fun b he => by
            simp only [Option.some.injEq] at he
            exact he ▸ Finset.mem_insert_of_mem ha'⟩
        · simp only [BC.Lifetime.substEmpty, Option.getD_some, if_pos (BC.LftDead.mem ha'),
            Option.getD_none]
          exact ⟨congrArg some (hdead' ha ha'), fun b he => by
            simp only [Option.some.injEq] at he
            exact he ▸ Finset.mem_insert_self _ _⟩

open Classical in
/-- **`FnPtrFresh` across a lifetime renaming.** The renaming `σ₀` sends live
    lifetimes of `Γ` to live lifetimes of `Γ'` and the constraints of `Γ` to
    orderings of `Γ'`; the fresh lifetime of the source is mapped to the fresh
    lifetime of the target. -/
theorem FnPtrFresh.substLifetimes {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ Γ' : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value} (σ₀ : Lifetime → Lifetime)
    (hlive : ∀ a, BC.LftLive Γ a → BC.LftLive Γ' (σ₀ a))
    (hle : ∀ c ∈ Γ.constraints, BC.LftLe Γ' (some (σ₀ c.shorter)) (some (σ₀ c.longer)))
    (hw : ∀ τ ∈ τs, τ.WellFormed D δ) (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hfresh : FnPtrFresh D δ Γ f_d τs) :
    FnPtrFresh D δ Γ' f_d (τs.map (BC.Value.substLifetimes σ₀)) := by
  refine FnPtrFresh.transport hD _ hw hv ?_ hfresh
  intro γ _ γ₁ hγ₁
  have hγ₁' : γ₁ ∉ Γ.live := BC.LftCtx.fresh_iff.mp hγ₁
  let σ : Lifetime → Lifetime := fun a => if a = γ₁ then γ else σ₀ a
  have hσl : ∀ {a}, BC.LftLive Γ a → σ a = σ₀ a :=
    fun {a} ha => if_neg (fun he : a = γ₁ => hγ₁' (he ▸ ha))
  refine ⟨σ, fun α => α, fun α => some (BC.Lifetime.substEmpty γ (α.map σ₀)), ?_, ?_, ?_⟩
  · intro τ _
    rw [BC.Value.mapOptLifetimesNoLayout_id, substEmpty_eq,
      BC.Value.substLifetimes_eq_mapOpt, BC.Value.mapOptLifetimes_comp]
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
  · intro α hα
    cases α with
    | none =>
        have h1 : σ (BC.Lifetime.substEmpty γ₁ none) = γ := if_pos rfl
        refine ⟨by rw [h1]; rfl, fun a he => ?_⟩
        simp only [BC.Lifetime.substEmpty, Option.getD_none, Option.map_none,
          Option.some.injEq] at he
        exact he ▸ Finset.mem_insert_self _ _
    | some a =>
        have ha : BC.LftLive Γ a := hα
        simp only [BC.Lifetime.substEmpty, Option.getD_some, Option.map_some]
        exact ⟨congrArg some (hσl ha), fun b he => by
          simp only [Option.some.injEq] at he
          exact he ▸ Finset.mem_insert_of_mem (hlive a ha)⟩

/-- **Establishment of `FnPtrFresh`** (`Rv-FnPtr`): type arguments whose
    lifetimes are all live, and which satisfy the move and forget clauses in
    `Γ`, satisfy them after `∅ ↦ γ` for every fresh `γ` (`∅` does not occur
    outside their layout annotations). -/
theorem FnPtrFresh.of_live {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value}
    (hw : ∀ τ ∈ τs, τ.WellFormed D δ) (hl : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ)
    (hmove : ∀ j τ_j, τs[j]? = some τ_j → f_d.moveClause j = true → τ_j.isMoveable D δ)
    (hforget : ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      BC.Forgettable D δ Γ ∅ false τ_j) :
    FnPtrFresh D δ Γ f_d τs := by
  intro γ _ j τ hj
  have hmem : τ ∈ τs := List.mem_of_getElem? hj
  have hP := BC.Value.AllLiveLifetimes.lftsSat (hl τ hmem)
  have he : τ.substEmpty γ = (τ.mapOptLifetimesNoLayout (fun α => α)).mapOptLifetimes
      (fun α => some (BC.Lifetime.substEmpty γ α)) := by
    rw [BC.Value.mapOptLifetimesNoLayout_id, substEmpty_eq]
  rw [he]
  refine ⟨fun hm => ?_, fun hf => ?_⟩
  · refine BC.Value.isMoveable_mapOpt_transport (P := BC.LftLiveNonempty Γ)
      (f := fun α => α) (fun α hα => ?_) τ hP
      (by rw [BC.Value.mapOptLifetimes_id]; exact hmove j τ hj hm)
    cases α with
    | none => exact hα.elim
    | some a => simp
  · refine forgettable_fresh_transport hD (hw τ hmem) hP (fun α => α) id _ _ ?_ ?_ ?_ ?_
      (by rw [BC.Value.mapOptLifetimes_id]; exact hforget j τ hj hf)
    · intro α a hα he
      subst he
      exact hα
    · intro c hc
      exact .assum (Finset.mem_union_left _ hc)
    · intro α hα
      cases α with
      | none => exact hα.elim
      | some a => rfl
    · intro α a hα he
      cases α with
      | none => exact hα.elim
      | some b =>
          simp only [BC.Lifetime.substEmpty, Option.getD_some, Option.some.injEq] at he
          exact he ▸ Finset.mem_insert_of_mem hα

open Classical in
/-- **Use of `FnPtrFresh`** (`Eval-CallPtr`): in a context where `γ` is live and
    below every live lifetime, the move and forget clauses hold for the type
    arguments `{∅ ↦ γ}(τ_j)`. The fresh lifetime of the condition is renamed
    into `γ`. -/
theorem FnPtrFresh.below {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {Γ : LftCtx} {f_d : BC.FunDecl} {τs : List BC.Value} {γ : Lifetime}
    (hγ : BC.LftLive Γ γ) (hbelow : ∀ l, BC.LftLive Γ l → BC.LftLe Γ (some γ) (some l))
    (hw : ∀ τ ∈ τs, τ.WellFormed D δ) (hv : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hfresh : FnPtrFresh D δ Γ f_d τs) :
    ∀ j τ_j, τs[j]? = some τ_j →
      (f_d.moveClause j = true → (τ_j.substEmpty γ).isMoveable D δ) ∧
      (f_d.forgetClause j = true → BC.Forgettable D δ Γ ∅ false (τ_j.substEmpty γ)) := by
  intro j τ hj
  have hmem : τ ∈ τs := List.mem_of_getElem? hj
  have hP := BC.Value.AllValidLifetimes.lftsSat (hv τ hmem)
  obtain ⟨γ₁, hγ₁⟩ := Γ.exists_fresh
  have hγ₁' : γ₁ ∉ Γ.live := BC.LftCtx.fresh_iff.mp hγ₁
  obtain ⟨hmove, hforget⟩ := hfresh γ₁ hγ₁ j τ hj
  let σ : Lifetime → Lifetime := fun a => if a = γ₁ then γ else a
  have hσl : ∀ {a}, BC.LftLive Γ a → σ a = a :=
    fun {a} ha => if_neg (fun he : a = γ₁ => hγ₁' (he ▸ ha))
  have he : τ.substEmpty γ = (τ.mapOptLifetimesNoLayout (fun α => α)).mapOptLifetimes
      (fun α => some (BC.Lifetime.substEmpty γ α)) := by
    rw [BC.Value.mapOptLifetimesNoLayout_id, substEmpty_eq]
  have hgh : ∀ α, BC.LftLiveOpt Γ α →
      (some (BC.Lifetime.substEmpty γ₁ α)).map σ = some (BC.Lifetime.substEmpty γ α) := by
    intro α hα
    cases α with
    | none =>
        have h1 : σ (BC.Lifetime.substEmpty γ₁ none) = γ := if_pos rfl
        rw [Option.map_some, h1]
        rfl
    | some a =>
        simp only [BC.Lifetime.substEmpty, Option.getD_some, Option.map_some]
        exact congrArg some (hσl hα)
  rw [he]
  refine ⟨fun hm => ?_, fun hf => ?_⟩
  · refine BC.Value.isMoveable_mapOpt_transport (P := BC.LftLiveOpt Γ)
      (fun α _ => ?_) τ hP (by rw [← substEmpty_eq]; exact hmove hm)
    simp
  · refine forgettable_fresh_transport hD (hw τ hmem) hP
      (fun α => some (BC.Lifetime.substEmpty γ₁ α)) σ _ _ ?_ ?_ hgh ?_ (hforget hf)
    · intro α a hα he
      simp only [Option.some.injEq] at he
      subst he
      cases α with
      | none => exact Finset.mem_insert_self _ _
      | some b => exact Finset.mem_insert_of_mem hα
    · intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · rw [hσl (Γ.liveValid c hc).1, hσl (Γ.liveValid c hc).2]
        exact .assum hc
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
        show BC.LftLe _ (some (σ γ₁)) (some (σ l))
        rw [show σ γ₁ = γ from if_pos rfl, hσl hl]
        exact hbelow l hl
    · intro α a hα he
      cases α with
      | none =>
          simp only [BC.Lifetime.substEmpty, Option.getD_none, Option.some.injEq] at he
          exact he ▸ hγ
      | some b =>
          simp only [BC.Lifetime.substEmpty, Option.getD_some, Option.some.injEq] at he
          exact he ▸ hα

end BorrowCheck.LLBCA

end
