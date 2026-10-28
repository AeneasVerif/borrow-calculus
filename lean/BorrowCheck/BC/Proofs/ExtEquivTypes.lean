/-
  BorrowCheck.BC.Proofs.ExtEquivTypes — extended subtyping between two instances of a type
  whose lifetimes are pointwise equivalent.

  Two images `τ.mapOptLifetimes g₁` and `τ.mapOptLifetimes g₂` of a well-formed type `τ`, whose
  lifetimes outside the layout annotations are sent to pointwise equivalent, non-forbidden
  lifetimes, are related by extended subtyping in every mode, in any context binding nothing
  (`ExtSubtype.of_mapOpt_equiv`). The relaxed-View cases of `ExtSubtype.mono_gen` use it to
  re-anchor field types instantiated at equivalent lifetimes in a context with forbidden
  lifetimes. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtCollapse
public import BorrowCheck.BC.Proofs.FnPtrRStable
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.HR.Ctx

@[expose] public section

namespace BorrowCheck.BC

/-- Equivalent lifetimes are comparable at every variance. -/
theorem LftComp.of_lftEq {Γ : LftCtx} {a b : Option Lifetime} (h : LftEq Γ a b) :
    ∀ p : Variance, LftComp Γ p a b
  | .covariant => h.2
  | .contravariant => h.1
  | .invariant => h

/-- The free lifetime of a mapped lifetime comes from the image of `∅` or of a free lifetime. -/
theorem LftVar.mem_freeLifetimes_mapFree {g : Option Lifetime → Option Lifetime}
    {α : Option LftVar} {x : Lifetime} (h : x ∈ LftVar.freeLifetimes (LftVar.mapFree g α)) :
    g none = some x ∨ ∃ y ∈ LftVar.freeLifetimes α, g (some y) = some x := by
  rcases α with _ | ⟨y⟩ | b
  · left
    rcases hg : g none with _ | z
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at h
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at h
      rw [h]
  · right
    refine ⟨y, by simp [LftVar.freeLifetimes, LftVar.toFree?], ?_⟩
    rcases hg : g (some y) with _ | z
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at h
    · simp [LftVar.mapFree, hg, LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at h
      rw [h]
  · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at h

/-- The lifetimes of mapped constraints come from the image of `∅` or of their lifetimes. -/
theorem LftVarConstraint.mem_lifetimes_mapFree {g : Option Lifetime → Option Lifetime}
    {C : List LftVarConstraint} {x : Lifetime}
    (h : x ∈ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C)) :
    g none = some x ∨ ∃ y ∈ LftVarConstraint.lifetimes C, g (some y) = some x := by
  obtain ⟨c, hc, hx⟩ := LftVarConstraint.mem_lifetimes_iff.mp h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rcases hx with hx | hx
  · rcases LftVar.mem_freeLifetimes_mapFree hx with h₀ | ⟨y, hy, hg⟩
    · exact .inl h₀
    · exact .inr ⟨y, LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, .inl hy⟩, hg⟩
  · rcases LftVar.mem_freeLifetimes_mapFree hx with h₀ | ⟨y, hy, hg⟩
    · exact .inl h₀
    · exact .inr ⟨y, LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, .inr hy⟩, hg⟩

/-- **The lifetimes of a mapped type** (outside the layout annotations) come from the image of
    `∅` or of its lifetimes. -/
theorem Value.mem_lifetimes_mapOpt (g : Option Lifetime → Option Lifetime) :
    ∀ (τ : Value) {x : Lifetime}, x ∈ (τ.mapOptLifetimes g).lifetimes →
      g none = some x ∨ ∃ y ∈ τ.lifetimes, g (some y) = some x := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ {x : Lifetime},
      x ∈ (τ.mapOptLifetimes g).lifetimes →
        g none = some x ∨ ∃ y ∈ τ.lifetimes, g (some y) = some x) →
      ∀ {x : Lifetime}, x ∈ (τs.map (Value.mapOptLifetimes g)).foldl
          (fun acc τ => acc ∪ τ.lifetimes) ∅ →
        g none = some x ∨ ∃ y ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅,
          g (some y) = some x := by
    intro τs ih x hx
    rcases Values.mem_foldl_lifetimes_iff.mp hx with hx | ⟨τ', hτ', hx⟩
    · simp at hx
    · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      rcases ih τ hτ hx with h₀ | ⟨y, hy, hg⟩
      · exact .inl h₀
      · exact .inr ⟨y, Values.mem_foldl_lifetimes_iff.mpr (.inr ⟨τ, hτ, hy⟩), hg⟩
  have hlft : ∀ (α : Option LftVar) (S : Finset Lifetime), LftVar.freeLifetimes α ⊆ S →
      ∀ {x : Lifetime}, x ∈ LftVar.freeLifetimes (LftVar.mapFree g α) →
        g none = some x ∨ ∃ y ∈ S, g (some y) = some x := by
    intro α S hS x hx
    rcases LftVar.mem_freeLifetimes_mapFree hx with h₀ | ⟨y, hy, hg⟩
    · exact .inl h₀
    · exact .inr ⟨y, hS hy, hg⟩
  have hsub : ∀ {S T : Finset Lifetime} {x : Lifetime},
      (g none = some x ∨ ∃ y ∈ S, g (some y) = some x) → S ⊆ T →
        g none = some x ∨ ∃ y ∈ T, g (some y) = some x := by
    intro S T x h hST
    rcases h with h₀ | ⟨y, hy, hg⟩
    · exact .inl h₀
    · exact .inr ⟨y, hST hy, hg⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro x hx; simp [Value.mapOptLifetimes, Value.lifetimes] at hx
  | var => intro x hx; simp [Value.mapOptLifetimes, Value.lifetimes] at hx
  | symbolic => intro x hx; simp [Value.mapOptLifetimes, Value.lifetimes] at hx
  | bot => intro x hx; simp [Value.mapOptLifetimes, Value.lifetimes] at hx
  | tuple τs ih =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      exact hlist τs ih hx
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact hsub (hlft α _ subset_rfl hx) (fun y hy => by simp [hy])
      · exact hsub (ihp hx) (fun y hy => by simp [hy])
      · exact hsub (ihc hx) (fun y hy => by simp [hy])
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      simp only [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hsub (hlft α _ subset_rfl hx) (fun y hy => by simp [hy])
      · exact hsub (ih hx) (fun y hy => by simp [hy])
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      simp only [Finset.mem_union] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · exact hsub (hlft α _ subset_rfl hx) (fun y hy => by simp [hy])
      · exact hsub (ihp hx) (fun y hy => by simp [hy])
      · exact hsub (hlft β _ subset_rfl hx) (fun y hy => by simp [hy])
      · exact hsub (ihf hx) (fun y hy => by simp [hy])
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      simp only [Finset.mem_union] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact hsub (hlft α _ subset_rfl hx) (fun y hy => by simp [hy])
      · exact hsub (ihp hx) (fun y hy => by simp [hy])
      · exact hsub (ihc hx) (fun y hy => by simp [hy])
      · exact hsub (hlft β _ subset_rfl hx) (fun y hy => by simp [hy])
      · exact hsub (ihf hx) (fun y hy => by simp [hy])
  | box τ ih =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      exact ih hx
  | adt T αs τs ih =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      simp only [Finset.mem_union] at hx
      rcases hx with hx | hx
      · simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨α, hα, rfl⟩, hx⟩ := hx
        have hx' : x ∈ LftVar.freeLifetimes (LftVar.mapFree g α) := by
          simpa [LftVar.freeLifetimes] using hx
        refine hsub (hlft α _ subset_rfl hx') (fun y hy => ?_)
        refine Finset.mem_union_left _ ?_
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hy⟩
      · exact hsub (hlist τs ih hx) (fun y hy => Finset.mem_union_right _ hy)
  | cons T n τs υs _ ihυ =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      exact hlist υs ihυ hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact hsub (LftVarConstraint.mem_lifetimes_mapFree hx) (fun y hy => by simp [hy])
      · exact hsub (hlist τs ihs hx) (fun y hy => by simp [hy])
      · exact hsub (ih hx) (fun y hy => by simp [hy])
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro x hx
      simp only [Value.mapOptLifetimes, Value.lifetimes] at hx ⊢
      simp only [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact hsub (ih₀ hx) (fun y hy => by simp [hy])
      · exact hsub (ih₁ hx) (fun y hy => by simp [hy])

/-- Two images of a well-formed type are compatible. -/
theorem Compat.mapOpt_pair {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {u : Value}
    (hw : u.WellFormed D Δ) (g₁ g₂ : Option Lifetime → Option Lifetime) :
    Compat D (u.mapOptLifetimes g₁) (u.mapOptLifetimes g₂) := by
  obtain ⟨hc, hl⟩ := Value.WellFormed.iff_closed_L.mp hw
  exact Compat.ofShapeRec (Δ := Δ) ((Value.WellFormedL.mapOptLifetimes_iff hD u g₁ hc).mpr hl)
    ((Value.WellFormedL.mapOptLifetimes_iff hD u g₂ hc).mpr hl)
    ((Value.closedIn_mapOptLifetimes_iff g₁ u).mpr hc)
    ((Value.closedIn_mapOptLifetimes_iff g₂ u).mpr hc)
    (by rw [Value.shape_mapOptLifetimes, Value.shape_mapOptLifetimes])

/-- Variance-indexed extended subtyping from both directions. -/
theorem ExtSubtypeV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : ExtSubtypeMode}
    {τ τ' : Value} (h₁ : ExtSubtype D Δ Γ ∅ m τ τ') (h₂ : ExtSubtype D Δ Γ ∅ m τ' τ) :
    ∀ p : Variance, ExtSubtypeV D Δ Γ m p τ τ'
  | .covariant => .covariant h₁
  | .contravariant => .contravariant h₂
  | .invariant => .invariant h₁ h₂

/-- The maps `g₁` and `g₂` send `∅` and every lifetime of `S` to equivalent lifetimes of `Γ`,
    none of them forbidden. Proof-only. -/
def ExtLftCtx.EquivOn (Γ : ExtLftCtx) (S : Finset Lifetime)
    (g₁ g₂ : Option Lifetime → Option Lifetime) : Prop :=
  ∀ x, (x = none ∨ ∃ a ∈ S, x = some a) →
    LftEq Γ.ctx (g₁ x) (g₂ x) ∧ Γ.NotForbidden (g₁ x) ∧ Γ.NotForbidden (g₂ x)

namespace ExtLftCtx.EquivOn

variable {Γ : ExtLftCtx} {S : Finset Lifetime} {g₁ g₂ : Option Lifetime → Option Lifetime}

theorem symm (h : Γ.EquivOn S g₁ g₂) : Γ.EquivOn S g₂ g₁ := fun x hx =>
  ⟨⟨(h x hx).1.2, (h x hx).1.1⟩, (h x hx).2.2, (h x hx).2.1⟩

theorem mono (h : Γ.EquivOn S g₁ g₂) {S' : Finset Lifetime} (hS : S' ⊆ S) :
    Γ.EquivOn S' g₁ g₂ := by
  intro x hx
  refine h x ?_
  rcases hx with hx | ⟨a, ha, rfl⟩
  · exact .inl hx
  · exact .inr ⟨a, hS ha, rfl⟩

theorem congr (h : Γ.EquivOn S g₁ g₂) {Γ' : ExtLftCtx} (hctx : Γ'.ctx = Γ.ctx)
    (hF : Γ'.forbidden ⊆ Γ.forbidden) : Γ'.EquivOn S g₁ g₂ := fun x hx =>
  ⟨hctx ▸ (h x hx).1, (h x hx).2.1.mono hF, (h x hx).2.2.mono hF⟩

/-- The condition at an optional free lifetime of `S`. -/
theorem lft (h : Γ.EquivOn S g₁ g₂) {a : Option Lifetime}
    (ha : LftVar.freeLifetimes (LftVar.ofOpt a) ⊆ S) :
    LftEq Γ.ctx (g₁ a) (g₂ a) ∧ Γ.NotForbidden (g₁ a) ∧ Γ.NotForbidden (g₂ a) := by
  rcases a with _ | a
  · exact h none (.inl rfl)
  · exact h (some a) (.inr ⟨a, ha (by simp [LftVar.freeLifetimes, LftVar.ofOpt,
      LftVar.toFree?]), rfl⟩)

/-- The image of a type has no forbidden lifetime. -/
theorem noForbidden (h : Γ.EquivOn S g₁ g₂) {τ : Value} (hτ : τ.lifetimes ⊆ S) :
    Γ.NoForbidden (τ.mapOptLifetimes g₁) ∧ Γ.NoForbidden (τ.mapOptLifetimes g₂) := by
  have key : ∀ g : Option Lifetime → Option Lifetime,
      (∀ x, (x = none ∨ ∃ a ∈ S, x = some a) → Γ.NotForbidden (g x)) →
      Γ.NoForbidden (τ.mapOptLifetimes g) := by
    intro g hg
    unfold ExtLftCtx.NoForbidden
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
    rcases Value.mem_lifetimes_mapOpt g τ hy₁ with h₀ | ⟨z, hz, hgz⟩
    · exact hg none (.inl rfl) y h₀ hy₂
    · exact hg (some z) (.inr ⟨z, hτ hz, rfl⟩) y hgz hy₂
  exact ⟨key g₁ fun x hx => (h x hx).2.1, key g₂ fun x hx => (h x hx).2.2⟩

end ExtLftCtx.EquivOn

/-- The lifetimes of an element of a list of types are lifetimes of the list. -/
theorem Values.lifetimes_subset_foldl {τs : List Value} {τ : Value} (hτ : τ ∈ τs) :
    τ.lifetimes ⊆ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  fun _ hy => Values.mem_foldl_lifetimes_iff.mpr (.inr ⟨τ, hτ, hy⟩)

/-! ### Opening the mapped constraints of a function pointer -/

/-- Opening an optional free lifetime keeps it. -/
theorem LftVar.toFree_bind_openLft_ofOpt (x : Option Lifetime) (k : Nat)
    (a : List (Option Lifetime)) :
    LftVar.toFree? ((LftVar.ofOpt x).bind (LftVar.openLft k a)) = x := by
  rcases x with _ | x
  · rfl
  · rfl

/-- An endpoint of a constraint of a function pointer of arity `|β⃗|`, mapped by `h'` then
    `sd` and opened at `β⃗`: either an opening lifetime, independently of `h'`, or the image of
    `∅` or of its free lifetime. -/
theorem LftVar.openMapped_shape (sd : Option Lifetime → Option Lifetime) {βs : List Lifetime}
    {v : Option LftVar} (hv : LftVar.ClosedIn [βs.length] v) :
    (∃ i, ∃ hi : i < βs.length, ∀ h' : Option Lifetime → Option Lifetime,
      LftVar.toFree? ((LftVar.mapFree sd (LftVar.mapFree h' v)).bind
        (LftVar.openLft 0 (βs.map some))) = some βs[i]) ∨
    ∃ y, (y = none ∨ ∃ b ∈ LftVar.freeLifetimes v, y = some b) ∧
      ∀ h' : Option Lifetime → Option Lifetime,
        LftVar.toFree? ((LftVar.mapFree sd (LftVar.mapFree h' v)).bind
          (LftVar.openLft 0 (βs.map some))) = sd (h' y) := by
  rcases v with _ | ⟨b⟩ | ⟨d, i⟩
  · refine .inr ⟨none, .inl rfl, fun h' => ?_⟩
    rw [show LftVar.mapFree h' none = LftVar.ofOpt (h' none) from rfl, LftVar.mapFree_ofOpt]
    exact LftVar.toFree_bind_openLft_ofOpt _ _ _
  · refine .inr ⟨some b, .inr ⟨b, by simp [LftVar.freeLifetimes, LftVar.toFree?], rfl⟩,
      fun h' => ?_⟩
    rw [show LftVar.mapFree h' (some (.free b)) = LftVar.ofOpt (h' (some b)) from rfl,
      LftVar.mapFree_ofOpt]
    exact LftVar.toFree_bind_openLft_ofOpt _ _ _
  · have hd : d = 0 ∧ i < βs.length := by
      rcases d with _ | d
      · simpa [LftVar.ClosedIn] using hv
      · simp [LftVar.ClosedIn] at hv
    obtain ⟨rfl, hi⟩ := hd
    refine .inl ⟨i, hi, fun h' => ?_⟩
    simp [LftVar.mapFree, LftVar.openLft, hi, LftVar.ofOpt, LftVar.toFree?]

/-- Equivalent lifetimes stay equivalent once the dead ones are replaced, in a context where
    the orderings of `Θ` from the lifetimes avoiding `Z` hold. -/
theorem LftEq.substDead_transfer {Θ Θ' : LftCtx} {γ : Lifetime} {P : Option Lifetime → Prop}
    (htr : ∀ {a b : Option Lifetime}, P a → LftLe Θ a b → LftLe Θ' a b)
    {a b : Option Lifetime} (heq : LftEq Θ a b) (ha : P a) (hb : P b) :
    LftEq Θ' (Θ.substDead γ a) (Θ.substDead γ b) := by
  by_cases hd : LftDead Θ a
  · have hdb : LftDead Θ b := hd.leDead heq.2
    simp only [LftCtx.substDead, if_pos hd, if_pos hdb]
    exact ⟨.refl rfl, .refl rfl⟩
  · have hdb : ¬ LftDead Θ b := fun hdb => hd (hdb.leDead heq.1)
    simp only [LftCtx.substDead, if_neg hd, if_neg hdb]
    exact ⟨htr ha heq.1, htr hb heq.2⟩

/-- Opening a mapped component of a function pointer at lifetimes it avoids. -/
theorem Value.openBody_mapOpt_fix {βs : List Lifetime} (h : Option Lifetime → Option Lifetime)
    {u : Value} (hu : ∀ β ∈ βs, β ∉ u.allLifetimes) :
    (u.mapOptLifetimes h).openBody (βs.map some) =
      (u.openLft 0 (βs.map some)).mapOptLifetimes (Lifetime.fixOn βs h) := by
  rw [Value.mapOptLifetimes_openLft, Lifetime.fixOn_map, Value.mapOptLifetimes_fixOn h hu]
  rfl

/-- **Two images of a well-formed type at pointwise equivalent, non-forbidden lifetimes are
    related by extended subtyping**, in every mode, at every enclosing set, in a context
    binding nothing. -/
theorem ExtSubtype.of_mapOpt_equiv {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ (τ : Value), τ.WellFormed D Δ → ∀ (Γ : ExtLftCtx) (Α : LftSet) (m : ExtSubtypeMode)
      (g₁ g₂ : Option Lifetime → Option Lifetime), Γ.exists = ∅ →
      Γ.EquivOn τ.lifetimes g₁ g₂ →
      ExtSubtype D Δ Γ Α m (τ.mapOptLifetimes g₁) (τ.mapOptLifetimes g₂) := by
  intro τ
  induction τ using Value.induct_open with
  | lit l =>
      intro _ Γ Α m g₁ g₂ _ _
      exact .refl (τ := .lit l) (by simp only [Value.mapOptLifetimes])
        (by simp only [Value.mapOptLifetimes]) (by simp [ExtLftCtx.NoForbidden, Value.lifetimes])
  | var a =>
      intro _ Γ Α m g₁ g₂ _ _
      exact .refl (τ := .var a) (by simp only [Value.mapOptLifetimes])
        (by simp only [Value.mapOptLifetimes]) (by simp [ExtLftCtx.NoForbidden, Value.lifetimes])
  | symbolic s l =>
      intro _ Γ Α m g₁ g₂ _ _
      exact .refl (τ := .symbolic s l) (by simp only [Value.mapOptLifetimes])
        (by simp only [Value.mapOptLifetimes])
        (by simp [ExtLftCtx.NoForbidden, Value.lifetimes])
  | tuple τs ih =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.tuple_iff] at hw
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simp) (ExtLftCtx.split_replicate hX τs.length) (by simp)
        (fun i hi => ?_)
      have hi' : i < τs.length := by simpa using hi
      simp only [List.getElem_replicate, List.getElem_map]
      exact ih _ (List.getElem_mem hi') (hw _ (List.getElem_mem hi')) Γ Α m g₁ g₂ hX
        (hE.mono (by simpa only [Value.lifetimes] using
          Values.lifetimes_subset_foldl (List.getElem_mem hi')))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.mutBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists hw.2.2.2
      have hα := hE.lft (a := a) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hE' : Γ.seal.EquivOn _ g₁ g₂ := hE.congr rfl (ExtLftCtx.forbidden_seal Γ).le
      exact .mutBorrow (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) hα.1.2 ⟨hα.2.1, hα.2.2⟩
        (ihp hw.2.1 _ _ _ g₂ g₁ rfl
          (hE'.symm.mono fun y hy => by simp [Value.lifetimes, hy]))
        (ihc hw.2.2.1 _ _ _ g₁ g₂ hX (hE.mono fun y hy => by simp [Value.lifetimes, hy]))
  | shrBorrow α τ ih =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.shrBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists hw.2
      have hα := hE.lft (a := a) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hE' : Γ.seal.EquivOn _ g₁ g₂ := hE.congr rfl (ExtLftCtx.forbidden_seal Γ).le
      exact .shrBorrow (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) hα.1.2 ⟨hα.2.1, hα.2.2⟩
        (ih hw.1 _ _ _ g₁ g₂ rfl (hE'.mono fun y hy => by simp [Value.lifetimes, hy]))
  | mutLoan α τ ih =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.mutLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists hw.2
      have hα := hE.lft (a := a) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hE' : Γ.seal.EquivOn _ g₁ g₂ := hE.congr rfl (ExtLftCtx.forbidden_seal Γ).le
      exact .mutLoan (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) hα.1.1 ⟨hα.2.1, hα.2.2⟩
        (ih hw.1 _ _ _ g₁ g₂ rfl (hE'.mono fun y hy => by simp [Value.lifetimes, hy]))
  | shrLoan α τ ih =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.shrLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists hw.2
      have hα := hE.lft (a := a) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hE' : (Γ.restrict (g₁ a)).EquivOn _ g₁ g₂ :=
        hE.congr rfl (ExtLftCtx.forbidden_restrict Γ _).le
      exact .shrLoan (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) hα.1.1 ⟨hα.2.1, hα.2.2⟩
        (ih hw.1 _ _ _ g₁ g₂ (by simp [ExtLftCtx.restrict, hX])
          (hE'.mono fun y hy => by simp [Value.lifetimes, hy]))
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.resBorrow_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists hw.2.2.2.1
      obtain ⟨b, rfl⟩ := LftVar.LC_nil_exists hw.2.2.2.2
      have hα := hE.lft (a := a) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hβ := hE.lft (a := b) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hE' : Γ.seal.EquivOn _ g₁ g₂ := hE.congr rfl (ExtLftCtx.forbidden_seal Γ).le
      exact .resBorrow (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) hα.1.1 hβ.1.2 ⟨hα.2.1, hα.2.2, hβ.2.1, hβ.2.2⟩
        (ihp hw.2.1 _ _ _ g₁ g₂ rfl (hE'.mono fun y hy => by simp [Value.lifetimes, hy]))
        (ihf hw.2.2.1 _ _ _ g₂ g₁ rfl
          (hE'.symm.mono fun y hy => by simp [Value.lifetimes, hy]))
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.resLoan_iff] at hw
      obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists hw.2.2.2.2.2.1
      obtain ⟨b, rfl⟩ := LftVar.LC_nil_exists hw.2.2.2.2.2.2
      have hα := hE.lft (a := a) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hβ := hE.lft (a := b) (fun y hy => by simp only [Value.lifetimes, Finset.mem_union]; tauto)
      have hE' : Γ.seal.EquivOn _ g₁ g₂ := hE.congr rfl (ExtLftCtx.forbidden_seal Γ).le
      exact .resLoan (by simp [Value.mapOptLifetimes]) (by simp [Value.mapOptLifetimes]) hα.1.2 hβ.1.1 ⟨hα.2.1, hα.2.2, hβ.2.1, hβ.2.2⟩
        (ihp hw.2.2.1 _ _ _ g₂ g₁ rfl
          (hE'.symm.mono fun y hy => by simp [Value.lifetimes, hy]))
        (ihc hw.2.2.2.1 _ _ _ g₁ g₂ hX (hE.mono fun y hy => by simp [Value.lifetimes, hy]))
        (ihf hw.2.2.2.2.1 _ _ _ g₁ g₂ rfl
          (hE'.mono fun y hy => by simp [Value.lifetimes, hy]))
  | box τ ih =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.box_iff] at hw
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (ih hw _ _ _ g₁ g₂ hX (by simpa only [Value.lifetimes] using hE))
  | bot τ _ =>
      intro hw Γ Α m g₁ g₂ _ _
      rw [Value.WellFormed.bot_iff] at hw
      simp only [Value.mapOptLifetimes]
      exact .bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.mapOpt_pair hD hw g₁ g₂)))
        (fun _ => ⟨_, rfl⟩)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw Γ Α m g₁ g₂ hX hE
      rw [Value.WellFormed.ifThenElse_iff] at hw
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse rfl rfl
        (ih₀ hw.2.1 _ _ _ g₁ g₂ hX (hE.mono fun y hy => by simp [Value.lifetimes, hy]))
        (ih₁ hw.2.2 _ _ _ g₁ g₂ hX (hE.mono fun y hy => by simp [Value.lifetimes, hy]))
  | adt T αs τs ih =>
      intro hw Γ Α m g₁ g₂ hX hE
      obtain ⟨⟨T_d, hd, hlα, hlτ⟩, hτs, hαs⟩ := Value.WellFormed.adt_iff.mp hw
      obtain ⟨αs₀, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hαs
      have hαlft : ∀ i (hi : i < αs₀.length),
          LftEq Γ.ctx (g₁ αs₀[i]) (g₂ αs₀[i]) ∧ Γ.NotForbidden (g₁ αs₀[i]) ∧
            Γ.NotForbidden (g₂ αs₀[i]) := by
        intro i hi
        refine hE.lft fun y hy => ?_
        simp only [Value.lifetimes]
        refine Finset.mem_union_left _ ?_
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨_, List.mem_map_of_mem (List.getElem_mem hi),
          by simpa [LftVar.freeLifetimes] using hy⟩
      have hτsub : ∀ j (hj : j < τs.length), τs[j].lifetimes ⊆ (Value.adt T
          (αs₀.map LftVar.ofOpt) τs).lifetimes := fun j hj y hy => by
        simp only [Value.lifetimes]
        exact Finset.mem_union_right _ (Values.lifetimes_subset_foldl (List.getElem_mem hj) hy)
      have hE' : Γ.seal.EquivOn _ g₁ g₂ := hE.congr rfl (ExtLftCtx.forbidden_seal Γ).le
      rw [Value.mapOptLifetimes_adt_ofOpt, Value.mapOptLifetimes_adt_ofOpt]
      refine .adt rfl rfl hd (by simp) (by simp) (fun i hi => ?_) (fun i hi => ?_)
        (fun j hj => ?_) (fun j hj => ?_)
      · have hi' : i < αs₀.length := by simpa using hi
        simp only [List.getElem_map]
        exact LftComp.of_lftEq (hαlft i hi').1 _
      · have hi' : i < αs₀.length := by simpa using hi
        simp only [List.getElem_map]
        exact ⟨(hαlft i hi').2.1, (hαlft i hi').2.2⟩
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact hE.noForbidden (hτsub j hj')
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact ExtSubtypeV.of_both
          (ih _ (List.getElem_mem hj') (hτs _ (List.getElem_mem hj')) _ _ _ g₁ g₂ rfl
            (hE'.mono (hτsub j hj')))
          (ih _ (List.getElem_mem hj') (hτs _ (List.getElem_mem hj')) _ _ _ g₂ g₁ rfl
            (hE'.symm.mono (hτsub j hj'))) _
  | cons T n τs υs _ ihυ =>
      intro hw Γ Α m g₁ g₂ hX hE
      obtain ⟨hτs, -, hυs⟩ := Value.WellFormed.cons_iff.mp hw
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp) (fun j hj => ?_) (by simp)
        (ExtLftCtx.split_replicate hX υs.length) (by simp) (fun k hk => ?_)
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact Compat.mapOpt_pair hD (hτs _ (List.getElem_mem hj')) g₁ g₂
      · have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_replicate, List.getElem_map]
        exact ihυ _ (List.getElem_mem hk') (hυs _ (List.getElem_mem hk')) Γ Α m g₁ g₂ hX
          (hE.mono fun y hy => by
            simp only [Value.lifetimes]
            exact Values.lifetimes_subset_foldl (List.getElem_mem hk') hy)
  | fnPtr n C τs τ _ _ ihop =>
      intro hw Γ Α m g₁ g₂ hX hE
      classical
      have hcl : (Value.fnPtr n C τs τ).Closed := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hcl
      -- the images of the relevant lifetimes, to be avoided by the fresh lifetimes
      let Img : Finset Lifetime :=
        (Value.fnPtr n C τs τ).lifetimes.biUnion
          (fun x => (g₁ (some x)).toList.toFinset ∪ (g₂ (some x)).toList.toFinset) ∪
          (g₁ none).toList.toFinset ∪ (g₂ none).toList.toFinset
      have hImg : ∀ y, (y = none ∨ ∃ b ∈ (Value.fnPtr n C τs τ).lifetimes, y = some b) →
          ∀ z, (g₁ y = some z ∨ g₂ y = some z) → z ∈ Img := by
        intro y hy z hz
        rcases hy with rfl | ⟨b, hb, rfl⟩
        · rcases hz with hz | hz
          · simp [Img, hz]
          · simp [Img, hz]
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨b, hb, ?_⟩))
          rcases hz with hz | hz
          · simp [hz]
          · simp [hz]
      obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪
        ((Value.fnPtr n C τs τ).mapOptLifetimes g₁).allLifetimes ∪
        ((Value.fnPtr n C τs τ).mapOptLifetimes g₂).allLifetimes ∪
        (Value.fnPtr n C τs τ).allLifetimes ∪ Img)
      simp only [Finset.mem_union, not_or] at hγ
      obtain ⟨⟨⟨⟨hγΓ, hγ₁⟩, hγ₂⟩, hγt⟩, hγI⟩ := hγ
      obtain ⟨βs, hβlen, hβnd, hβfr⟩ := Lifetime.exists_fresh_list
        ((Γ.seal.freshBelow γ).lifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimes g₁).allLifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimes g₂).allLifetimes ∪
          (Value.fnPtr n C τs τ).allLifetimes ∪ Img ∪ {γ}) n
      have hβ : ∀ β ∈ βs, β ∉ (Γ.seal.freshBelow γ).lifetimes ∧
          β ∉ ((Value.fnPtr n C τs τ).mapOptLifetimes g₁).allLifetimes ∧
          β ∉ ((Value.fnPtr n C τs τ).mapOptLifetimes g₂).allLifetimes ∧
          β ∉ (Value.fnPtr n C τs τ).allLifetimes ∧ β ∉ Img ∧ β ≠ γ := by
        intro β hβm
        have := hβfr β hβm
        simp only [Finset.mem_union, Finset.mem_singleton, not_or] at this
        exact ⟨this.1.1.1.1.1, this.1.1.1.1.2, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
      let sd := Γ.ctx.substDead γ
      let Γ'' : ExtLftCtx := (Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree sd (LftVarConstraint.mapFree g₂ C)))
      obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset (Γ''.lifetimes ∪
        ((Value.fnPtr n C τs τ).mapOptLifetimes g₁).allLifetimes ∪
        ((Value.fnPtr n C τs τ).mapOptLifetimes g₂).allLifetimes ∪ Img ∪ βs.toFinset ∪ {γ})
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hδ
      obtain ⟨⟨⟨⟨⟨hδΓ, hδ₁⟩, hδ₂⟩, hδI⟩, hδβ⟩, hδγ⟩ := hδ
      -- the orderings of `Γ` from lifetimes avoiding `γ`, `β⃗` and `δ` hold in `Γ'''`
      have htr : ∀ {a b : Option Lifetime}, (∀ z, a = some z → z ≠ γ ∧ z ∉ βs ∧ z ≠ δ) →
          LftLe Γ.ctx a b → LftLe (Γ''.freshBelow δ).ctx a b := by
        intro a b ha h
        refine (Ctx.LeExcept.freshBelow_self _ δ).lftLe
          ((Ctx.LeExcept.extend_self _ _).lftLe
            ((Ctx.LeExcept.freshBelow_self Γ.ctx γ).lftLe h ?_) ?_) ?_
        · intro z hz he
          exact (ha z he).1 (Finset.mem_singleton.mp hz)
        · intro z hz he
          exact (ha z he).2.1 (List.mem_toFinset.mp hz)
        · intro z hz he
          exact (ha z he).2.2 (Finset.mem_singleton.mp hz)
      have hX''' : (Γ''.freshBelow δ).exists = ∅ := by
        simp [Γ'', ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      have hF''' : (Γ''.freshBelow δ).forbidden ⊆ Γ.forbidden := by
        intro x hx
        simpa [Γ'', ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal,
          ExtLftCtx.forbidden] using hx
      have hFΓ : ∀ z, z ∈ Γ.forbidden → z ∈ Γ.lifetimes := by
        intro z hz
        simp only [ExtLftCtx.forbidden, hX, Finset.empty_union] at hz
        exact Finset.mem_union_right _ hz
      have hFseal : ∀ z, z ∈ Γ.forbidden → z ∈ (Γ.seal.freshBelow γ).lifetimes := by
        intro z hz
        simp only [ExtLftCtx.lifetimes, ExtLftCtx.freshBelow, ExtLftCtx.seal]
        exact Finset.mem_union_right _ hz
      have hnfγ : (Γ''.freshBelow δ).NotForbidden (some γ) := fun z hz hm => by
        cases hz
        exact hγΓ (hFΓ _ (hF''' hm))
      have hnfβ : ∀ β ∈ βs, (Γ''.freshBelow δ).NotForbidden (some β) := fun β hβm z hz hm => by
        cases hz
        exact (hβ β hβm).1 (hFseal _ (hF''' hm))
      -- the relevant lifetimes stay equivalent once the dead ones are replaced
      have hrel : ∀ y, (y = none ∨ ∃ b ∈ (Value.fnPtr n C τs τ).lifetimes, y = some b) →
          LftEq (Γ''.freshBelow δ).ctx (sd (g₁ y)) (sd (g₂ y)) ∧
            (Γ''.freshBelow δ).NotForbidden (sd (g₁ y)) ∧
            (Γ''.freshBelow δ).NotForbidden (sd (g₂ y)) := by
        intro y hy
        obtain ⟨heq, hnf₁, hnf₂⟩ := hE y hy
        have hav : ∀ (i : Option Lifetime), (g₁ y = i ∨ g₂ y = i) →
            ∀ z, i = some z → z ≠ γ ∧ z ∉ βs ∧ z ≠ δ := by
          intro i hi z hz
          subst hz
          have hzI := hImg y hy z hi
          refine ⟨fun he => hγI (he ▸ hzI), fun hm => (hβ z hm).2.2.2.2.1 hzI,
            fun he => hδI (he ▸ hzI)⟩
        have hnf : ∀ (i : Option Lifetime), Γ.NotForbidden i →
            (Γ''.freshBelow δ).NotForbidden (sd i) := by
          intro i hi
          by_cases hd : LftDead Γ.ctx i
          · simp only [sd, LftCtx.substDead, if_pos hd]
            exact hnfγ
          · simp only [sd, LftCtx.substDead, if_neg hd]
            exact hi.mono hF'''
        exact ⟨LftEq.substDead_transfer
            (P := fun a => ∀ z, a = some z → z ≠ γ ∧ z ∉ βs ∧ z ≠ δ) htr heq
            (hav _ (.inl rfl)) (hav _ (.inr rfl)), hnf _ hnf₁, hnf _ hnf₂⟩
      -- the opened components
      have hEo : ∀ u : Value, u.lifetimes ⊆ (Value.fnPtr n C τs τ).lifetimes →
          (Γ''.freshBelow δ).EquivOn (u.openLft 0 (βs.map some)).lifetimes
            (Lifetime.fixOn βs (fun α => sd (g₁ α))) (Lifetime.fixOn βs (fun α => sd (g₂ α))) := by
        intro u hu x hx
        rcases hx with rfl | ⟨b, hb, rfl⟩
        · simpa only [Lifetime.fixOn_none] using hrel none (.inl rfl)
        · by_cases hbβ : b ∈ βs
          · simp only [Lifetime.fixOn, hbβ, if_true]
            exact ⟨⟨.refl rfl, .refl rfl⟩, hnfβ b hbβ, hnfβ b hbβ⟩
          · rw [Lifetime.fixOn_of_not_mem _ hbβ, Lifetime.fixOn_of_not_mem _ hbβ]
            rcases (Value.mem_lifetimes_openLft βs u 0 b).2 hb with hb | hb
            · exact hrel (some b) (.inr ⟨b, hu hb, rfl⟩)
            · exact absurd hb hbβ
      obtain ⟨hCa, hτsa, hτa⟩ := Value.WellFormed.fnPtr_at hD hw hβlen
      have hw₁ := (hw.mapOpt hD g₁).mapOpt hD sd
      have hw₂ := (hw.mapOpt hD g₂).mapOpt hD sd
      simp only [Value.mapOptLifetimes] at hw₁ hw₂
      obtain ⟨hC₁, -, -⟩ := Value.WellFormed.fnPtr_at hD hw₁ hβlen
      obtain ⟨hC₂, -, -⟩ := Value.WellFormed.fnPtr_at hD hw₂ hβlen
      obtain ⟨-, hτsX, hτX⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
        (τ := τ)
      have hτsL : ∀ u ∈ τs, u.lifetimes ⊆ (Value.fnPtr n C τs τ).lifetimes := by
        intro u hu y hy
        simp only [Value.lifetimes, Finset.mem_union]
        exact .inl (.inr (Values.lifetimes_subset_foldl hu hy))
      have hτL : τ.lifetimes ⊆ (Value.fnPtr n C τs τ).lifetimes := by
        intro y hy
        simp only [Value.lifetimes, Finset.mem_union]
        exact .inr hy
      have hopen : ∀ u : Value, (∀ y ∈ u.allLifetimes, y ∈ (Value.fnPtr n C τs τ).allLifetimes) →
          ∀ g : Option Lifetime → Option Lifetime,
          ((u.mapOptLifetimes g).mapOptLifetimes sd).openBody (βs.map some) =
            (u.openLft 0 (βs.map some)).mapOptLifetimes
              (Lifetime.fixOn βs (fun α => sd (g α))) := by
        intro u hu g
        rw [Value.mapOptLifetimes_comp]
        exact Value.openBody_mapOpt_fix _ fun β hβm hm => (hβ β hβm).2.2.2.1 (hu β hm)
      -- the opened constraints
      have hend : ∀ v, LftVar.ClosedIn [n] v →
          LftVar.freeLifetimes v ⊆ (Value.fnPtr n C τs τ).lifetimes →
          LftEq (Γ''.freshBelow δ).ctx
            (LftVar.toFree? ((LftVar.mapFree sd (LftVar.mapFree g₁ v)).bind
              (LftVar.openLft 0 (βs.map some))))
            (LftVar.toFree? ((LftVar.mapFree sd (LftVar.mapFree g₂ v)).bind
              (LftVar.openLft 0 (βs.map some)))) ∧
          ∀ z, LftVar.toFree? ((LftVar.mapFree sd (LftVar.mapFree g₂ v)).bind
              (LftVar.openLft 0 (βs.map some))) = some z → z ≠ δ := by
        intro v hv hvL
        rw [← hβlen] at hv
        rcases LftVar.openMapped_shape sd hv with ⟨i, hi, he⟩ | ⟨y, hy, he⟩
        · rw [he g₁, he g₂]
          refine ⟨⟨.refl rfl, .refl rfl⟩, fun z hz => ?_⟩
          cases hz
          exact fun hzδ => hδβ (hzδ ▸ List.getElem_mem hi)
        · rw [he g₁, he g₂]
          have hy' : y = none ∨ ∃ b ∈ (Value.fnPtr n C τs τ).lifetimes, y = some b := by
            rcases hy with hy | ⟨b, hb, rfl⟩
            · exact .inl hy
            · exact .inr ⟨b, hvL hb, rfl⟩
          refine ⟨(hrel y hy').1, fun z hz hzδ => ?_⟩
          subst hzδ
          by_cases hd : LftDead Γ.ctx (g₂ y)
          · simp only [sd, LftCtx.substDead, if_pos hd, Option.some.injEq] at hz
            exact hδγ hz.symm
          · simp only [sd, LftCtx.substDead, if_neg hd] at hz
            exact hδI (hImg y hy' _ (.inr hz))
      have hsat : (Γ''.freshBelow δ).ctx.SatisfiesList
          (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree sd (LftVarConstraint.mapFree g₁ C))) := by
        intro c hc
        simp only [LftVarConstraint.openFree, LftVarConstraint.openBody,
          LftVarConstraint.openLft, LftVarConstraint.mapFree, List.map_map, List.mem_map,
          Function.comp_apply, LftVarConstraint.toFree] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        have hmem : (⟨LftVar.toFree? ((LftVar.mapFree sd (LftVar.mapFree g₂ c₀.shorter)).bind
              (LftVar.openLft 0 (βs.map some))),
            LftVar.toFree? ((LftVar.mapFree sd (LftVar.mapFree g₂ c₀.longer)).bind
              (LftVar.openLft 0 (βs.map some)))⟩ : LftOptConstraint) ∈
            LftVarConstraint.openFree (βs.map some)
              (LftVarConstraint.mapFree sd (LftVarConstraint.mapFree g₂ C)) := by
          simp only [LftVarConstraint.openFree, LftVarConstraint.openBody,
            LftVarConstraint.openLft, LftVarConstraint.mapFree, List.map_map, List.mem_map,
            Function.comp_apply, LftVarConstraint.toFree]
          exact ⟨c₀, hc₀, rfl⟩
        have h₂ := LftCtx.extend_satisfies_of_mem (Γ.seal.freshBelow γ).ctx βs hmem
        have hsL : LftVar.freeLifetimes c₀.shorter ⊆ (Value.fnPtr n C τs τ).lifetimes :=
          fun y hy => by
            simp only [Value.lifetimes, Finset.mem_union]
            exact .inl (.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, .inl hy⟩))
        have hlL : LftVar.freeLifetimes c₀.longer ⊆ (Value.fnPtr n C τs τ).lifetimes :=
          fun y hy => by
            simp only [Value.lifetimes, Finset.mem_union]
            exact .inl (.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, .inr hy⟩))
        have es := hend _ (hcl.1 c₀ hc₀).1 hsL
        have el := hend _ (hcl.1 c₀ hc₀).2 hlL
        exact .trans es.1.1 (.trans ((Ctx.LeExcept.freshBelow_self _ δ).lftLe h₂
          (fun z hz he => es.2 z he (Finset.mem_singleton.mp hz))) el.1.2)
      refine ExtSubtype.fnPtr (γ := γ) (δ := δ) (βs := βs) (ιs := βs)
        (hE.noForbidden subset_rfl).1 (hE.noForbidden subset_rfl).2
        (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hγΓ, hγ₁⟩, hγ₂⟩) rfl
        (by simp only [Value.replaceDead, Value.mapOptLifetimes]; rfl)
        (by simp only [Value.replaceDead, Value.mapOptLifetimes]; rfl) (by simp)
        ⟨hβlen, hβnd, Finset.eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
          have h := hβ z (List.mem_toFinset.mp hz₁)
          simp only [Finset.mem_union] at hz₂
          rcases hz₂ with (hz₂ | hz₂) | hz₂
          · exact h.1 hz₂
          · exact h.2.1 hz₂
          · exact h.2.2.1 hz₂⟩
        hC₂ rfl (by simp only [Finset.mem_union, not_or]; exact ⟨⟨hδΓ, hδ₁⟩, hδ₂⟩) rfl hβlen
        (fun ι hι => Finset.mem_insert_of_mem (LftCtx.mem_extend_replaced_live hC₂ (Or.inr hι)))
        hC₁ hsat (fun k hk => ?_) ?_
      · have hk' : k < τs.length := by simpa using hk
        simp only [List.getElem_map]
        rw [hopen _ (hτsX _ (List.getElem_mem hk')), hopen _ (hτsX _ (List.getElem_mem hk'))]
        exact (ihop 0 (βs.map some)).1 _ (List.getElem_mem hk') (hτsa _ (List.getElem_mem hk'))
          _ _ _ _ _ hX''' (hEo _ (hτsL _ (List.getElem_mem hk'))).symm
      · rw [hopen _ hτX, hopen _ hτX]
        exact (ihop 0 (βs.map some)).2 hτa _ _ _ _ _ hX''' (hEo _ hτL)

/-! ### Re-anchoring the field types of a constructor -/

/-- A lifetime of an instantiated field type (outside the layout annotations) is a lifetime
    argument, an existential instantiation, or a lifetime of a type argument. -/
theorem TypeDecl.mem_lifetimes_fieldTypes {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {τs : List Value} {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs γs).length) {b : Lifetime}
    (hb : b ∈ (T_d.fieldTypes n αs τs γs)[k].lifetimes) :
    some b ∈ αs ∨ some b ∈ γs ∨ ∃ v ∈ τs, b ∈ v.lifetimes := by
  simp only [TypeDecl.fieldTypes, List.getElem_map] at hb
  rcases Value.mem_substDecl_lifetimes _ hb with h | h
  · obtain ⟨o, ho, he⟩ := List.mem_map.mp h
    have hob : o = some b := by
      rcases o with _ | o
      · simp [LftVar.ofOpt] at he
      · simpa [LftVar.ofOpt] using he
    subst hob
    rcases List.mem_append.mp ho with ho | ho
    · obtain ⟨i, hi, hie⟩ := List.mem_mapIdx.mp ho
      refine .inl ?_
      rcases hαi : αs[i]? with _ | a
      · simp [hαi] at hie
      · simp only [hαi, Option.getD_some] at hie
        subst hie
        exact List.mem_of_getElem? hαi
    · exact .inr (.inl ho)
  · exact .inr (.inr h)

/-- **Re-anchoring the existential lifetimes of field types** in a context binding nothing:
    the field types instantiated at `ρ'^?` are below those instantiated at an equivalent `ρ^?`,
    in every mode, when the arguments and both lifetimes are not forbidden. -/
theorem TypeDecl.fieldTypes_extSubtype_reanchor {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : ExtLftCtx} (hX : Γ.exists = ∅) (Α : LftSet) (m : ExtSubtypeMode)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlenα : αs.length = T_d.lifetimes.length)
    (hadt : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    {ρ ρ' : Option Lifetime} (heq : LftEq Γ.ctx ρ' ρ)
    (hnfα : ∀ a ∈ αs, Γ.NotForbidden a) (hnfτ : ∀ v ∈ τs, Γ.NoForbidden v)
    (hρ : Γ.NotForbidden ρ) (hρ' : Γ.NotForbidden ρ') :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs (T_d.existsArgs n ρ')).length),
      ExtSubtype D Δ Γ Α m (T_d.fieldTypes n αs τs (T_d.existsArgs n ρ'))[k]
        ((T_d.fieldTypes n αs τs (T_d.existsArgs n ρ))[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  classical
  obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset
    (τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∪ (αs.filterMap id).toFinset)
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_filterMap, id, not_or,
    not_exists, not_and] at hε
  obtain ⟨hετ, hεα⟩ := hε
  let g : Option Lifetime → Option Lifetime → Option Lifetime :=
    fun r x => if x = some ε then r else x
  have hgε : ∀ r, g r (some ε) = r := fun r => by simp [g]
  have hgne : ∀ r x, x ≠ some ε → g r x = x := fun r x hx => by simp [g, hx]
  have hfix : ∀ r, (T_d.fieldTypes n αs τs (T_d.existsArgs n (some ε))).map
      (Value.mapOptLifetimes (g r)) = T_d.fieldTypes n αs τs (T_d.existsArgs n r) := by
    intro r
    rw [TypeDecl.fieldTypes_mapOpt hD hd hlenα (by simp [TypeDecl.existsArgs])]
    have hα' : αs.map (g r) = αs := by
      conv_rhs => rw [← List.map_id αs]
      refine List.map_congr_left fun a ha => hgne r a fun he => ?_
      subst he
      exact hεα (some ε) ha rfl
    have hτ' : τs.map (Value.mapOptLifetimes (g r)) = τs := by
      conv_rhs => rw [← List.map_id τs]
      refine List.map_congr_left fun v hv => ?_
      rw [Value.mapOptLifetimes_congr (g := fun a => a) (hgne r none (by simp)) v
        (fun x hx => hgne r (some x) fun he => hετ (by
          cases he
          exact Values.mem_foldl_allLifetimes hv hx)), Value.mapOptLifetimes_id']
      rfl
    have hγ' : (T_d.existsArgs n (some ε)).map (g r) = T_d.existsArgs n r := by
      simp [TypeDecl.existsArgs, List.map_replicate, hgε]
    rw [hα', hτ', hγ']
  intro k hk
  have hk₀ : k < (T_d.fieldTypes n αs τs (T_d.existsArgs n (some ε))).length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  have e : ∀ r (hr : k < (T_d.fieldTypes n αs τs (T_d.existsArgs n r)).length),
      (T_d.fieldTypes n αs τs (T_d.existsArgs n r))[k] =
        (T_d.fieldTypes n αs τs (T_d.existsArgs n (some ε)))[k].mapOptLifetimes (g r) := by
    intro r hr
    have h1 := List.getElem_map (Value.mapOptLifetimes (g r))
      (l := T_d.fieldTypes n αs τs (T_d.existsArgs n (some ε))) (i := k)
      (h := by simpa only [List.length_map] using hk₀)
    exact (List.getElem_of_eq (hfix r) (by simpa only [List.length_map] using hk₀)).symm.trans h1
  rw [e ρ', e ρ]
  refine ExtSubtype.of_mapOpt_equiv hD _ (TypeDecl.fieldTypes_wellFormed hD hd hadt k hk₀)
    Γ Α m (g ρ') (g ρ) hX fun x hx => ?_
  rcases hx with rfl | ⟨b, hb, rfl⟩
  · rw [hgne _ none (by simp), hgne _ none (by simp)]
    have hnone : Γ.NotForbidden none := fun _ h => by cases h
    exact ⟨⟨.refl rfl, .refl rfl⟩, hnone, hnone⟩
  · by_cases hbε : b = ε
    · subst hbε
      rw [hgε, hgε]
      exact ⟨heq, hρ', hρ⟩
    · have hne : some b ≠ some ε := fun he => hbε (Option.some.inj he)
      rw [hgne _ _ hne, hgne _ _ hne]
      have hnf : Γ.NotForbidden (some b) := by
        rcases TypeDecl.mem_lifetimes_fieldTypes hk₀ hb with h | h | ⟨v, hv, hbv⟩
        · exact hnfα _ h
        · simp [TypeDecl.existsArgs] at h
          exact absurd h.2 hbε
        · intro z hz hzf
          cases hz
          have := hnfτ v hv
          unfold ExtLftCtx.NoForbidden at this
          exact Finset.notMem_empty b (this ▸ Finset.mem_inter.mpr ⟨hbv, hzf⟩)
      exact ⟨⟨.refl rfl, .refl rfl⟩, hnf, hnf⟩

end BorrowCheck.BC

end
