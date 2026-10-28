module

public import BorrowCheck.BC.Proofs.ExtLayout
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.ExpandSubtyping
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities

@[expose] public section

/-!
# Infrastructure for `ExtSubtype.expandRec`

The relation `ExpandRel` between a simplified type and the types layout-equivalent to it which
the induction behind `ExtSubtype.expandRec` accepts as endpoints, its inversion at a known
head, the transport of a function-pointer derivation to a sealed context, and the
preservation of `exists(Γ) ∩ consumed(Γ) = ∅` by the context operations of the rules.
Proof-only.
-/

namespace BorrowCheck.BC

/-! ### Function pointers in another context -/

/-- **A function-pointer derivation holds in every weaker context forbidding fewer
    lifetimes**: the case ExtSubtype-FnPtr of `ExtSubtype.mono_gen_rp`, whose premise contexts
    bind nothing. -/
theorem ExtSubtype.fnPtr_transfer {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ₂ Γ₃ Γx : ExtLftCtx}
    {τ_fn τ'_fn : Value} {γ δ : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs ιs : List Lifetime}
    (hnf₀ : Γ.NoForbidden τ_fn) (hnf₁ : Γ.NoForbidden τ'_fn)
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hΓ₁ : Γ₁ = Γ.seal.freshBelow γ)
    (hv₀ : Value.replaceDead Γ.ctx γ τ_fn = .fnPtr n C τs τ)
    (hv₁ : Value.replaceDead Γ.ctx γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs (Γ₁.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (hΓ₂ : Γ₂ = Γ₁.extend βs (LftVarConstraint.openFree (βs.map some) C'))
    (hδ : δ ∉ Γ₂.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes)
    (hΓ₃ : Γ₃ = Γ₂.freshBelow δ)
    (hιlen : ιs.length = n) (hιlive : ∀ ι ∈ ιs, LftLive Γ₃.ctx ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hsat : Γ₃.ctx.SatisfiesList (LftVarConstraint.openFree (ιs.map some) C))
    (hargs : ∀ k (hk : k < τs.length),
      ExtSubtype D Δ Γ₃ ∅ .fnptr (τs'[k].openBody (βs.map some))
        (τs[k].openBody (ιs.map some)))
    (hret : ExtSubtype D Δ Γ₃ ∅ .fnptr (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some)))
    (hlex : Ctx.Le Γ.ctx Γx.ctx) (hFx : Γx.forbidden ⊆ Γ.forbidden)
    (Α' : LftSet) (m' : ExtSubtypeMode) :
    ExtSubtype D Δ Γx Α' m' τ_fn τ'_fn := by
  subst hΓ₁ hΓ₂ hΓ₃
  unfold Value.replaceDead at hv₀ hv₁
  have hsub₃ : ∀ {A A' : Finset Lifetime} (B C : Finset Lifetime), A ⊆ A' →
      A ∪ B ∪ C ⊆ A' ∪ B ∪ C := fun B C hA =>
    Finset.union_subset_union (Finset.union_subset_union hA subset_rfl) subset_rfl
  have hγ₀ : γ ∉ Γ.ctx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun h =>
    hγ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.consumed)) h)
  set F := Γ.forbidden with hFdef
  have hfr₀ : Fresh n' βs ((Γ.ctx.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
      τ'_fn.allLifetimes) := Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hmem =>
    hfr.not_mem hβ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
  have hβF : ∀ β ∈ βs, β ∉ F := fun β hβ hmem => hfr.not_mem hβ
    (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right ((Γ.ctx.freshBelow γ).lifetimes) hmem)))
  have hδ₀ : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪ τ_fn.allLifetimes ∪
      τ'_fn.allLifetimes := fun hmem =>
    hδ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
  have hδF : δ ∉ F := fun hmem => hδ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right (((Γ.ctx.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).lifetimes) hmem)))
  -- the redirection `γ ↦ γ₁`
  obtain ⟨γ₁, hγ₁⟩ := Infinite.exists_notMem_finset (Γx.ctx.lifetimes ∪ F ∪ {γ})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hγ₁
  obtain ⟨⟨hγ₁Γ', hγ₁F⟩, hγ₁γ⟩ := hγ₁
  set σ : Lifetime → Lifetime := fun x => if x = γ then γ₁ else x with hσ
  have hm₀ : LftMorph (Option.map σ) Γ.ctx Γx.ctx :=
    LftMorph.redirect hlex (fun h => hγ₀ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      hγ₁Γ'
  have hστ : ∀ v : Value, γ ∉ v.allLifetimes → v.substLifetimes σ = v := fun v hv =>
    Value.substLifetimes_eq_self (fun x hx => if_neg (fun (he : x = γ) => hv (he ▸ hx)))
  have hστ₀ := hστ τ_fn (fun h => hγ₀ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hστ₁ := hστ τ'_fn (fun h => hγ₀ (Finset.mem_union_right _ h))
  obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm₂,
    hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ, hγ'W, hδ'W, hβ'W, hσ₂Z⟩ :=
    hm₀.fnPtr_inst_step hγ₀ hv₀ hv₁ hfr₀ hC' hδ₀ hιlive hsat (Z := F.erase γ)
      (Finset.notMem_erase γ F) (fun β hβ h => hβF β hβ (Finset.mem_of_mem_erase h))
      (fun h => hδF (Finset.mem_of_mem_erase h)) F
  rw [hστ₀, hστ₁] at hγ' hfr' hδ'
  rw [hστ₀] at hw₀
  rw [hστ₁] at hw₁
  have hγ'F : γ' ∉ F := fun h => hγ'W (Finset.mem_union_right _ h)
  have hδ'F : δ' ∉ F := fun h => hδ'W (Finset.mem_union_right _ h)
  have hβ'F : ∀ β ∈ βs', β ∉ F := fun β hβ h => hβ'W β hβ (Finset.mem_union_right _ h)
  have hsplit₃ : ∀ {x : Lifetime} {A Y B C : Finset Lifetime}, x ∈ A ∪ Y ∪ B ∪ C →
      x ∈ A ∪ B ∪ C ∨ x ∈ Y := fun hmem => by
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        · exact Or.inr h
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Or.inl (Finset.mem_union_right _ h)
  have hY' : Γx.consumed ⊆ F := fun x hx => hFx (Finset.mem_union_right _ hx)
  have hγ'' : γ' ∉ Γx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun hmem => by
    rcases hsplit₃ (A := Γx.ctx.lifetimes) (Y := Γx.consumed) hmem with h | h
    · exact hγ' h
    · exact hγ'F (hY' h)
  have hfr'' : Fresh n' βs' ((Γx.seal.freshBelow γ').lifetimes ∪ τ_fn.allLifetimes ∪
      τ'_fn.allLifetimes) :=
    Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hmem => by
      rcases hsplit₃ (A := (Γx.ctx.freshBelow γ').lifetimes) (Y := Γx.forbidden) hmem with h | h
      · exact hfr'.not_mem hβ h
      · exact hβ'F β hβ (hFx h)
  have hδ'' : δ' ∉ ((Γx.seal.freshBelow γ').extend βs'
      (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪ τ_fn.allLifetimes ∪
      τ'_fn.allLifetimes := fun hmem => by
    rcases hsplit₃ (A := ((Γx.ctx.freshBelow γ').extend βs'
      (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes) (Y := Γx.forbidden) hmem
      with h | h
    · exact hδ' h
    · exact hδ'F (hFx h)
  have hX₃ : (((Γ.seal.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).exists = ∅ := by
    simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
  have hok₃ : ExtLftCtx.CollapseOk σ₂ (((Γ.seal.freshBelow γ).extend βs
      (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
      (((Γx.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') := by
    refine ⟨hm₂, by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal], ?_, ?_⟩
    · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      exact hFx
    · simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      intro x hx
      have hxZ : x ∉ F.erase γ := fun h => hx (Finset.mem_of_mem_erase h)
      rcases hσ₂Z x hxZ with h | ⟨y, hy, h⟩
      · rw [h]
        exact fun hmem => hγ'F (hFx hmem)
      · rw [h]
        by_cases hyγ : y = γ
        · simp only [hσ, if_pos hyγ]
          exact fun hmem => hγ₁F (hFx hmem)
        · simp only [hσ, if_neg hyγ]
          exact fun hmem => hy (Finset.mem_erase.mpr ⟨hyγ, hFx hmem⟩)
  refine .fnPtr (ιs := ιs.map σ₂) (ExtLftCtx.noForbidden_mono hFx hnf₀)
    (ExtLftCtx.noForbidden_mono hFx hnf₁) hγ'' rfl hw₀
    hw₁ (by omega) hfr'' hcl' rfl hδ'' rfl (by simp only [List.length_map, hιlen]) hlive'
    (hclι hC) hsat' ?_ ?_
  · intro k hk
    have hk₀ : k < τs.length := by omega
    have hk₁ : k < τs'.length := by omega
    have ih := (hargs k hk₀).collapse_fnptr hX₃ rfl hok₃ ∅
    rw [hτs' k hk₁ (by omega), hτs k hk₀ hk] at ih
    exact ih
  · have ih := hret.collapse_fnptr hX₃ rfl hok₃ ∅
    rw [hτ, hτ'] at ih
    exact ih

/-! ### Simplification and lifetimes -/

/-- Simplification does not introduce lifetimes (outside the layout annotations). -/
theorem Value.lifetimes_expand (gs : SymbolId) (gb : Bool) (τ : Value) :
    ∀ x ∈ (τ.expandFn gs gb).lifetimes, x ∈ τ.lifetimes := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ x ∈ (τ.expandFn gs gb).lifetimes,
      x ∈ τ.lifetimes) → ∀ x ∈ (τs.map (Value.expandFn gs gb)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅,
        x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih x hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀, ih τ₀ hτ₀ x hxτ⟩)
  induction τ using Value.induct with
  | lit => intro x hx; simp [Value.expandFn, Value.lifetimes] at hx
  | var => intro x hx; simp [Value.expandFn, Value.lifetimes] at hx
  | symbolic => intro x hx; simp [Value.expandFn, Value.lifetimes] at hx
  | bot v _ => intro x hx; simpa only [Value.expandFn] using hx
  | tuple τs ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes] at hx ⊢
      exact hlist τs ih x hx
  | mutBorrow α p c ihp ihc =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (ihp x hx))
      · exact Or.inr (ihc x hx)
  | shrBorrow α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | mutLoan α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | shrLoan α τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (ih x)
  | resLoan α p c β f ihp ihc ihf =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp x hx))))
      · exact Or.inl (Or.inl (Or.inr (ihc x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | resBorrow α p β f ihp ihf =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inl (Or.inr (ihp x hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (ihf x hx)
  | box τ ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes] at hx ⊢
      exact ih x hx
  | adt T αs τs ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      exact hx.imp id (hlist τs ih x)
  | cons T n ts vs iht ihv =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes] at hx ⊢
      exact hlist vs ihv x hx
  | fnPtr n C τs τ ihs ih =>
      intro x hx; simp only [Value.expandFn, Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (hlist τs ihs x hx))
      · exact Or.inr (ih x hx)
  | ifThenElse s a b iha ihb =>
      intro x hx
      by_cases hs : gs = s
      · subst s
        cases gb with
        | false =>
            simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true] at hx
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inr (ihb x hx)
        | true =>
            simp only [Value.expandFn, ↓reduceIte] at hx
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inl (iha x hx)
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.lifetimes, Finset.mem_union] at hx ⊢
        exact hx.imp (iha x) (ihb x)

theorem ExtLftCtx.NoForbidden.expandFn {Γ : ExtLftCtx} {τ : Value} (h : Γ.NoForbidden τ)
    (gs : SymbolId) (gb : Bool) : Γ.NoForbidden (τ.expandFn gs gb) :=
  h.of_subset (Value.lifetimes_expand gs gb τ)

/-! ### Layout-closed endpoints -/

/-- The endpoints accepted for a simplified type `a`: `a` itself, or a closed, structurally
    well-formed type layout-equivalent to it, both free of forbidden lifetimes. Proof-only. -/
def ExpandRel (D : DeclCtx) (Δ : TyVarCtx) (Γ : ExtLftCtx) (a a' : Value) : Prop :=
  a' = a ∨ (Value.LayoutEquivalent D a a' ∧ Γ.NoForbidden a ∧ Γ.NoForbidden a' ∧
    a'.Closed ∧ a'.WellFormedL D Δ)

namespace ExpandRel

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {a a' : Value}

theorem self (a : Value) : ExpandRel D Δ Γ a a := Or.inl rfl

theorem mono {Γ' : ExtLftCtx} (hF : Γ'.forbidden ⊆ Γ.forbidden) (h : ExpandRel D Δ Γ a a') :
    ExpandRel D Δ Γ' a a' := by
  rcases h with h | ⟨hl, hn, hn', hc, hw⟩
  · exact Or.inl h
  · exact Or.inr ⟨hl, hn.mono hF, hn'.mono hF, hc, hw⟩

theorem layout (h : ExpandRel D Δ Γ a a') : Value.LayoutEquivalent D a a' := by
  rcases h with rfl | ⟨hl, -⟩
  · exact .refl rfl
  · exact hl

theorem noForbidden (h : ExpandRel D Δ Γ a a') (hn : Γ.NoForbidden a) : Γ.NoForbidden a' := by
  rcases h with rfl | ⟨-, -, hn', -⟩
  · exact hn
  · exact hn'

theorem closed (h : ExpandRel D Δ Γ a a') (hc : a.Closed) : a'.Closed := by
  rcases h with rfl | ⟨-, -, -, hc', -⟩
  · exact hc
  · exact hc'

theorem wf (h : ExpandRel D Δ Γ a a') (hw : a.WellFormedL D Δ) : a'.WellFormedL D Δ := by
  rcases h with rfl | ⟨-, -, -, -, hw'⟩
  · exact hw
  · exact hw'

theorem eq_or_noForbidden (h : ExpandRel D Δ Γ a a') : a' = a ∨ Γ.NoForbidden a := by
  rcases h with h | ⟨-, hn, -⟩
  · exact Or.inl h
  · exact Or.inr hn

theorem shape_eq (h : ExpandRel D Δ Γ a a') : a.shape = a'.shape := h.layout.shape_eq

theorem compat (h : ExpandRel D Δ Γ a a') (hw : a.WellFormedL D Δ) (hc : a.Closed) :
    Compat D a a' :=
  Compat.ofShapeRec hw (h.wf hw) hc (h.closed hc) h.shape_eq

/-- Two endpoints of the same simplified type free of forbidden lifetimes are related both
    ways in a context binding no lifetime. -/
theorem layoutBoth (hD : D.WellFormed) {a₁ a₂ : Value} (h₁ : ExpandRel D Δ Γ a a₁)
    (h₂ : ExpandRel D Δ Γ a a₂) (hn : Γ.NoForbidden a) (hw : a.WellFormedL D Δ)
    (hc : a.Closed) {Γ' : ExtLftCtx} (hX : Γ'.exists = ∅) (hF : Γ'.forbidden ⊆ Γ.forbidden)
    (Α : LftSet) (m : ExtSubtypeMode) :
    ExtSubtype D Δ Γ' Α m a₁ a₂ :=
  (ExtSubtype.of_layout hD (h₁.layout.symm.trans h₂.layout) (h₁.closed hc) (h₂.closed hc)
    (h₁.wf hw) (h₂.wf hw) Α m hX ((h₁.noForbidden hn).mono hF)
    ((h₂.noForbidden hn).mono hF)).1

theorem inv_lit {l : Literal.Ty} (h : ExpandRel D Δ Γ (.lit l) a') : a' = .lit l := by
  rcases h with h | ⟨hl, -⟩
  · exact h
  · exact hl.symm.inv_lit

theorem inv_var {x : String} (h : ExpandRel D Δ Γ (.var x) a') : a' = .var x := by
  rcases h with h | ⟨hl, -⟩
  · exact h
  · exact hl.symm.inv_var

theorem inv_symbolic {s : SymbolId} {l : Literal.Ty} (h : ExpandRel D Δ Γ (.symbolic s l) a') :
    a' = .symbolic s l := by
  rcases h with h | ⟨hl, -⟩
  · exact h
  · exact hl.symm.inv_symbolic

theorem inv_bot {τ : Value} (h : ExpandRel D Δ Γ (.bot τ) a') :
    ∃ τ', a' = .bot τ' ∧ Compat D τ τ' := by
  rcases h with rfl | ⟨hl, -⟩
  · exact ⟨τ, rfl, .refl rfl⟩
  · obtain ⟨τ', rfl, hc⟩ := hl.symm.inv_bot
    exact ⟨τ', rfl, hc.symm⟩

theorem inv_fnPtr {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : ExpandRel D Δ Γ (.fnPtr n C τs τ) a') : ∃ τs' τ', a' = .fnPtr n C τs' τ' := by
  rcases h with rfl | ⟨hl, -⟩
  · exact ⟨τs, τ, rfl⟩
  · exact hl.symm.inv_fnPtr

theorem inv_mutBorrow {α : Option LftVar} {p c : Value}
    (h : ExpandRel D Δ Γ (.mutBorrow α p c) a') :
    ∃ p' c', a' = .mutBorrow α p' c' ∧ ExpandRel D Δ Γ p p' ∧ ExpandRel D Δ Γ c c' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨p, c, rfl, Or.inl rfl, Or.inl rfl⟩
  · obtain ⟨p', c', rfl, hp, hc'⟩ := hl.symm.inv_mutBorrow
    obtain ⟨-, hnp, hnc⟩ := hn.mutBorrow_parts
    obtain ⟨-, hnp', hnc'⟩ := hn'.mutBorrow_parts
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.mutBorrow_iff] at hw
    exact ⟨p', c', rfl, Or.inr ⟨hp.symm, hnp, hnp', hc.2.1, hw.2.1⟩,
      Or.inr ⟨hc'.symm, hnc, hnc', hc.2.2, hw.2.2⟩⟩

theorem inv_shrBorrow {α : Option LftVar} {τ : Value} (h : ExpandRel D Δ Γ (.shrBorrow α τ) a') :
    ∃ τ', a' = .shrBorrow α τ' ∧ ExpandRel D Δ Γ τ τ' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨τ, rfl, Or.inl rfl⟩
  · obtain ⟨τ', rfl, hτ⟩ := hl.symm.inv_shrBorrow
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.shrBorrow_iff] at hw
    exact ⟨τ', rfl, Or.inr ⟨hτ.symm, hn.shrBorrow_parts.2, hn'.shrBorrow_parts.2, hc.2, hw⟩⟩

theorem inv_mutLoan {α : Option LftVar} {τ : Value} (h : ExpandRel D Δ Γ (.mutLoan α τ) a') :
    ∃ τ', a' = .mutLoan α τ' ∧ ExpandRel D Δ Γ τ τ' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨τ, rfl, Or.inl rfl⟩
  · obtain ⟨τ', rfl, hτ⟩ := hl.symm.inv_mutLoan
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.mutLoan_iff] at hw
    exact ⟨τ', rfl, Or.inr ⟨hτ.symm, hn.mutLoan_parts.2, hn'.mutLoan_parts.2, hc.2, hw⟩⟩

theorem inv_shrLoan {α : Option LftVar} {τ : Value} (h : ExpandRel D Δ Γ (.shrLoan α τ) a') :
    ∃ τ', a' = .shrLoan α τ' ∧ ExpandRel D Δ Γ τ τ' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨τ, rfl, Or.inl rfl⟩
  · obtain ⟨τ', rfl, hτ⟩ := hl.symm.inv_shrLoan
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.shrLoan_iff] at hw
    exact ⟨τ', rfl, Or.inr ⟨hτ.symm, hn.shrLoan_parts.2, hn'.shrLoan_parts.2, hc.2, hw⟩⟩

theorem inv_box {τ : Value} (h : ExpandRel D Δ Γ (.box τ) a') :
    ∃ τ', a' = .box τ' ∧ ExpandRel D Δ Γ τ τ' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨τ, rfl, Or.inl rfl⟩
  · obtain ⟨τ', rfl, hτ⟩ := hl.symm.inv_box
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.box_iff] at hw
    exact ⟨τ', rfl, Or.inr ⟨hτ.symm, hn.box_parts, hn'.box_parts, hc, hw⟩⟩

theorem inv_resBorrow {α β : Option LftVar} {p f : Value}
    (h : ExpandRel D Δ Γ (.resBorrow α p β f) a') :
    ∃ p' f', a' = .resBorrow α p' β f' ∧ ExpandRel D Δ Γ p p' ∧ ExpandRel D Δ Γ f f' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨p, f, rfl, Or.inl rfl, Or.inl rfl⟩
  · obtain ⟨p', f', rfl, hp, hf⟩ := hl.symm.inv_resBorrow
    obtain ⟨-, hnp, -, hnf⟩ := hn.resBorrow_parts
    obtain ⟨-, hnp', -, hnf'⟩ := hn'.resBorrow_parts
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.resBorrow_iff] at hw
    exact ⟨p', f', rfl, Or.inr ⟨hp.symm, hnp, hnp', hc.2.1, hw.2.1⟩,
      Or.inr ⟨hf.symm, hnf, hnf', hc.2.2.2, hw.2.2⟩⟩

theorem inv_resLoan {α β : Option LftVar} {p c f : Value}
    (h : ExpandRel D Δ Γ (.resLoan α p c β f) a') :
    ∃ p' c' f', a' = .resLoan α p' c' β f' ∧ ExpandRel D Δ Γ p p' ∧ ExpandRel D Δ Γ c c' ∧
      ExpandRel D Δ Γ f f' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨p, c, f, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  · obtain ⟨p', c', f', rfl, hp, hc', hf⟩ := hl.symm.inv_resLoan
    obtain ⟨-, hnp, hnc, -, hnf⟩ := hn.resLoan_parts
    obtain ⟨-, hnp', hnc', -, hnf'⟩ := hn'.resLoan_parts
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.resLoan_iff] at hw
    exact ⟨p', c', f', rfl, Or.inr ⟨hp.symm, hnp, hnp', hc.2.1, hw.2.2.1⟩,
      Or.inr ⟨hc'.symm, hnc, hnc', hc.2.2.1, hw.2.2.2.1⟩,
      Or.inr ⟨hf.symm, hnf, hnf', hc.2.2.2.2, hw.2.2.2.2⟩⟩

theorem inv_ifThenElse {s : SymbolId} {τ₀ τ₁ : Value}
    (h : ExpandRel D Δ Γ (.ifThenElse s τ₀ τ₁) a') :
    ∃ τ₀' τ₁', a' = .ifThenElse s τ₀' τ₁' ∧ ExpandRel D Δ Γ τ₀ τ₀' ∧ ExpandRel D Δ Γ τ₁ τ₁' := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨τ₀, τ₁, rfl, Or.inl rfl, Or.inl rfl⟩
  · obtain ⟨τ₀', τ₁', rfl, h₀, h₁⟩ := hl.symm.inv_ifThenElse
    simp only [Value.Closed, Value.ClosedIn] at hc
    rw [Value.WellFormedL.ifThenElse_iff] at hw
    exact ⟨τ₀', τ₁', rfl, Or.inr ⟨h₀.symm, hn.ifThenElse_parts.1, hn'.ifThenElse_parts.1, hc.1,
      hw.2.1⟩, Or.inr ⟨h₁.symm, hn.ifThenElse_parts.2, hn'.ifThenElse_parts.2, hc.2, hw.2.2⟩⟩

theorem inv_tuple {τs : List Value} (h : ExpandRel D Δ Γ (.tuple τs) a') :
    ∃ τs', a' = .tuple τs' ∧ ∃ hlen : τs'.length = τs.length,
      ∀ i (hi : i < τs'.length), ExpandRel D Δ Γ (τs[i]'(hlen ▸ hi)) τs'[i] := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨τs, rfl, rfl, fun _ _ => Or.inl rfl⟩
  · obtain ⟨τs', rfl, hlen, hs⟩ := hl.symm.inv_tuple
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    rw [Value.WellFormedL.tuple_iff] at hw
    refine ⟨τs', rfl, hlen, fun i hi => Or.inr ⟨(hs i hi).symm,
      hn.tuple_parts _ (List.getElem_mem _), hn'.tuple_parts _ (List.getElem_mem hi),
      hc _ (List.getElem_mem hi), hw _ (List.getElem_mem hi)⟩⟩

theorem inv_adt {T : String} {αs : List (Option LftVar)} {τs : List Value}
    (h : ExpandRel D Δ Γ (.adt T αs τs) a') :
    ∃ τs', a' = .adt T αs τs' ∧ ∃ hlen : τs'.length = τs.length,
      ∀ i (hi : i < τs'.length), ExpandRel D Δ Γ (τs[i]'(hlen ▸ hi)) τs'[i] := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨τs, rfl, rfl, fun _ _ => Or.inl rfl⟩
  · obtain ⟨τs', rfl, hlen, hs⟩ := hl.symm.inv_adt
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    rw [Value.WellFormedL.adt_iff] at hw
    refine ⟨τs', rfl, hlen, fun i hi => Or.inr ⟨(hs i hi).symm,
      hn.adt_parts.2 _ (List.getElem_mem _), hn'.adt_parts.2 _ (List.getElem_mem hi),
      hc.2 _ (List.getElem_mem hi), hw.2 _ (List.getElem_mem hi)⟩⟩

theorem inv_cons {T : String} {n : Nat} {ts υs : List Value}
    (h : ExpandRel D Δ Γ (.cons T n ts υs) a') :
    ∃ ts' υs', a' = .cons T n ts' υs' ∧ (∃ hlen : ts'.length = ts.length,
      ∀ i (hi : i < ts'.length), Compat D (ts[i]'(hlen ▸ hi)) ts'[i]) ∧
      ∃ hlen : υs'.length = υs.length,
        ∀ i (hi : i < υs'.length), ExpandRel D Δ Γ (υs[i]'(hlen ▸ hi)) υs'[i] := by
  rcases h with rfl | ⟨hl, hn, hn', hc, hw⟩
  · exact ⟨ts, υs, rfl, ⟨rfl, fun _ _ => .refl rfl⟩, rfl, fun _ _ => Or.inl rfl⟩
  · obtain ⟨ts', υs', rfl, ⟨hlent, ht⟩, hlen, hs⟩ := hl.symm.inv_cons
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    rw [Value.WellFormedL.cons_iff] at hw
    refine ⟨ts', υs', rfl, ⟨hlent, fun i hi => (ht i hi).symm⟩, hlen, fun i hi => Or.inr
      ⟨(hs i hi).symm, hn.cons_parts _ (List.getElem_mem _),
        hn'.cons_parts _ (List.getElem_mem hi), hc.2 _ (List.getElem_mem hi),
        hw.2.2 _ (List.getElem_mem hi)⟩⟩

end ExpandRel

/-! ### `exists(Γ) ∩ consumed(Γ) = ∅` along the context operations -/

namespace ExtLftCtx

theorem disj_seal (Γ : ExtLftCtx) : Γ.seal.exists ∩ Γ.seal.consumed = ∅ := by
  simp [ExtLftCtx.seal]

theorem disj_of_subset {Γ Γ' : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅)
    (hE : Γ'.exists ⊆ Γ.exists) (hC : Γ'.consumed ⊆ Γ.consumed) :
    Γ'.exists ∩ Γ'.consumed = ∅ :=
  Finset.subset_empty.mp (hX ▸ Finset.inter_subset_inter hE hC)

theorem disj_kill {Γ : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅) (α : Option Lifetime) :
    (Γ.kill α).exists ∩ (Γ.kill α).consumed = ∅ :=
  disj_of_subset hX (Finset.inter_subset_left) subset_rfl

theorem disj_extend {Γ : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅) (βs : List Lifetime)
    (C : List LftOptConstraint) : (Γ.extend βs C).exists ∩ (Γ.extend βs C).consumed = ∅ :=
  disj_of_subset hX (Finset.inter_subset_left) subset_rfl

theorem disj_extendC {Γ : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅)
    (C : List LftOptConstraint) : (Γ.extendC C).exists ∩ (Γ.extendC C).consumed = ∅ :=
  disj_extend hX [] C

theorem disj_withExists {Γ : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅) {X : Finset Lifetime}
    (hXs : X ⊆ Γ.exists) : (Γ.withExists X).exists ∩ (Γ.withExists X).consumed = ∅ :=
  disj_of_subset hX hXs subset_rfl

theorem disj_restrict {Γ : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅) (α : Option Lifetime) :
    (Γ.restrict α).exists ∩ (Γ.restrict α).consumed = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  simp only [ExtLftCtx.restrict, Finset.mem_inter, Finset.mem_union, Finset.mem_filter] at hx
  obtain ⟨⟨hxE, hle⟩, hxC | ⟨-, hnle⟩⟩ := hx
  · exact Finset.notMem_empty x (hX ▸ Finset.mem_inter.mpr ⟨hxE, hxC⟩)
  · exact hnle hle

theorem disj_split {Γ : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅) {Γs : List ExtLftCtx}
    (hs : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) :
    Γs[k].exists ∩ Γs[k].consumed = ∅ := by
  have hsub : Γs[k].exists ⊆ Γ.exists := fun y hy =>
    hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)
  have hcons : Γs[k].consumed = Γ.consumed ∪ (Γ.exists \ Γs[k].exists) := hs.2.2.2 ⟨k, hk⟩
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨hxE, hxC⟩ := Finset.mem_inter.mp hx
  rw [hcons, Finset.mem_union, Finset.mem_sdiff] at hxC
  rcases hxC with hxC | ⟨-, hn⟩
  · exact Finset.notMem_empty x (hX ▸ Finset.mem_inter.mpr ⟨hsub hxE, hxC⟩)
  · exact hn hxE

theorem disj_freshBelow {Γ : ExtLftCtx} (hX : Γ.exists ∩ Γ.consumed = ∅) (γ : Lifetime) :
    (Γ.freshBelow γ).exists ∩ (Γ.freshBelow γ).consumed = ∅ := hX

end ExtLftCtx

/-! ### Instantiation at layout-equivalent arguments -/

/-- Unfold the recursive well-formedness of a value at its head constructor. -/
local macro "unfold_wfr" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
    Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
    Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
    Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
    Value.WellFormedL.bot_iff, Value.WellFormedL.ifThenElse_iff,
    Value.WellFormedL.adt_iff, Value.WellFormedL.cons_iff] at $hs*)

/-- Declaration instantiation at pointwise layout-equivalent type arguments yields
    layout-equivalent types. -/
theorem Value.substDecl_layoutEquivalent {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hl : ∀ i (hi : i < τs.length) (hi' : i < τs'.length),
      Value.LayoutEquivalent D τs[i] τs'[i])
    {τ : Value} (hw : τ.WellFormedL D T_d.boundTyVarCtx) (hc : τ.Closed) :
    Value.LayoutEquivalent D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs.map LftVar.ofOpt) τs') := by
  suffices key : ∀ τ : Value, ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)),
      SubstWfOk D T_d Δ τs τs' → τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed →
      Value.LayoutEquivalent D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) τs') from
    key τ T_d αs hok hw hc
  intro τ
  refine Value.induct_open (motive := fun τ => ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)),
      SubstWfOk D T_d Δ τs τs' → τ.WellFormedL D T_d.boundTyVarCtx → τ.Closed →
      Value.LayoutEquivalent D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
        (τ.substDecl T_d (αs.map LftVar.ofOpt) τs'))
    ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan ?resBorrow ?box ?adt
    ?cons ?bot ?fnPtr ?symbolic ?ifThenElse τ
  case lit =>
    intro l T_d αs hok hw hc
    simp only [Value.substDecl]
    exact .refl rfl
  case var =>
    intro a T_d αs hok hw hc
    simp only [Value.substDecl, TypeDecl.tyArg]
    cases T_d.typeVars.findIdx? (fun b => b.name = a) with
    | none => exact .refl rfl
    | some i =>
        by_cases hi : i < τs.length
        · have hi' : i < τs'.length := by rw [← hok.len', hok.len]; exact hi
          simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.getD_some]
          exact hl i hi hi'
        · have hi' : ¬ i < τs'.length := by rw [← hok.len', hok.len]; exact hi
          simp only [List.getElem?_eq_none (Nat.le_of_not_lt hi),
            List.getElem?_eq_none (Nat.le_of_not_lt hi')]
          exact .refl rfl
  case symbolic =>
    intro s l T_d αs hok hw hc
    simp only [Value.substDecl]
    exact .refl rfl
  case tuple =>
    intro vs ih T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substDecl]
    refine .tuple rfl rfl (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ hok (hw _ (List.getElem_mem hi))
        (hc _ (List.getElem_mem hi))
  case mutBorrow =>
    intro α p c ihp ihc T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .mutBorrow rfl rfl (ihp _ _ hok hw.2.1 hc.2.1) (ihc _ _ hok hw.2.2 hc.2.2)
  case shrBorrow =>
    intro α v ih T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .shrBorrow rfl rfl (ih _ _ hok hw hc.2)
  case mutLoan =>
    intro α v ih T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .mutLoan rfl rfl (ih _ _ hok hw hc.2)
  case shrLoan =>
    intro α v ih T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .shrLoan rfl rfl (ih _ _ hok hw hc.2)
  case resBorrow =>
    intro α p β f ihp ihf T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .resBorrow rfl rfl (ihp _ _ hok hw.2.1 hc.2.1) (ihf _ _ hok hw.2.2 hc.2.2.2)
  case resLoan =>
    intro α p c β f ihp ihc ihf T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .resLoan rfl rfl (ihp _ _ hok hw.2.2.1 hc.2.1)
      (ihc _ _ hok hw.2.2.2.1 hc.2.2.1) (ihf _ _ hok hw.2.2.2.2 hc.2.2.2.2)
  case box =>
    intro v ih T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .box rfl rfl (ih _ _ hok hw hc)
  case adt =>
    intro T βs vs ih T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    obtain ⟨⟨U_d, hd, -, -⟩, hw⟩ := hw
    simp only [Value.substDecl]
    refine .adt rfl rfl hd (by simp) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      ih vs[i] (List.getElem_mem hi) _ _ hok (hw _ (List.getElem_mem hi))
        (hc.2 _ (List.getElem_mem hi))
  case cons =>
    intro T n vs ws ihv ihw T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
    simp only [Value.substDecl]
    refine .cons rfl rfl (by simp) ?_ (by simp) ?_
    · intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact hok.compat (hw.1 _ (List.getElem_mem hi)) (hc.1 _ (List.getElem_mem hi))
    · intro i hi
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using
        ihw ws[i] (List.getElem_mem hi) _ _ hok (hw.2.2 _ (List.getElem_mem hi))
          (hc.2 _ (List.getElem_mem hi))
  case bot =>
    intro v ih T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .bot rfl rfl (hok.compat hw hc)
  case fnPtr =>
    intro n C vs w _ _ ihopen T_d αs hok hw hc
    obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
      (T_d.boundLifetimes ∪ (Value.fnPtr n C vs w).allLifetimes ∪
        ((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C vs w).substDecl T_d (αs.map LftVar.ofOpt) τs').allLifetimes) n
    have hT : ∀ β ∈ ηs, β ∉ T_d.boundLifetimes := fun β hβ hm =>
      hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hm)))
    have hcomp : ∀ x, (x ∈ vs ∨ x = w) → ∀ β ∈ ηs, β ∉ x.allLifetimes := by
      intro x hx β hβ hm
      refine hfr β hβ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ ?_)))
      simp only [Value.allLifetimes, Finset.mem_union]
      rcases hx with hx | rfl
      · exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx hm))
      · exact Or.inr hm
    have hβs : (ηs.map some).length = n := by simpa using hlenη
    have hwo := Value.WellFormedL.fnPtr_open hok.decls hw hc (ηs.map some) hβs
    have hcl := hc
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl
    have hok' : SubstWfOk D (T_d.extendLfts ηs) Δ τs τs' :=
      ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
    have hfr' := hfr
    simp only [Value.substDecl] at hfr'
    simp only [Value.substDecl]
    refine Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
      (fun a ha hm => ?_) (fun i hi => ?_) ?_
    · rcases Finset.mem_union.mp hm with hm | hm
      · exact hfr' a ha (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · exact hfr' a ha (Finset.mem_union_right _ hm)
    · have hi' : i < vs.length := by simpa using hi
      have hm := List.getElem_mem hi'
      simp only [List.getElem_map]
      rw [Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inl hm)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).1 _ hm (T_d.extendLfts ηs) (T_d.padArgs αs ηs) hok'
        (hwo.2.1 _ hm) (Value.LC_openBody hβs (hcl.2.1 _ hm))
    · rw [Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed,
        Value.substDecl_openBody_fresh hT (hcomp _ (Or.inr rfl)) αs hok.closed']
      exact (ihopen 0 (ηs.map some)).2 (T_d.extendLfts ηs) (T_d.padArgs αs ηs) hok'
        hwo.2.2 (Value.LC_openBody hβs hcl.2.2)
  case ifThenElse =>
    intro s v w ihv ihw T_d αs hok hw hc
    unfold_wfr hw
    simp only [Value.Closed, Value.ClosedIn] at hc
    simp only [Value.substDecl]
    exact .ifThenElse rfl rfl (ihv _ _ hok hw.2.1 hc.1) (ihw _ _ hok hw.2.2 hc.2)

/-- The field types of a constructor at pointwise layout-equivalent type arguments are
    layout-equivalent. -/
theorem TypeDecl.fieldTypes_layoutEquivalent {D : DeclCtx} {T : String} {T_d : TypeDecl}
    {Δ : TyVarCtx} {αs : List (Option Lifetime)} {τs τs' : List Value} {n : Nat}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hl : ∀ i (hi : i < τs.length) (hi' : i < τs'.length),
      Value.LayoutEquivalent D τs[i] τs'[i])
    (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    {γs : List (Option Lifetime)} (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    Value.LayoutEquivalent D (T_d.fieldTypes n αs τs γs)[k]
      ((T_d.fieldTypes n αs τs' γs)[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hk
  obtain ⟨-, hctors, -⟩ := hok.decls.1 T T_d hd
  have hw := hctors _ hctor k hk'
  simpa only [TypeDecl.fieldTypes, List.getElem_map] using
    Value.substDecl_layoutEquivalent (T_d := T_d.ctorBinders n)
      ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
      hl hw.toLayoutBound.toL hw.closed

/-! ### Building types free of forbidden lifetimes -/

namespace ExtLftCtx.NoForbidden

variable {Γ : ExtLftCtx}

theorem notForbidden_coe {β : Option Lifetime} (h : Γ.NotForbidden β) :
    Γ.NotForbidden (LftVar.toFree? (LftVar.ofOpt β)) := by
  intro x hx
  rcases β with _ | b
  · simp [LftVar.ofOpt, LftVar.toFree?] at hx
  · have hb : b = x := by simpa [LftVar.ofOpt, LftVar.toFree?] using hx
    exact h x (by rw [hb])

theorem notForbidden_bind {β : Option Lifetime} (h : Γ.NotForbidden β) :
    Γ.NotForbidden (LftVar.toFree? (β >>= fun a => pure (LftVar.free a))) := by
  rw [LftVar.monadLift_eq_ofOpt]
  exact notForbidden_coe h

theorem mutBorrow_of {α : Option LftVar} {p c : Value} (hα : Γ.NotForbidden (LftVar.toFree? α))
    (hp : Γ.NoForbidden p) (hc : Γ.NoForbidden c) : Γ.NoForbidden (.mutBorrow α p c) :=
  ExtLftCtx.noForbidden_of_forall fun x hx => by
    simp only [Value.lifetimes, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hα x (by simpa [LftVar.freeLifetimes] using hx)
    · exact hp.not_mem hx
    · exact hc.not_mem hx

theorem mutLoan_of {α : Option LftVar} {τ : Value} (hα : Γ.NotForbidden (LftVar.toFree? α))
    (hτ : Γ.NoForbidden τ) : Γ.NoForbidden (.mutLoan α τ) :=
  ExtLftCtx.noForbidden_of_forall fun x hx => by
    simp only [Value.lifetimes, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hα x (by simpa [LftVar.freeLifetimes] using hx)
    · exact hτ.not_mem hx

theorem resBorrow_of {α β : Option LftVar} {p f : Value}
    (hα : Γ.NotForbidden (LftVar.toFree? α)) (hp : Γ.NoForbidden p)
    (hβ : Γ.NotForbidden (LftVar.toFree? β)) (hf : Γ.NoForbidden f) :
    Γ.NoForbidden (.resBorrow α p β f) :=
  ExtLftCtx.noForbidden_of_forall fun x hx => by
    simp only [Value.lifetimes, Finset.mem_union] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hα x (by simpa [LftVar.freeLifetimes] using hx)
    · exact hp.not_mem hx
    · exact hβ x (by simpa [LftVar.freeLifetimes] using hx)
    · exact hf.not_mem hx

theorem resLoan_of {α β : Option LftVar} {p c f : Value}
    (hα : Γ.NotForbidden (LftVar.toFree? α)) (hp : Γ.NoForbidden p) (hc : Γ.NoForbidden c)
    (hβ : Γ.NotForbidden (LftVar.toFree? β)) (hf : Γ.NoForbidden f) :
    Γ.NoForbidden (.resLoan α p c β f) :=
  ExtLftCtx.noForbidden_of_forall fun x hx => by
    simp only [Value.lifetimes, Finset.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact hα x (by simpa [LftVar.freeLifetimes] using hx)
    · exact hp.not_mem hx
    · exact hc.not_mem hx
    · exact hβ x (by simpa [LftVar.freeLifetimes] using hx)
    · exact hf.not_mem hx

end ExtLftCtx.NoForbidden

/-! ### Simplified types -/

section Expand

variable {D : DeclCtx} {Δ : TyVarCtx} (gs : SymbolId) (gb : Bool)

theorem Value.WellFormedL.expandFn' (hD : D.WellFormed) {v : Value} (hw : v.WellFormedL D Δ)
    (hc : v.Closed) : (v.expandFn gs gb).WellFormedL D Δ :=
  (Compat.wellFormedL_iff hD (Value.compat_expandRec gs gb v hw (Value.ClosedIn.toLCv hc)).symm
    hc).mp hw

theorem Value.shape_expandFn' {v : Value} (hw : v.WellFormedL D Δ) (hc : v.Closed) :
    (v.expandFn gs gb).shape = v.shape :=
  (Value.compat_expandRec gs gb v hw (Value.ClosedIn.toLCv hc)).toShape

/-- Endpoints of simplified compatible types are compatible. -/
theorem ExpandRel.compat_of {Γ Γ' : ExtLftCtx} {a b a' b' : Value}
    (ha : ExpandRel D Δ Γ (a.expandFn gs gb) a') (hb : ExpandRel D Δ Γ' (b.expandFn gs gb) b')
    (hab : Compat D a b) (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) (hca : a.Closed)
    (hcb : b.Closed) (hD : D.WellFormed) : Compat D a' b' :=
  Compat.ofShapeRec (ha.wf (Value.WellFormedL.expandFn' gs gb hD hwa hca))
    (hb.wf (Value.WellFormedL.expandFn' gs gb hD hwb hcb))
    (ha.closed (Value.ClosedIn.expandFn gs gb hca)) (hb.closed (Value.ClosedIn.expandFn gs gb hcb))
    (ha.shape_eq.symm.trans ((Value.shape_expandFn' gs gb hwa hca).trans (hab.toShape.trans
      ((Value.shape_expandFn' gs gb hwb hcb).symm.trans hb.shape_eq))))

end Expand

/-! ### Endpoints with replaced components -/

namespace ExpandRel

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}

theorem mutBorrow_congr {α : Option LftVar} {p c p' c' : Value}
    (hn : Γ.NoForbidden (.mutBorrow α p c)) (hw : (Value.mutBorrow α p c).WellFormedL D Δ)
    (hcl : (Value.mutBorrow α p c).Closed) (hp : ExpandRel D Δ Γ p p')
    (hc : ExpandRel D Δ Γ c c') : ExpandRel D Δ Γ (.mutBorrow α p c) (.mutBorrow α p' c') := by
  obtain ⟨hα, hnp, hnc⟩ := hn.mutBorrow_parts
  rw [Value.WellFormedL.mutBorrow_iff] at hw
  simp only [Value.Closed, Value.ClosedIn] at hcl
  refine Or.inr ⟨.mutBorrow rfl rfl hp.layout hc.layout, hn,
    ExtLftCtx.NoForbidden.mutBorrow_of hα (hp.noForbidden hnp) (hc.noForbidden hnc), ?_, ?_⟩
  · exact ⟨hcl.1, hp.closed hcl.2.1, hc.closed hcl.2.2⟩
  · rw [Value.WellFormedL.mutBorrow_iff]
    exact ⟨Compat.ofShapeRec (hp.wf hw.2.1) (hc.wf hw.2.2) (hp.closed hcl.2.1)
      (hc.closed hcl.2.2) (hp.shape_eq.symm.trans (hw.1.toShape.trans hc.shape_eq)),
      hp.wf hw.2.1, hc.wf hw.2.2⟩

theorem mutLoan_congr {α : Option LftVar} {τ τ' : Value}
    (hn : Γ.NoForbidden (.mutLoan α τ)) (hw : (Value.mutLoan α τ).WellFormedL D Δ)
    (hcl : (Value.mutLoan α τ).Closed) (hτ : ExpandRel D Δ Γ τ τ') :
    ExpandRel D Δ Γ (.mutLoan α τ) (.mutLoan α τ') := by
  obtain ⟨hα, hnτ⟩ := hn.mutLoan_parts
  rw [Value.WellFormedL.mutLoan_iff] at hw
  simp only [Value.Closed, Value.ClosedIn] at hcl
  refine Or.inr ⟨.mutLoan rfl rfl hτ.layout, hn,
    ExtLftCtx.NoForbidden.mutLoan_of hα (hτ.noForbidden hnτ), ?_, ?_⟩
  · exact ⟨hcl.1, hτ.closed hcl.2⟩
  · rw [Value.WellFormedL.mutLoan_iff]
    exact hτ.wf hw

theorem resBorrow_congr {α β : Option LftVar} {p f p' f' : Value}
    (hn : Γ.NoForbidden (.resBorrow α p β f)) (hw : (Value.resBorrow α p β f).WellFormedL D Δ)
    (hcl : (Value.resBorrow α p β f).Closed) (hp : ExpandRel D Δ Γ p p')
    (hf : ExpandRel D Δ Γ f f') :
    ExpandRel D Δ Γ (.resBorrow α p β f) (.resBorrow α p' β f') := by
  obtain ⟨hα, hnp, hβ, hnf⟩ := hn.resBorrow_parts
  rw [Value.WellFormedL.resBorrow_iff] at hw
  simp only [Value.Closed, Value.ClosedIn] at hcl
  refine Or.inr ⟨.resBorrow rfl rfl hp.layout hf.layout, hn,
    ExtLftCtx.NoForbidden.resBorrow_of hα (hp.noForbidden hnp) hβ (hf.noForbidden hnf), ?_, ?_⟩
  · exact ⟨hcl.1, hp.closed hcl.2.1, hcl.2.2.1, hf.closed hcl.2.2.2⟩
  · rw [Value.WellFormedL.resBorrow_iff]
    exact ⟨Compat.ofShapeRec (hp.wf hw.2.1) (hf.wf hw.2.2) (hp.closed hcl.2.1)
      (hf.closed hcl.2.2.2) (hp.shape_eq.symm.trans (hw.1.toShape.trans hf.shape_eq)),
      hp.wf hw.2.1, hf.wf hw.2.2⟩

end ExpandRel

/-! ### Field types at endpoints -/

theorem ExtLftCtx.NoForbidden.fieldTypes {Γ : ExtLftCtx} {T_d : TypeDecl} {n : Nat}
    {αs γs : List (Option Lifetime)} {τs : List Value}
    (hα : ∀ a, some a ∈ αs → a ∉ Γ.forbidden) (hγ : ∀ a, some a ∈ γs → a ∉ Γ.forbidden)
    (hτ : ∀ τ ∈ τs, Γ.NoForbidden τ) (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length) :
    Γ.NoForbidden (T_d.fieldTypes n αs τs γs)[k] :=
  ExtLftCtx.noForbidden_of_forall fun b hb => by
    rcases TypeDecl.mem_lifetimes_fieldTypes hk hb with h | h | ⟨v, hv, hb'⟩
    · exact hα b h
    · exact hγ b h
    · exact (hτ v hv).not_mem hb'

theorem ExtLftCtx.NoForbidden.cons_of {Γ : ExtLftCtx} {T : String} {n : Nat}
    {ts υs : List Value} (h : ∀ υ ∈ υs, Γ.NoForbidden υ) : Γ.NoForbidden (.cons T n ts υs) :=
  ExtLftCtx.noForbidden_of_forall fun x hx => by
    simp only [Value.lifetimes] at hx
    obtain ⟨υ, hυ, hxυ⟩ := (Values.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    exact (h υ hυ).not_mem hxυ

theorem ExtLftCtx.not_mem_of_notForbidden {Γ : ExtLftCtx} {αs : List (Option Lifetime)}
    (h : ∀ i (hi : i < αs.length), Γ.NotForbidden αs[i]) (a : Lifetime) (ha : some a ∈ αs) :
    a ∉ Γ.forbidden := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem ha
  exact h i hi a he

/-- The lifetimes bound by a fold are not forbidden in the premise context when the bindable
    lifetimes are not consumed. -/
theorem ExtLftCtx.not_mem_forbidden_withExists_sdiff {Γ : ExtLftCtx}
    (hX : Γ.exists ∩ Γ.consumed = ∅) {γs : List Lifetime} (hsub : γs.toFinset ⊆ Γ.exists)
    {a : Lifetime} (ha : a ∈ γs) : a ∉ (Γ.withExists (Γ.exists \ γs.toFinset)).forbidden := by
  intro hm
  simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.mem_union, Finset.mem_sdiff,
    List.mem_toFinset] at hm
  rcases hm with ⟨-, hn⟩ | hm
  · exact hn ha
  · exact Finset.notMem_empty a
      (hX ▸ Finset.mem_inter.mpr ⟨hsub (List.mem_toFinset.mpr ha), hm⟩)

theorem ExtLftCtx.not_mem_forbidden_existsArgs {Γ : ExtLftCtx} {T_d : TypeDecl} {n : Nat}
    {ρ : Option Lifetime} (hρ : Γ.NotForbidden ρ) (a : Lifetime)
    (ha : some a ∈ T_d.existsArgs n ρ) : a ∉ Γ.forbidden :=
  hρ a (List.eq_of_mem_replicate ha).symm

section Fields

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} (gs : SymbolId) (gb : Bool)

theorem ExpandRel.compat_self {a a' : Value} (h : ExpandRel D Δ Γ (a.expandFn gs gb) a')
    (hw : a.WellFormedL D Δ) (hc : a.Closed) (hD : D.WellFormed) : Compat D a a' :=
  (Value.compat_expandRec gs gb a hw (Value.ClosedIn.toLCv hc)).symm.trans
    (h.compat (Value.WellFormedL.expandFn' gs gb hD hw hc) (Value.ClosedIn.expandFn gs gb hc))

/-- The field types of a constructor at endpoints of the simplified type arguments are
    endpoints of the simplified field types, in every premise context in which the arguments
    are not forbidden. -/
theorem ExpandRel.fieldTypes (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat} (hn : n < T_d.constructors.length)
    {αs γs : List (Option Lifetime)} {τs τs₁ : List Value}
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ) (hc : ∀ τ ∈ τs, τ.Closed)
    (hlen : τs₁.length = τs.length)
    (h₁ : ∀ j (hj : j < τs₁.length) (hj' : j < τs.length),
      ExpandRel D Δ Γ (τs[j].expandFn gs gb) τs₁[j])
    (hnτ : ∀ τ ∈ τs, Γ.NoForbidden τ) {Γk : ExtLftCtx} (hFk : Γk.forbidden ⊆ Γ.forbidden)
    (hnα : ∀ a, some a ∈ αs → a ∉ Γk.forbidden) (hnγ : ∀ a, some a ∈ γs → a ∉ Γk.forbidden)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length)
    (hk₁ : k < (T_d.fieldTypes n αs τs₁ γs).length) :
    ExpandRel D Δ Γk ((T_d.fieldTypes n αs τs γs)[k].expandFn gs gb)
      (T_d.fieldTypes n αs τs₁ γs)[k] := by
  obtain ⟨⟨U_d, hu, hlenα, hlenτ⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hu
  have hwe : ∀ v ∈ τs.map (Value.expandFn gs gb), v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.WellFormedL.expandFn' gs gb hD (hargs u hu) (hc u hu)
  have hce : ∀ v ∈ τs.map (Value.expandFn gs gb), v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact Value.ClosedIn.expandFn gs gb (hc u hu)
  have hw₁ : ∀ v ∈ τs₁, v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (h₁ j hj (by omega)).wf (Value.WellFormedL.expandFn' gs gb hD
      (hargs _ (List.getElem_mem _)) (hc _ (List.getElem_mem _)))
  have hc₁ : ∀ v ∈ τs₁, v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (h₁ j hj (by omega)).closed (Value.ClosedIn.expandFn gs gb (hc _ (List.getElem_mem _)))
  have hn₁ : ∀ v ∈ τs₁, Γk.NoForbidden v := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ((h₁ j hj (by omega)).noForbidden
      ((hnτ _ (List.getElem_mem (by omega))).expandFn gs gb)).mono hFk
  have hok₀ : SubstWfOk D T_d Δ τs (τs.map (Value.expandFn gs gb)) := by
    refine ⟨hD, hlenτ, by simpa using hlenτ, hargs, hwe, ?_, hc, hce⟩
    rw [List.map_map]
    exact List.map_congr_left fun v hv =>
      (Value.shape_expandFn' gs gb (hargs v hv) (hc v hv)).symm
  have hok₁ : SubstWfOk D T_d Δ (τs.map (Value.expandFn gs gb)) τs₁ := by
    refine ⟨hD, by simpa using hlenτ, by omega, hwe, hw₁, ?_, hce, hc₁⟩
    refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
    simp only [List.getElem_map]
    exact (h₁ i (by simpa using hi') (by simpa using hi)).shape_eq
  have hl : ∀ i (hi : i < (τs.map (Value.expandFn gs gb)).length) (hi' : i < τs₁.length),
      Value.LayoutEquivalent D (τs.map (Value.expandFn gs gb))[i] τs₁[i] := by
    intro i hi hi'
    simp only [List.getElem_map]
    exact (h₁ i hi' (by simpa using hi)).layout
  have L₁ := TypeDecl.fieldTypes_expand_layoutEquivalent (αs := αs) (γs := γs) gs gb hok₀ hd hn
    k hk
  have L₂ := TypeDecl.fieldTypes_layoutEquivalent (αs := αs) (γs := γs) hok₁ hl hd hn k
    (by simpa only [TypeDecl.fieldTypes, List.length_map] using hk)
  refine Or.inr ⟨L₁.trans L₂, ?_, ExtLftCtx.NoForbidden.fieldTypes hnα hnγ hn₁ k hk₁,
    TypeDecl.fieldTypes_getElem_closed hD hd (Values.LC_iff.mpr hc₁) k hk₁,
    TypeDecl.fieldTypes_wellFormedL hD hd
      (Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα, by omega⟩, hw₁⟩) k hk₁
      (Values.LC_iff.mpr hc₁)⟩
  exact (ExtLftCtx.NoForbidden.fieldTypes hnα hnγ
    (fun v hv => (hnτ v hv).mono hFk) k hk).expandFn gs gb

end Fields

end BorrowCheck.BC

end
