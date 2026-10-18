/-
  BorrowCheck.BC.Proofs.Ghost.LayoutBridge — two lifetime images of a type which
  agree outside the layout annotations are layout-equivalent.

  The instantiation of a declaration (`Value.substDecl`, through which every
  transport of a typing derivation along a lifetime map goes) maps the layout
  annotations of a type (the type carried by `⊥`, the type arguments of a
  constructor application), whereas `Value.endDeadLifetimes`, the γ-instances of
  the function-pointer invariant and the collapse map leave them unchanged
  (`Value.mapOptLifetimesNoLayout`). `Value.layoutEquivalent_mapNoLayout_mapOpt`
  bridges the two: images `(τ.mapOptLifetimesNoLayout g).mapOptLifetimes f` which
  agree outside the layout annotations are layout-equivalent, hence subtypes of
  each other and equally forgettable (`Value.LayoutEquivalent.subtype`,
  `Value.LayoutEquivalent.forgettable`).
-/
module

public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.Transitivity
public import Mathlib.Data.Finset.Option

@[expose] public section

namespace BorrowCheck.BC

open Classical

private theorem LftVar.mapFree_comp_eq {g₁ f₁ g₂ f₂ : Option Lifetime → Option Lifetime}
    (h0 : f₁ (g₁ none) = f₂ (g₂ none)) {α : Option LftVar}
    (hα : ∀ x ∈ LftVar.freeLifetimes α, f₁ (g₁ (some x)) = f₂ (g₂ (some x))) :
    LftVar.mapFree f₁ (LftVar.mapFree g₁ α) = LftVar.mapFree f₂ (LftVar.mapFree g₂ α) := by
  rw [LftVar.mapFree_mapFree, LftVar.mapFree_mapFree]
  rcases α with _ | (a | b)
  · simp [LftVar.mapFree, Function.comp_apply, h0]
  · have := hα a (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp [LftVar.mapFree, Function.comp_apply, this]
  · rfl

private theorem fix_foldl' {P : Lifetime → Prop} {τs : List Value}
    (hk : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, P x) :
    ∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, P x :=
  fun τ hτ x hx => hk x ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨τ, hτ, hx⟩))

private theorem fixOn_eq_of_not_mem {ηs : List Lifetime} (f : Option Lifetime → Option Lifetime)
    {o : Option Lifetime} (ho : ∀ b, o = some b → b ∉ ηs) : Lifetime.fixOn ηs f o = f o := by
  rcases o with _ | b
  · rfl
  · exact Lifetime.fixOn_of_not_mem f (ho b rfl)

/-- **Lifetime images agreeing outside the layout annotations are
    layout-equivalent.** For a well-formed closed `τ`, the images
    `(τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes f₁` and
    `(τ.mapOptLifetimesNoLayout g₂).mapOptLifetimes f₂` are layout-equivalent as
    soon as `f₁ ∘ g₁` and `f₂ ∘ g₂` agree on `∅` and on the lifetimes of `τ`
    outside its layout annotations. -/
theorem Value.layoutEquivalent_mapNoLayout_mapOpt {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    ∀ τ : Value, τ.WellFormedL D Δ → τ.Closed →
      ∀ g₁ f₁ g₂ f₂ : Option Lifetime → Option Lifetime,
        f₁ (g₁ none) = f₂ (g₂ none) →
        (∀ x ∈ τ.lifetimes, f₁ (g₁ (some x)) = f₂ (g₂ (some x))) →
        Value.LayoutEquivalent D ((τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes f₁)
          ((τ.mapOptLifetimesNoLayout g₂).mapOptLifetimes f₂) := by
  have hcompat : ∀ (f₁ f₂ : Option Lifetime → Option Lifetime) (τ : Value),
      τ.WellFormedL D Δ → τ.Closed →
      Compat D (τ.mapOptLifetimes f₁) (τ.mapOptLifetimes f₂) := fun f₁ f₂ τ hw hc =>
    .trans (.symm (Value.compat_mapOptLifetimesRec hD f₁ hw hc (Value.LC_mapOptLifetimes f₁ τ hc)))
      (Value.compat_mapOptLifetimesRec hD f₂ hw hc (Value.LC_mapOptLifetimes f₂ τ hc))
  have hlist : ∀ τs : List Value,
      (∀ τ ∈ τs, τ.WellFormedL D Δ → τ.Closed →
        ∀ g₁ f₁ g₂ f₂ : Option Lifetime → Option Lifetime,
          f₁ (g₁ none) = f₂ (g₂ none) →
          (∀ x ∈ τ.lifetimes, f₁ (g₁ (some x)) = f₂ (g₂ (some x))) →
          Value.LayoutEquivalent D ((τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes f₁)
            ((τ.mapOptLifetimesNoLayout g₂).mapOptLifetimes f₂)) →
      (∀ τ ∈ τs, τ.WellFormedL D Δ) → (∀ τ ∈ τs, τ.Closed) →
      ∀ g₁ f₁ g₂ f₂ : Option Lifetime → Option Lifetime,
        f₁ (g₁ none) = f₂ (g₂ none) →
        (∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, f₁ (g₁ (some x)) = f₂ (g₂ (some x))) →
        ∀ i (hi : i < ((τs.map (Value.mapOptLifetimesNoLayout g₁)).map
            (Value.mapOptLifetimes f₁)).length)
          (hi' : i < ((τs.map (Value.mapOptLifetimesNoLayout g₂)).map
            (Value.mapOptLifetimes f₂)).length),
          Value.LayoutEquivalent D
            ((τs.map (Value.mapOptLifetimesNoLayout g₁)).map (Value.mapOptLifetimes f₁))[i]
            ((τs.map (Value.mapOptLifetimesNoLayout g₂)).map (Value.mapOptLifetimes f₂))[i] := by
    intro τs ih hw hc g₁ f₁ g₂ f₂ h0 hk i hi _
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
      g₁ f₁ g₂ f₂ h0 (hk _ (List.getElem_mem hi))
  intro τ
  induction τ using Value.induct_open with
  | lit | var | symbolic =>
      intro _ _ g₁ f₁ g₂ f₂ _ _
      exact .refl (by simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout])
  | tuple τs ih =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.tuple_iff] at hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes] at hk
      exact .tuple (by simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes])
        (by simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]) (by simp)
        (fun i hi => hlist τs ih hw hc g₁ f₁ g₂ f₂ h0 (fix_foldl' hk) i
          (by simpa using hi) (by simpa using hi))
  | mutBorrow α p c ihp ihc =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      rw [LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl (Or.inl hx)))]
      exact .mutBorrow rfl rfl
        (ihp hw.2.1 hc.2.1 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inl (Or.inr hx))))
        (ihc hw.2.2 hc.2.2 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inr hx)))
  | shrBorrow α τ ih =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.shrBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      rw [LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl hx))]
      exact .shrBorrow rfl rfl (ih hw hc.2 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inr hx)))
  | mutLoan α τ ih =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      rw [LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl hx))]
      exact .mutLoan rfl rfl (ih hw hc.2 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inr hx)))
  | shrLoan α τ ih =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      rw [LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl hx))]
      exact .shrLoan rfl rfl (ih hw hc.2 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inr hx)))
  | resBorrow α p β f' ihp ihf =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      rw [LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl (Or.inl (Or.inl hx)))),
        LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resBorrow rfl rfl
        (ihp hw.2.1 hc.2.1 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx)))))
        (ihf hw.2.2 hc.2.2.2 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inr hx)))
  | resLoan α p c β f' ihp ihc ihf =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      rw [LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        LftVar.mapFree_comp_eq h0 (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resLoan rfl rfl
        (ihp hw.2.2.1 hc.2.1 g₁ f₁ g₂ f₂ h0
          (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
        (ihc hw.2.2.2.1 hc.2.2.1 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx)))))
        (ihf hw.2.2.2.2 hc.2.2.2.2 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inr hx)))
  | box τ ih =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.box_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes] at hk
      exact .box (by simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes])
        (by simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes])
        (ih hw hc g₁ f₁ g₂ f₂ h0 hk)
  | adt T αs τs ih =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      rw [Value.WellFormedL.adt_iff] at hw
      obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      have hαs : (αs.map (LftVar.mapFree g₁)).map (LftVar.mapFree f₁) =
          (αs.map (LftVar.mapFree g₂)).map (LftVar.mapFree f₂) := by
        simp only [List.map_map]
        refine List.map_congr_left fun α hα => ?_
        simp only [Function.comp_apply]
        refine LftVar.mapFree_comp_eq h0 fun x hx => hk x (Or.inl ?_)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hx⟩
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes, hαs]
      exact .adt rfl rfl hd (by simp)
        (fun i hi => hlist τs ih hws hc.2 g₁ f₁ g₂ f₂ h0
          (fix_foldl' (fun x hx => hk x (Or.inr hx))) i (by simpa using hi) (by simpa using hi))
  | cons T n τs υs _ ihυ =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      rw [Value.WellFormedL.cons_iff] at hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (fun i hi => hlist υs ihυ hw.2.2 hc.2 g₁ f₁ g₂ f₂ h0 (fix_foldl' hk) i
          (by simpa using hi) (by simpa using hi))
      simp only [List.getElem_map]
      simp only [List.length_map] at hi
      exact hcompat f₁ f₂ _ (hw.1 _ (List.getElem_mem hi)) (hc.1 _ (List.getElem_mem hi))
  | bot τ _ =>
      intro hw hc g₁ f₁ g₂ f₂ _ _
      simp only [Value.WellFormedL.bot_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      exact .bot (by simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes])
        (by simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes])
        (hcompat f₁ f₂ τ hw hc)
  | fnPtr n C τs τ _ _ ihopen =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      let v := Value.fnPtr n C τs τ
      let S : Finset Lifetime := v.allLifetimes ∪
        (v.mapOptLifetimesNoLayout g₁).allLifetimes ∪ (v.mapOptLifetimesNoLayout g₂).allLifetimes ∪
        ((v.mapOptLifetimesNoLayout g₁).mapOptLifetimes f₁).allLifetimes ∪
        ((v.mapOptLifetimesNoLayout g₂).mapOptLifetimes f₂).allLifetimes ∪
        (g₁ none).toFinset ∪ (g₂ none).toFinset ∪
        v.lifetimes.biUnion (fun a => (g₁ (some a)).toFinset ∪ (g₂ (some a)).toFinset)
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list S n
      have hfrS : ∀ a ∈ ηs, ∀ {T : Finset Lifetime}, T ⊆ S → a ∉ T :=
        fun a ha T hT hm => hfr a ha (hT hm)
      have hcompAll : ∀ (C' : List LftVarConstraint) (X : List Value) (y : Value) (x : Value),
          (x ∈ X ∨ x = y) → ∀ a ∈ x.allLifetimes, a ∈ (Value.fnPtr n C' X y).allLifetimes := by
        intro C' X y x hx a ha
        simp only [Value.allLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes hx ha))
        · exact Or.inr ha
      have hcompLft : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ x.lifetimes, a ∈ v.lifetimes := by
        intro x hx a ha
        simp only [v, Value.lifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨x, hx, ha⟩)))
        · exact Or.inr ha
      -- the constraints are mapped alike
      have hC : LftVarConstraint.mapFree f₁ (LftVarConstraint.mapFree g₁ C) =
          LftVarConstraint.mapFree f₂ (LftVarConstraint.mapFree g₂ C) := by
        simp only [LftVarConstraint.mapFree, List.map_map]
        refine List.map_congr_left fun c hc' => ?_
        have hs := LftVar.mapFree_comp_eq (g₁ := g₁) (f₁ := f₁) (g₂ := g₂) (f₂ := f₂) h0
          (α := c.shorter) fun x hx => hk x (by
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inl hx⟩)))
        have hl := LftVar.mapFree_comp_eq (g₁ := g₁) (f₁ := f₁) (g₂ := g₂) (f₂ := f₂) h0
          (α := c.longer) fun x hx => hk x (by
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inr hx⟩)))
        simp only [Function.comp_apply, hs, hl]
      -- opening commutes with the maps fixed on `ηs`
      have hopen : ∀ (g f : Option Lifetime → Option Lifetime) (x : Value),
          (∀ a ∈ ηs, a ∉ x.allLifetimes) →
          (∀ a ∈ ηs, a ∉ (x.mapOptLifetimesNoLayout g).allLifetimes) →
          ((x.mapOptLifetimesNoLayout g).mapOptLifetimes f).openBody (ηs.map some) =
            ((x.openBody (ηs.map some)).mapOptLifetimesNoLayout (Lifetime.fixOn ηs g)).mapOptLifetimes
              (Lifetime.fixOn ηs f) := by
        intro g f x hx hxg
        rw [← Value.mapOptLifetimes_fixOn f (τ := x.mapOptLifetimesNoLayout g) hxg,
          ← Value.mapOptLifetimesNoLayout_fixOn g (τ := x) hx]
        simp only [Value.openBody]
        rw [Value.mapOptLifetimesNoLayout_openLft _ _ (Lifetime.fixOn_map ηs g),
          Value.mapOptLifetimes_openLft, Lifetime.fixOn_map]
      have hwo := Value.WellFormedL.fnPtr_open hD hw hc (ηs.map some) (by simpa using hlenη)
      have hcl := hc
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl
      have hβ : (ηs.map some).length = n := by simpa using hlenη
      -- the hypotheses for the opened components
      have hnone : ∀ (g f : Option Lifetime → Option Lifetime),
          (∀ b, g none = some b → b ∉ ηs) →
          Lifetime.fixOn ηs f (Lifetime.fixOn ηs g none) = f (g none) := by
        intro g f hg
        rw [Lifetime.fixOn_none, fixOn_eq_of_not_mem f hg]
      have h0' : Lifetime.fixOn ηs f₁ (Lifetime.fixOn ηs g₁ none) =
          Lifetime.fixOn ηs f₂ (Lifetime.fixOn ηs g₂ none) := by
        rw [hnone g₁ f₁ (fun b hb hbη => hfrS b hbη (T := (g₁ none).toFinset)
            (by intro z hz; simp [S, hz]) (by simp [hb])),
          hnone g₂ f₂ (fun b hb hbη => hfrS b hbη (T := (g₂ none).toFinset)
            (by intro z hz; simp [S, hz]) (by simp [hb])), h0]
      have hk' : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ (x.openBody (ηs.map some)).lifetimes,
          Lifetime.fixOn ηs f₁ (Lifetime.fixOn ηs g₁ (some a)) =
            Lifetime.fixOn ηs f₂ (Lifetime.fixOn ηs g₂ (some a)) := by
        intro x hx a ha
        rcases (Value.mem_lifetimes_openLft ηs x 0 a).2 ha with ha | ha
        · have hav : a ∈ v.lifetimes := hcompLft x hx a ha
          have haη : a ∉ ηs := fun haη => hfrS a haη (T := v.allLifetimes)
            (by intro z hz; simp [S, hz]) (Value.lifetimes_subset_allLifetimes v hav)
          rw [Lifetime.fixOn_of_not_mem g₁ haη, Lifetime.fixOn_of_not_mem g₂ haη]
          have himg : ∀ (g : Option Lifetime → Option Lifetime),
              (∀ b, g (some a) = some b → b ∈ S) →
              ∀ b, g (some a) = some b → b ∉ ηs :=
            fun g hg b hb hbη => hfr b hbη (hg b hb)
          rw [fixOn_eq_of_not_mem f₁ (himg g₁ (fun b hb => by
              simp only [S, Finset.mem_union, Finset.mem_biUnion]
              exact Or.inr ⟨a, hav, Or.inl (by simp [hb])⟩)),
            fixOn_eq_of_not_mem f₂ (himg g₂ (fun b hb => by
              simp only [S, Finset.mem_union, Finset.mem_biUnion]
              exact Or.inr ⟨a, hav, Or.inr (by simp [hb])⟩))]
          exact hk a hav
        · simp [Lifetime.fixOn, ha]
      have hηx : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ ηs, a ∉ x.allLifetimes :=
        fun x hx a ha hm => hfrS a ha (T := v.allLifetimes) (by intro z hz; simp [S, hz])
          (hcompAll C τs τ x hx a hm)
      have hηg : ∀ (g : Option Lifetime → Option Lifetime), (∀ a ∈ ηs,
          a ∉ (v.mapOptLifetimesNoLayout g).allLifetimes) →
          ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ ηs, a ∉ (x.mapOptLifetimesNoLayout g).allLifetimes := by
        intro g hg x hx a ha hm
        refine hg a ha ?_
        simp only [v, Value.mapOptLifetimesNoLayout]
        rcases hx with hx | rfl
        · exact hcompAll _ _ _ _ (Or.inl (List.mem_map_of_mem hx)) a hm
        · exact hcompAll _ _ _ _ (Or.inr rfl) a hm
      have hηg₁ := hηg g₁ fun a ha => hfrS a ha (by intro z hz; simp [S, hz])
      have hηg₂ := hηg g₂ fun a ha => hfrS a ha (by intro z hz; simp [S, hz])
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes, hC]
      refine Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
        (fun a ha => ?_) (fun i hi => ?_) ?_
      · have h₁ := hfrS a ha (T := ((v.mapOptLifetimesNoLayout g₁).mapOptLifetimes f₁).allLifetimes)
          (by intro z hz; simp [S, hz])
        have h₂ := hfrS a ha (T := ((v.mapOptLifetimesNoLayout g₂).mapOptLifetimes f₂).allLifetimes)
          (by intro z hz; simp [S, hz])
        simp only [v, Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes, hC] at h₁ h₂
        simp only [Finset.mem_union, not_or]
        exact ⟨h₁, h₂⟩
      · have hi' : i < τs.length := by simpa using hi
        have hx : τs[i] ∈ τs ∨ τs[i] = τ := Or.inl (List.getElem_mem hi')
        simp only [List.getElem_map]
        rw [hopen g₁ f₁ _ (hηx _ hx) (hηg₁ _ hx), hopen g₂ f₂ _ (hηx _ hx) (hηg₂ _ hx)]
        exact (ihopen 0 (ηs.map some)).1 _ (List.getElem_mem hi') (hwo.2.1 _ (List.getElem_mem hi'))
          (Value.LC_openBody hβ (hcl.2.1 _ (List.getElem_mem hi'))) _ _ _ _ h0' (hk' _ hx)
      · rw [hopen g₁ f₁ τ (hηx τ (Or.inr rfl)) (hηg₁ τ (Or.inr rfl)),
          hopen g₂ f₂ τ (hηx τ (Or.inr rfl)) (hηg₂ τ (Or.inr rfl))]
        exact (ihopen 0 (ηs.map some)).2 hwo.2.2 (Value.LC_openBody hβ hcl.2.2) _ _ _ _ h0'
          (hk' τ (Or.inr rfl))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw hc g₁ f₁ g₂ f₂ h0 hk
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimes]
      exact .ifThenElse (s := s) rfl rfl
        (ih₀ hw.2.1 hc.1 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inl hx)))
        (ih₁ hw.2.2 hc.2 g₁ f₁ g₂ f₂ h0 (fun x hx => hk x (Or.inr hx)))

/-- `Value.layoutEquivalent_mapNoLayout_mapOpt` against a plain
    `Value.mapOptLifetimesNoLayout` image (the collapse). -/
theorem Value.layoutEquivalent_mapNoLayout_mapOpt_noLayout {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {τ : Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    {g f c : Option Lifetime → Option Lifetime} (h0 : f (g none) = c none)
    (hk : ∀ x ∈ τ.lifetimes, f (g (some x)) = c (some x)) :
    Value.LayoutEquivalent D ((τ.mapOptLifetimesNoLayout g).mapOptLifetimes f)
      (τ.mapOptLifetimesNoLayout c) := by
  have h := Value.layoutEquivalent_mapNoLayout_mapOpt hD τ hw hc g f c (fun a => a) h0 hk
  rwa [Value.mapOptLifetimes_id] at h

end BorrowCheck.BC

end
