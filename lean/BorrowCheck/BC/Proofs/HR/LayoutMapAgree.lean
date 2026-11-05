/-
  BorrowCheck.BC.Proofs.HR.LayoutMapAgree — two lifetime maps agreeing outside
  the layout annotations.

  Two lifetime maps which agree on the lifetimes of `τ` outside its layout
  annotations (`Value.lifetimes`), and on `∅` unless `τ` has all its lifetimes live
  (hence no `∅` outside its annotations), give layout-equivalent images of `τ`
  (`Value.layoutEquivalent_mapOptLifetimes_agree`).
-/
module

public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.AllValid

@[expose] public section

namespace BorrowCheck.BC

theorem LftLiveNonemptyV.ne_none {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonemptyV Γ α) : α ≠ none :=
  fun he => LftLiveNonemptyV_none (he ▸ h)

/-- Two lifetime maps agreeing on the free lifetime of `α`, and on `∅` unless `α` is
    not `∅`, agree on `α`. -/
theorem LftVar.mapFree_agree {k₁ k₂ : Option Lifetime → Option Lifetime}
    {α : Option LftVar} (hk : ∀ x ∈ LftVar.freeLifetimes α, k₁ (some x) = k₂ (some x))
    (h0 : k₁ none = k₂ none ∨ α ≠ none) :
    LftVar.mapFree k₁ α = LftVar.mapFree k₂ α := by
  rcases α with _ | (a | b)
  · rcases h0 with h0 | h0
    · simp only [LftVar.mapFree, h0]
    · exact absurd rfl h0
  · have := hk a (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    simp only [LftVar.mapFree, this]
  · rfl

/-- The constraints of a function pointer whose opened constraints are all live
    contain no `∅`. -/
theorem LftVarConstraint.AllLive.openBody_ne_none {Γ : LftCtx} {βs : List (Option Lifetime)}
    {C : List LftVarConstraint} (h : LftVarConstraint.AllLive Γ (LftVarConstraint.openBody βs C)) :
    ∀ c ∈ C, c.shorter ≠ none ∧ c.longer ≠ none := by
  intro c hc
  obtain ⟨α, β, he, hα, hβ⟩ := h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  simp only [LftVarConstraint.mk.injEq] at he
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [hn] at he
    rcases α with _ | α
    · exact hα
    · simp [LftVar.ofOpt] at he
  · rw [hn] at he
    rcases β with _ | β
    · exact hβ
    · simp [LftVar.ofOpt] at he

private theorem agree_foldl {k₁ k₂ : Option Lifetime → Option Lifetime} {τs : List Value}
    (hk : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, k₁ (some x) = k₂ (some x)) :
    ∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x) :=
  fun τ hτ x hx => hk x ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨τ, hτ, hx⟩))

/-- **Two lifetime maps agreeing outside the layout annotations give
    layout-equivalent images.** The maps agree on the lifetimes of `τ` outside its
    layout annotations, and on `∅` unless `τ` has all its lifetimes live in some
    context (then `τ` has no `∅` outside its annotations). -/
theorem Value.layoutEquivalent_mapOptLifetimes_agree {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    ∀ (τ : Value) (k₁ k₂ : Option Lifetime → Option Lifetime) (Ξ : LftCtx),
      τ.WellFormedL D Δ → τ.Closed → (∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x)) →
      (k₁ none = k₂ none ∨ τ.AllLiveLifetimes Ξ) →
      Value.LayoutEquivalent D (τ.mapOptLifetimes k₁) (τ.mapOptLifetimes k₂) := by
  have hlist : ∀ τs : List Value,
      (∀ τ ∈ τs, ∀ (k₁ k₂ : Option Lifetime → Option Lifetime) (Ξ : LftCtx),
        τ.WellFormedL D Δ → τ.Closed → (∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x)) →
        (k₁ none = k₂ none ∨ τ.AllLiveLifetimes Ξ) →
        Value.LayoutEquivalent D (τ.mapOptLifetimes k₁) (τ.mapOptLifetimes k₂)) →
      ∀ (k₁ k₂ : Option Lifetime → Option Lifetime) (Ξ : LftCtx),
      (∀ τ ∈ τs, τ.WellFormedL D Δ) → (∀ τ ∈ τs, τ.Closed) →
      (∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x)) →
      (k₁ none = k₂ none ∨ ∀ τ ∈ τs, τ.AllLiveLifetimes Ξ) →
      ∀ i (hi : i < (τs.map (Value.mapOptLifetimes k₁)).length)
        (hi' : i < (τs.map (Value.mapOptLifetimes k₂)).length),
        Value.LayoutEquivalent D (τs.map (Value.mapOptLifetimes k₁))[i]
          (τs.map (Value.mapOptLifetimes k₂))[i] := by
    intro τs ih k₁ k₂ Ξ hw hc hk h0 i hi _
    have hi₀ : i < τs.length := by simpa using hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem hi₀) k₁ k₂ Ξ (hw _ (List.getElem_mem hi₀))
      (hc _ (List.getElem_mem hi₀)) (hk _ (List.getElem_mem hi₀))
      (h0.imp_right fun h => h _ (List.getElem_mem hi₀))
  have hcompat : ∀ (k₁ k₂ : Option Lifetime → Option Lifetime) (t : Value),
      t.WellFormedL D Δ → t.Closed → Compat D (t.mapOptLifetimes k₁) (t.mapOptLifetimes k₂) :=
    fun k₁ k₂ t hw hc =>
      Compat.ofShapeRec ((Value.WellFormedL.mapOptLifetimes_iff hD t k₁ hc).mpr hw)
        ((Value.WellFormedL.mapOptLifetimes_iff hD t k₂ hc).mpr hw)
        ((Value.closedIn_mapOptLifetimes_iff k₁ t).mpr hc)
        ((Value.closedIn_mapOptLifetimes_iff k₂ t).mpr hc)
        (by rw [Value.shape_mapOptLifetimes, Value.shape_mapOptLifetimes])
  intro τ
  induction τ using Value.induct_open with
  | lit | var | symbolic =>
      intro k₁ k₂ _ _ _ _ _
      exact .refl (by simp only [Value.mapOptLifetimes])
  | tuple τs ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.tuple_iff] at hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      exact .tuple rfl rfl (by simp) (fun i hi => hlist τs ih k₁ k₂ Ξ hw hc (agree_foldl hk)
          (h0.imp_right Value.AllLiveLifetimes_tuple.mp) i hi (by simpa using hi))
  | mutBorrow α p c ihp ihc =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.mutBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inl hx)))
        (h0.imp_right fun h => (Value.AllLiveLifetimes_mutBorrow.mp h).1.ne_none)]
      exact .mutBorrow rfl rfl
        (ihp k₁ k₂ Ξ hw.2.1 hc.2.1 (fun x hx => hk x (Or.inl (Or.inr hx)))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_mutBorrow.mp h).2.1))
        (ihc k₁ k₂ Ξ hw.2.2 hc.2.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_mutBorrow.mp h).2.2))
  | shrBorrow α τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.shrBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl hx))
        (h0.imp_right fun h => (Value.AllLiveLifetimes_shrBorrow.mp h).1.ne_none)]
      exact .shrBorrow rfl rfl (ih k₁ k₂ Ξ hw hc.2 (fun x hx => hk x (Or.inr hx))
        (h0.imp_right fun h => (Value.AllLiveLifetimes_shrBorrow.mp h).2))
  | mutLoan α τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.mutLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl hx))
        (h0.imp_right fun h => (Value.AllLiveLifetimes_mutLoan.mp h).1.ne_none)]
      exact .mutLoan rfl rfl (ih k₁ k₂ Ξ hw hc.2 (fun x hx => hk x (Or.inr hx))
        (h0.imp_right fun h => (Value.AllLiveLifetimes_mutLoan.mp h).2))
  | shrLoan α τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.shrLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl hx))
        (h0.imp_right fun h => (Value.AllLiveLifetimes_shrLoan.mp h).1.ne_none)]
      exact .shrLoan rfl rfl (ih k₁ k₂ Ξ hw hc.2 (fun x hx => hk x (Or.inr hx))
        (h0.imp_right fun h => (Value.AllLiveLifetimes_shrLoan.mp h).2))
  | resBorrow α p β f ihp ihf =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.resBorrow_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inl (Or.inl hx))))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resBorrow.mp h).1.ne_none),
        LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inr hx)))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resBorrow.mp h).2.1.ne_none)]
      exact .resBorrow rfl rfl
        (ihp k₁ k₂ Ξ hw.2.1 hc.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx))))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resBorrow.mp h).2.2.1))
        (ihf k₁ k₂ Ξ hw.2.2 hc.2.2.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resBorrow.mp h).2.2.2))
  | resLoan α p c β f ihp ihc ihf =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.resLoan_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resLoan.mp h).1.ne_none),
        LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inr hx)))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resLoan.mp h).2.1.ne_none)]
      exact .resLoan rfl rfl
        (ihp k₁ k₂ Ξ hw.2.2.1 hc.2.1
          (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resLoan.mp h).2.2.1))
        (ihc k₁ k₂ Ξ hw.2.2.2.1 hc.2.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx))))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resLoan.mp h).2.2.2.1))
        (ihf k₁ k₂ Ξ hw.2.2.2.2 hc.2.2.2.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_resLoan.mp h).2.2.2.2))
  | box τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.box_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl
        (ih k₁ k₂ Ξ hw hc hk (h0.imp_right Value.AllLiveLifetimes_box.mp))
  | adt T αs τs ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      rw [Value.WellFormedL.adt_iff] at hw
      obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      have hαs : αs.map (LftVar.mapFree k₁) = αs.map (LftVar.mapFree k₂) := by
        refine List.map_congr_left (fun α hα => LftVar.mapFree_agree (fun x hx => hk x
          (Or.inl ?_)) (h0.imp_right fun h => (Value.AllLiveLifetimes_adt.mp h).1 α hα |>.ne_none))
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hx⟩
      simp only [Value.mapOptLifetimes, hαs]
      exact .adt rfl rfl hd (by simp)
        (fun i hi => hlist τs ih k₁ k₂ Ξ hws hc.2 (agree_foldl (fun x hx => hk x (Or.inr hx)))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_adt.mp h).2) i hi (by simpa using hi))
  | cons T n τs υs _ ihυ =>
      intro k₁ k₂ Ξ hw hc hk h0
      rw [Value.WellFormedL.cons_iff] at hw
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (fun i hi => hlist υs ihυ k₁ k₂ Ξ hw.2.2 hc.2 (agree_foldl hk)
          (h0.imp_right Value.AllLiveLifetimes_cons.mp) i hi (by simpa using hi))
      have hi₀ : i < τs.length := by simpa using hi
      simp only [List.getElem_map]
      exact hcompat k₁ k₂ _ (hw.1 _ (List.getElem_mem hi₀)) (hc.1 _ (List.getElem_mem hi₀))
  | bot τ _ =>
      intro k₁ k₂ _ hw hc _ _
      simp only [Value.WellFormedL.bot_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.mapOptLifetimes]
      exact .bot rfl rfl (hcompat k₁ k₂ τ hw hc)
  | fnPtr n C τs τ _ _ ihopen =>
      intro k₁ k₂ Ξ hw hc hk h0
      classical
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Value.fnPtr n C τs τ).fullLifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimes k₁).fullLifetimes ∪
          ((Value.fnPtr n C τs τ).mapOptLifetimes k₂).fullLifetimes ∪ Ξ.lifetimes) n
      have hfrΞ : Fresh n ηs (Ξ.lifetimes ∪ (Value.fnPtr n C τs τ).fullLifetimes) := by
        refine ⟨hlenη, hnd, Finset.eq_empty_of_forall_notMem fun a ha => ?_⟩
        rw [Finset.mem_inter, List.mem_toFinset, Finset.mem_union] at ha
        refine hfr a ha.1 ?_
        simp only [Finset.mem_union]
        rcases ha.2 with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inl h))
      have hstar := h0.imp_right fun h => Value.AllLiveLifetimes.fnPtr_forall h
        (hfrΞ.mono (Finset.union_subset_union subset_rfl (Value.lifetimes_subset_fullLifetimes _)))
      let k₁' : Option Lifetime → Option Lifetime := fun o =>
        match o with
        | some a => if a ∈ ηs then some a else k₁ (some a)
        | none => k₁ none
      let k₂' : Option Lifetime → Option Lifetime := fun o =>
        match o with
        | some a => if a ∈ ηs then some a else k₂ (some a)
        | none => k₂ none
      have hηmap₁ : (ηs.map some).map k₁' = ηs.map some := by
        simp only [List.map_map]
        exact List.map_congr_left (fun a ha => by simp [k₁', ha])
      have hηmap₂ : (ηs.map some).map k₂' = ηs.map some := by
        simp only [List.map_map]
        exact List.map_congr_left (fun a ha => by simp [k₂', ha])
      have hcomp : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ x.fullLifetimes,
          a ∈ (Value.fnPtr n C τs τ).fullLifetimes := by
        intro x hx a ha
        simp only [Value.fullLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (Values.mem_foldl_fullLifetimes hx ha))
        · exact Or.inr ha
      have hnotη : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ x.fullLifetimes, a ∉ ηs := fun x hx a ha haη =>
        hfr a haη (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (hcomp x hx a ha))))
      have hopen₁ : ∀ x, (x ∈ τs ∨ x = τ) →
          (x.mapOptLifetimes k₁).openBody (ηs.map some) =
            (x.openBody (ηs.map some)).mapOptLifetimes k₁' := by
        intro x hx
        simp only [Value.openBody]
        rw [Value.mapOptLifetimes_openLft, hηmap₁,
          Value.mapOptLifetimes_congr (f := k₁) (g := k₁') rfl x
            (fun a ha => by simp [k₁', hnotη x hx a ha])]
      have hopen₂ : ∀ x, (x ∈ τs ∨ x = τ) →
          (x.mapOptLifetimes k₂).openBody (ηs.map some) =
            (x.openBody (ηs.map some)).mapOptLifetimes k₂' := by
        intro x hx
        simp only [Value.openBody]
        rw [Value.mapOptLifetimes_openLft, hηmap₂,
          Value.mapOptLifetimes_congr (f := k₂) (g := k₂') rfl x
            (fun a ha => by simp [k₂', hnotη x hx a ha])]
      have hwo := Value.WellFormedL.fnPtr_open hD hw hc (ηs.map some) (by simpa using hlenη)
      have hcl := hc
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl
      have hβ : (ηs.map some).length = n := by simpa using hlenη
      have hagreeO : ∀ x, (x ∈ τs ∨ x = τ) →
          ∀ a ∈ (x.openBody (ηs.map some)).lifetimes, k₁' (some a) = k₂' (some a) := by
        intro x hx a ha
        rcases (Value.mem_lifetimes_openLft ηs x 0 a).2 ha with ha | ha
        · have ha' : a ∉ ηs := hnotη x hx a (Value.lifetimes_subset_fullLifetimes x ha)
          have hk' : k₁ (some a) = k₂ (some a) := hk a (by
            simp only [Value.lifetimes, Finset.mem_union]
            rcases hx with hx | rfl
            · exact Or.inl (Or.inr ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨x, hx, ha⟩)))
            · exact Or.inr ha)
          simp [k₁', k₂', ha', hk']
        · simp [k₁', k₂', ha]
      have hC : LftVarConstraint.mapFree k₁ C = LftVarConstraint.mapFree k₂ C := by
        simp only [LftVarConstraint.mapFree]
        refine List.map_congr_left (fun c hc' => ?_)
        have hne := hstar.imp_right fun h =>
          LftVarConstraint.AllLive.openBody_ne_none h.1 c hc'
        have hs := LftVar.mapFree_agree (k₁ := k₁) (k₂ := k₂) (α := c.shorter)
          (fun x hx => hk x (by
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inl hx⟩))))
          (hne.imp_right And.left)
        have hl := LftVar.mapFree_agree (k₁ := k₁) (k₂ := k₂) (α := c.longer)
          (fun x hx => hk x (by
            simp only [Value.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inr hx⟩))))
          (hne.imp_right And.right)
        rw [hs, hl]
      simp only [Value.mapOptLifetimes, hC]
      refine Value.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
        (fun a ha => ?_) (fun i hi => ?_) ?_
      · have h₁ := fun h => hfr a ha (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ h)))
        have h₂ := fun h => hfr a ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        simp only [Value.mapOptLifetimes, hC] at h₁ h₂
        simp only [Finset.mem_union, not_or]
        exact ⟨h₁, h₂⟩
      · have hi₀ : i < τs.length := by simpa using hi
        have hx : τs[i] ∈ τs ∨ τs[i] = τ := Or.inl (List.getElem_mem hi₀)
        simp only [List.getElem_map]
        rw [hopen₁ _ hx, hopen₂ _ hx]
        exact (ihopen 0 (ηs.map some)).1 _ (List.getElem_mem hi₀) k₁' k₂' (Ξ.addLives ηs)
          (hwo.2.1 _ (List.getElem_mem hi₀))
          (Value.LC_openBody hβ (hcl.2.1 _ (List.getElem_mem hi₀))) (hagreeO _ hx)
          (hstar.imp_right fun h => h.2.1 _ (List.getElem_mem hi₀))
      · rw [hopen₁ τ (Or.inr rfl), hopen₂ τ (Or.inr rfl)]
        exact (ihopen 0 (ηs.map some)).2 k₁' k₂' (Ξ.addLives ηs) hwo.2.2
          (Value.LC_openBody hβ hcl.2.2) (hagreeO τ (Or.inr rfl))
          (hstar.imp_right fun h => h.2.2)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Value.WellFormedL.ifThenElse_iff] at hw
      simp only [Value.Closed, Value.ClosedIn] at hc
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse rfl rfl
        (ih₀ k₁ k₂ Ξ hw.2.1 hc.1 (fun x hx => hk x (Or.inl hx))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_ifThenElse.mp h).1))
        (ih₁ k₁ k₂ Ξ hw.2.2 hc.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Value.AllLiveLifetimes_ifThenElse.mp h).2))

end BorrowCheck.BC
