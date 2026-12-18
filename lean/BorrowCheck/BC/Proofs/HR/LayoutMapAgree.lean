/-
  BorrowCheck.BC.Proofs.HR.LayoutMapAgree — two lifetime maps agreeing outside
  the layout annotations.

  Two lifetime maps which agree on the lifetimes of `τ` outside its layout
  annotations (`Ty.lifetimes`), and on `∅` unless `τ` has all its lifetimes live
  (hence no `∅` outside its annotations), give layout-equivalent images of `τ`
  (`Ty.layoutEquivalent_mapOptLifetimes_agree`).
-/
module

public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.AllValid

@[expose] public section

namespace BorrowCheck.BC

theorem LftLiveOptV.ne_none {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveOptV Γ α) : α ≠ none :=
  fun he => LftLiveOptV_none (he ▸ h)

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
    {C : List LftVarConstraint} (h : LftVarConstraint.AllLive Γ (LftVarConstraint.open βs 0 C)) :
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

private theorem agree_foldl {k₁ k₂ : Option Lifetime → Option Lifetime} {τs : List Ty}
    (hk : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, k₁ (some x) = k₂ (some x)) :
    ∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x) :=
  fun τ hτ x hx => hk x ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨τ, hτ, hx⟩))

/-- **Two lifetime maps agreeing outside the layout annotations give
    layout-equivalent images.** The maps agree on the lifetimes of `τ` outside its
    layout annotations, and on `∅` unless `τ` has all its lifetimes live in some
    context (then `τ` has no `∅` outside its annotations). -/
theorem Ty.layoutEquivalent_mapOptLifetimes_agree {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    ∀ (τ : Ty) (k₁ k₂ : Option Lifetime → Option Lifetime) (Ξ : LftCtx),
      τ.WellFormedL D Δ → τ.Closed → (∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x)) →
      (k₁ none = k₂ none ∨ τ.LiveLifetimes Ξ) →
      Ty.LayoutEquivalent D (τ.mapOptLifetimes k₁) (τ.mapOptLifetimes k₂) := by
  have hlist : ∀ τs : List Ty,
      (∀ τ ∈ τs, ∀ (k₁ k₂ : Option Lifetime → Option Lifetime) (Ξ : LftCtx),
        τ.WellFormedL D Δ → τ.Closed → (∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x)) →
        (k₁ none = k₂ none ∨ τ.LiveLifetimes Ξ) →
        Ty.LayoutEquivalent D (τ.mapOptLifetimes k₁) (τ.mapOptLifetimes k₂)) →
      ∀ (k₁ k₂ : Option Lifetime → Option Lifetime) (Ξ : LftCtx),
      (∀ τ ∈ τs, τ.WellFormedL D Δ) → (∀ τ ∈ τs, τ.Closed) →
      (∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x)) →
      (k₁ none = k₂ none ∨ ∀ τ ∈ τs, τ.LiveLifetimes Ξ) →
      ∀ i (hi : i < (τs.map (Ty.mapOptLifetimes k₁)).length)
        (hi' : i < (τs.map (Ty.mapOptLifetimes k₂)).length),
        Ty.LayoutEquivalent D (τs.map (Ty.mapOptLifetimes k₁))[i]
          (τs.map (Ty.mapOptLifetimes k₂))[i] := by
    intro τs ih k₁ k₂ Ξ hw hc hk h0 i hi _
    have hi₀ : i < τs.length := by simpa using hi
    simp only [List.getElem_map]
    exact ih _ (List.getElem_mem hi₀) k₁ k₂ Ξ (hw _ (List.getElem_mem hi₀))
      (hc _ (List.getElem_mem hi₀)) (hk _ (List.getElem_mem hi₀))
      (h0.imp_right fun h => h _ (List.getElem_mem hi₀))
  have hcompat : ∀ (k₁ k₂ : Option Lifetime → Option Lifetime) (t : Ty),
      t.WellFormedL D Δ → t.Closed → Compat D (t.mapOptLifetimes k₁) (t.mapOptLifetimes k₂) :=
    fun k₁ k₂ t hw hc =>
      Compat.ofShapeRec ((Ty.WellFormedL.mapOptLifetimes_iff hD t k₁ hc).mpr hw)
        ((Ty.WellFormedL.mapOptLifetimes_iff hD t k₂ hc).mpr hw)
        ((Ty.closedIn_mapOptLifetimes_iff k₁ t).mpr hc)
        ((Ty.closedIn_mapOptLifetimes_iff k₂ t).mpr hc)
        (by rw [Ty.shape_mapOptLifetimes, Ty.shape_mapOptLifetimes])
  intro τ
  induction τ using Ty.induct_open with
  | lit | var | symbolic =>
      intro k₁ k₂ _ _ _ _ _
      exact .refl (by simp only [Ty.mapOptLifetimes])
  | tuple τs ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.tuple_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      simp only [Ty.lifetimes] at hk
      simp only [Ty.mapOptLifetimes]
      exact .tuple rfl rfl (by simp) (fun i hi => hlist τs ih k₁ k₂ Ξ hw hc (agree_foldl hk)
          (h0.imp_right Ty.LiveLifetimes_tuple.mp) i hi (by simpa using hi))
  | mutBorrow α p c ihp ihc =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.mutBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      simp only [Ty.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inl hx)))
        (h0.imp_right fun h => (Ty.LiveLifetimes_mutBorrow.mp h).1.ne_none)]
      exact .mutBorrow rfl rfl
        (ihp k₁ k₂ Ξ hw.2.1 hc.2.1 (fun x hx => hk x (Or.inl (Or.inr hx)))
          (h0.imp_right fun h => (Ty.LiveLifetimes_mutBorrow.mp h).2.1))
        (ihc k₁ k₂ Ξ hw.2.2 hc.2.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Ty.LiveLifetimes_mutBorrow.mp h).2.2))
  | shrBorrow α τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.shrBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      simp only [Ty.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl hx))
        (h0.imp_right fun h => (Ty.LiveLifetimes_shrBorrow.mp h).1.ne_none)]
      exact .shrBorrow rfl rfl (ih k₁ k₂ Ξ hw hc.2 (fun x hx => hk x (Or.inr hx))
        (h0.imp_right fun h => (Ty.LiveLifetimes_shrBorrow.mp h).2))
  | mutLoan α τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.mutLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      simp only [Ty.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl hx))
        (h0.imp_right fun h => (Ty.LiveLifetimes_mutLoan.mp h).1.ne_none)]
      exact .mutLoan rfl rfl (ih k₁ k₂ Ξ hw hc.2 (fun x hx => hk x (Or.inr hx))
        (h0.imp_right fun h => (Ty.LiveLifetimes_mutLoan.mp h).2))
  | shrLoan α τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.shrLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      simp only [Ty.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl hx))
        (h0.imp_right fun h => (Ty.LiveLifetimes_shrLoan.mp h).1.ne_none)]
      exact .shrLoan rfl rfl (ih k₁ k₂ Ξ hw hc.2 (fun x hx => hk x (Or.inr hx))
        (h0.imp_right fun h => (Ty.LiveLifetimes_shrLoan.mp h).2))
  | resBorrow α p β f ihp ihf =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.resBorrow_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      simp only [Ty.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inl (Or.inl hx))))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resBorrow.mp h).1.ne_none),
        LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inr hx)))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resBorrow.mp h).2.1.ne_none)]
      exact .resBorrow rfl rfl
        (ihp k₁ k₂ Ξ hw.2.1 hc.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx))))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resBorrow.mp h).2.2.1))
        (ihf k₁ k₂ Ξ hw.2.2 hc.2.2.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resBorrow.mp h).2.2.2))
  | resLoan α p c β f ihp ihc ihf =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.resLoan_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      simp only [Ty.mapOptLifetimes]
      rw [LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resLoan.mp h).1.ne_none),
        LftVar.mapFree_agree (fun x hx => hk x (Or.inl (Or.inr hx)))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resLoan.mp h).2.1.ne_none)]
      exact .resLoan rfl rfl
        (ihp k₁ k₂ Ξ hw.2.2.1 hc.2.1
          (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resLoan.mp h).2.2.1))
        (ihc k₁ k₂ Ξ hw.2.2.2.1 hc.2.2.1 (fun x hx => hk x (Or.inl (Or.inl (Or.inr hx))))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resLoan.mp h).2.2.2.1))
        (ihf k₁ k₂ Ξ hw.2.2.2.2 hc.2.2.2.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Ty.LiveLifetimes_resLoan.mp h).2.2.2.2))
  | box τ ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.box_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes] at hk
      simp only [Ty.mapOptLifetimes]
      exact .box rfl rfl
        (ih k₁ k₂ Ξ hw hc hk (h0.imp_right Ty.LiveLifetimes_box.mp))
  | adt T αs τs ih =>
      intro k₁ k₂ Ξ hw hc hk h0
      rw [Ty.WellFormedL.adt_iff] at hw
      obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      have hαs : αs.map (LftVar.mapFree k₁) = αs.map (LftVar.mapFree k₂) := by
        refine List.map_congr_left (fun α hα => LftVar.mapFree_agree (fun x hx => hk x
          (Or.inl ?_)) (h0.imp_right fun h => (Ty.LiveLifetimes_adt.mp h).1 α hα |>.ne_none))
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hx⟩
      simp only [Ty.mapOptLifetimes, hαs]
      exact .adt rfl rfl hd (by simp)
        (fun i hi => hlist τs ih k₁ k₂ Ξ hws hc.2 (agree_foldl (fun x hx => hk x (Or.inr hx)))
          (h0.imp_right fun h => (Ty.LiveLifetimes_adt.mp h).2) i hi (by simpa using hi))
  | cons T n τs υs _ ihυ =>
      intro k₁ k₂ Ξ hw hc hk h0
      rw [Ty.WellFormedL.cons_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      simp only [Ty.lifetimes] at hk
      simp only [Ty.mapOptLifetimes]
      refine .cons rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (fun i hi => hlist υs ihυ k₁ k₂ Ξ hw.2.2 hc.2 (agree_foldl hk)
          (h0.imp_right Ty.LiveLifetimes_cons.mp) i hi (by simpa using hi))
      have hi₀ : i < τs.length := by simpa using hi
      simp only [List.getElem_map]
      exact hcompat k₁ k₂ _ (hw.1 _ (List.getElem_mem hi₀)) (hc.1 _ (List.getElem_mem hi₀))
  | variants T τs V _ ihV =>
      intro k₁ k₂ Ξ hw hc hk h0
      have hwV := Ty.WellFormedL.variants_iff.mp hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      have hcτ := Tys.LC_iff.mp hc.1
      have hcV := Variants.LC_iff.mp hc.2
      have hkV : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, ∀ x ∈ υ.lifetimes, k₁ (some x) = k₂ (some x) :=
        fun υs hm υ hυ x hx => hk x (Ty.mem_lifetimes_variants.mpr ⟨υs, hm, υ, hυ, hx⟩)
      have h0V : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, k₁ none = k₂ none ∨ υ.LiveLifetimes Ξ :=
        fun υs hm υ hυ => h0.imp_right fun h => Ty.LiveLifetimes_variants.mp h υs hm υ hυ
      rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants]
      refine .variants rfl rfl (by simp) (fun i hi => ?_) (by simp)
        (fun n => by rw [Variants.lookup_map_optMap_eq_none, Variants.lookup_map_optMap_eq_none])
        (fun n υs υs' h h' => ?_) (fun n υs υs' h h' j hj hj' => ?_)
      · have hi₀ : i < τs.length := by simpa using hi
        simp only [List.getElem_map]
        exact hcompat k₁ k₂ _ (hwV.1 _ (List.getElem_mem hi₀)) (hcτ _ (List.getElem_mem hi₀))
      · obtain ⟨υs₁, e₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨υs₂, e₂, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        obtain rfl := Option.some.inj (e₁.symm.trans e₂)
        simp
      · obtain ⟨υs₁, e₁, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        obtain ⟨υs₂, e₂, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h'
        obtain rfl := Option.some.inj (e₁.symm.trans e₂)
        have hj₀ : j < υs₁.length := by simpa using hj
        simp only [List.getElem_map]
        have hm := Variants.lookup_mem e₁
        have hjm := List.getElem_mem hj₀
        exact ihV υs₁ hm _ hjm k₁ k₂ Ξ (hwV.2.2 υs₁ hm _ hjm) (hcV υs₁ hm _ hjm)
          (hkV υs₁ hm _ hjm) (h0V υs₁ hm _ hjm)
  | bot τ _ =>
      intro k₁ k₂ _ hw hc _ _
      simp only [Ty.WellFormedL.bot_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.mapOptLifetimes]
      exact .bot rfl rfl (hcompat k₁ k₂ τ hw hc)
  | fnPtr n C τs τ _ _ ihopen =>
      intro k₁ k₂ Ξ hw hc hk h0
      classical
      obtain ⟨ηs, hlenη, hnd, hfr⟩ := Lifetime.exists_fresh_list
        ((Ty.fnPtr n C τs τ).fullLifetimes ∪
          ((Ty.fnPtr n C τs τ).mapOptLifetimes k₁).fullLifetimes ∪
          ((Ty.fnPtr n C τs τ).mapOptLifetimes k₂).fullLifetimes ∪ Ξ.lifetimes) n
      have hstar := h0.imp_right fun h => Ty.LiveLifetimes.fnPtr_forall h ηs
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
          a ∈ (Ty.fnPtr n C τs τ).fullLifetimes := by
        intro x hx a ha
        simp only [Ty.fullLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hx ha))
        · exact Or.inr ha
      have hnotη : ∀ x, (x ∈ τs ∨ x = τ) → ∀ a ∈ x.fullLifetimes, a ∉ ηs := fun x hx a ha haη =>
        hfr a haη (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl
          (hcomp x hx a ha))))
      have hopen₁ : ∀ x, (x ∈ τs ∨ x = τ) →
          (x.mapOptLifetimes k₁).open (ηs.map some) =
            (x.open (ηs.map some)).mapOptLifetimes k₁' := by
        intro x hx
        rw [Ty.mapOptLifetimes_openLft, hηmap₁,
          Ty.mapOptLifetimes_congr (f := k₁) (g := k₁') rfl x
            (fun a ha => by simp [k₁', hnotη x hx a ha])]
      have hopen₂ : ∀ x, (x ∈ τs ∨ x = τ) →
          (x.mapOptLifetimes k₂).open (ηs.map some) =
            (x.open (ηs.map some)).mapOptLifetimes k₂' := by
        intro x hx
        rw [Ty.mapOptLifetimes_openLft, hηmap₂,
          Ty.mapOptLifetimes_congr (f := k₂) (g := k₂') rfl x
            (fun a ha => by simp [k₂', hnotη x hx a ha])]
      have hwo := Ty.WellFormedL.fnPtr_open hD hw hc (ηs.map some) (by simpa using hlenη)
      have hcl := hc
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl
      have hβ : (ηs.map some).length = n := by simpa using hlenη
      have hagreeO : ∀ x, (x ∈ τs ∨ x = τ) →
          ∀ a ∈ (x.open (ηs.map some)).lifetimes, k₁' (some a) = k₂' (some a) := by
        intro x hx a ha
        rcases (Ty.mem_lifetimes_openLft ηs x 0 a).2 ha with ha | ha
        · have ha' : a ∉ ηs := hnotη x hx a (Ty.lifetimes_subset_fullLifetimes x ha)
          have hk' : k₁ (some a) = k₂ (some a) := hk a (by
            simp only [Ty.lifetimes, Finset.mem_union]
            rcases hx with hx | rfl
            · exact Or.inl (Or.inr ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨x, hx, ha⟩)))
            · exact Or.inr ha)
          simp [k₁', k₂', ha', hk']
        · simp [k₁', k₂', ha]
      have hC : LftVarConstraint.mapFree k₁ C = LftVarConstraint.mapFree k₂ C := by
        simp only [LftVarConstraint.mapFree]
        refine List.map_congr_left (fun c hc' => ?_)
        have hne : k₁ none = k₂ none ∨ (c.shorter ≠ none ∧ c.longer ≠ none) :=
          h0.imp_right fun h =>
            have hcl := (Ty.LiveLifetimes_fnPtr.mp h).1 c hc'
            ⟨fun he => LftLiveOptV_none (he ▸ hcl.1),
              fun he => LftLiveOptV_none (he ▸ hcl.2)⟩
        have hs := LftVar.mapFree_agree (k₁ := k₁) (k₂ := k₂) (α := c.shorter)
          (fun x hx => hk x (by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inl hx⟩))))
          (hne.imp_right And.left)
        have hl := LftVar.mapFree_agree (k₁ := k₁) (k₂ := k₂) (α := c.longer)
          (fun x hx => hk x (by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact Or.inl (Or.inl (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inr hx⟩))))
          (hne.imp_right And.right)
        rw [hs, hl]
      simp only [Ty.mapOptLifetimes, hC]
      refine Ty.LayoutEquivalent.fnPtr_fresh (by simp) ηs hlenη hnd
        (fun a ha => ?_) (fun i hi => ?_) ?_
      · have h₁ := fun h => hfr a ha (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ h)))
        have h₂ := fun h => hfr a ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        simp only [Ty.mapOptLifetimes, hC] at h₁ h₂
        simp only [Finset.mem_union, not_or]
        exact ⟨h₁, h₂⟩
      · have hi₀ : i < τs.length := by simpa using hi
        have hx : τs[i] ∈ τs ∨ τs[i] = τ := Or.inl (List.getElem_mem hi₀)
        simp only [List.getElem_map]
        rw [hopen₁ _ hx, hopen₂ _ hx]
        exact (ihopen 0 (ηs.map some)).1 _ (List.getElem_mem hi₀) k₁' k₂' (Ξ.addLives ηs)
          (hwo.2.1 _ (List.getElem_mem hi₀))
          (Ty.LC_openBody hβ (hcl.2.1 _ (List.getElem_mem hi₀))) (hagreeO _ hx)
          (hstar.imp_right fun h => h.2.1 _ (List.getElem_mem hi₀))
      · rw [hopen₁ τ (Or.inr rfl), hopen₂ τ (Or.inr rfl)]
        exact (ihopen 0 (ηs.map some)).2 k₁' k₂' (Ξ.addLives ηs) hwo.2.2
          (Ty.LC_openBody hβ hcl.2.2) (hagreeO τ (Or.inr rfl))
          (hstar.imp_right fun h => h.2.2)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k₁ k₂ Ξ hw hc hk h0
      simp only [Ty.WellFormedL.ifThenElse_iff] at hw
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      simp only [Ty.lifetimes, Finset.mem_union] at hk
      simp only [Ty.mapOptLifetimes]
      exact .ifThenElse rfl rfl
        (ih₀ k₁ k₂ Ξ hw.2.1 hc.1 (fun x hx => hk x (Or.inl hx))
          (h0.imp_right fun h => (Ty.LiveLifetimes_ifThenElse.mp h).1))
        (ih₁ k₁ k₂ Ξ hw.2.2 hc.2 (fun x hx => hk x (Or.inr hx))
          (h0.imp_right fun h => (Ty.LiveLifetimes_ifThenElse.mp h).2))

end BorrowCheck.BC
