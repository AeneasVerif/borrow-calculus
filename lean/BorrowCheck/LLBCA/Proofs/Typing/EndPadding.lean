module

public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.BC.Proofs.StrongEnd.EndLayout
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.BC.Proofs.ExtLayout
public import BorrowCheck.BC.Proofs.ExtEquivTypes
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.Tactics.SubstFree

/-!
# Padding BC types by their endings

As for forgettability (`ForgettableU.endK`), the BC types of a positional typing are padded by
steps relating an ending of a type to the type itself. In a context `⟨Ξ, ∅, C⟩` consuming the
lifetimes `C` (HasType-Tuple and HasType-Cons give each component its siblings' binding
budgets as consumed), such a step needs the padded type to avoid `C`, which every rule of the
positional typing records for its target (`HasTypeY.noForbidden_target`); an ending only
removes lifetimes (`bcEnd_lifetimes_subset`). -/


@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace EndPad

/-- The lifetimes of a type (outside the layout annotations) are among those of a
    layout-equivalent type. -/
theorem layoutEquiv_lifetimes_subset {v w : BC.Value}
    (h : BC.Value.LayoutEquivalent D v w) : v.lifetimes ⊆ w.lifetimes := by
  have hlist : ∀ {vs ws : List BC.Value} (hlen : vs.length = ws.length),
      (∀ i (hi : i < vs.length), vs[i].lifetimes ⊆ (ws[i]'(hlen ▸ hi)).lifetimes) →
      vs.foldl (fun acc (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ ⊆
        ws.foldl (fun acc (τ : BC.Value) => acc ∪ τ.lifetimes) ∅ := by
    intro vs ws hlen hs x hx
    rcases BC.Values.mem_foldl_lifetimes_iff.mp hx with h0 | ⟨τ, hτ, hxτ⟩
    · exact absurd h0 (Finset.notMem_empty x)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact BC.Values.mem_lifetimes_of_mem (List.getElem_mem (hlen ▸ hi)) (hs i hi hxτ)
  have hopen : ∀ {n : Nat} {a b : BC.Value},
      (∀ βs : List Lifetime, βs.length = n →
        (a.openBody (βs.map some)).lifetimes ⊆ (b.openBody (βs.map some)).lifetimes) →
      a.lifetimes ⊆ b.lifetimes := by
    intro n a b hab x hx
    have hy : x ∉ List.replicate n (⟨x.name ++ "'"⟩ : Lifetime) := by
      intro hm
      have := congrArg (fun z : Lifetime => z.name.length) (List.eq_of_mem_replicate hm)
      simp at this
    have h1 := (BC.Value.mem_lifetimes_openLft (List.replicate n ⟨x.name ++ "'"⟩) a 0 x).1 hx
    have h2 := hab (List.replicate n ⟨x.name ++ "'"⟩) (by simp) h1
    rcases (BC.Value.mem_lifetimes_openLft (List.replicate n ⟨x.name ++ "'"⟩) b 0 x).2 h2
      with h3 | h3
    · exact h3
    · exact absurd h3 hy
  induction h with
  | refl he =>
    subst he
    exact Finset.Subset.refl _
  | tuple hv hw hlen _ ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact hlist hlen ih
  | mutBorrow hv hw _ _ ihp ihc =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc
  | shrBorrow hv hw _ ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | mutLoan hv hw _ ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | shrLoan hv hw _ ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | resBorrow hv hw _ _ ihp ihf =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union (Finset.Subset.refl _) ihp) (Finset.Subset.refl _)) ihf
  | resLoan hv hw _ _ _ ihp ihc ihf =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc) (Finset.Subset.refl _)) ihf
  | box hv hw _ ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact ih
  | adt hv hw _ hlen _ ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.Subset.refl _) (hlist hlen ih)
  | cons hv hw _ _ hlen _ ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact hlist hlen ih
  | bot hv hw _ =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.Subset.refl _
  | fnPtr hv hw hlen _ _ ihs ih =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
      (hlist hlen fun i hi => hopen fun βs hβ => ihs βs hβ i hi)) (hopen ih)
  | ifThenElse hv hw _ _ ih₀ ih₁ =>
    subst hv hw
    simp only [BC.Value.lifetimes]
    exact Finset.union_subset_union ih₀ ih₁

/-- An ending ends an optional lifetime to itself or to `∅`. -/
theorem endLft_eq_some {Ξ : BC.LftCtx} {α : Option Lifetime} {a : Lifetime}
    (h : Ξ.endLft α = some a) : α = some a := by
  by_cases hd : BC.LftDead Ξ α
  case pos =>
    rw [BC.LftCtx.endLft, if_pos hd] at h
    cases h
  case neg =>
    rw [BC.LftCtx.endLft, if_neg hd] at h
    exact h

/-- Ending keeps a lifetime that is not forbidden not forbidden. -/
theorem notForbidden_endLft {Γ : BC.ExtLftCtx} {Ξ : BC.LftCtx} {α : Option Lifetime}
    (h : Γ.NotForbidden α) : Γ.NotForbidden (Ξ.endLft α) :=
  fun a ha => h a (endLft_eq_some ha)

/-- The lifetimes of the canonical ending of a type are among those of the type. -/
theorem mapOpt_endLft_lifetimes_subset (Ξ : BC.LftCtx) (τ : BC.Value) :
    (τ.mapOptLifetimes Ξ.endLft).lifetimes ⊆ τ.lifetimes := by
  intro x hx
  rcases BC.Value.mem_lifetimes_mapOpt Ξ.endLft τ hx with h0 | ⟨y, hy, hxy⟩
  case inl =>
    rw [BC.LftCtx.endLft_none] at h0
    cases h0
  case inr =>
    cases endLft_eq_some hxy
    exact hy

/-- **An ending only removes lifetimes**: the lifetimes of an ending of a well-formed type are
    among those of the type (it is layout-equivalent to the canonical ending, which maps every
    lifetime to itself or to `∅`). -/
theorem bcEnd_lifetimes_subset {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Ξ : BC.LftCtx} {τ τ' : BC.Value} (h : τ.EndLifetimes D Ξ τ') (hw : τ.WellFormed D Δ) :
    τ'.lifetimes ⊆ τ.lifetimes :=
  fun _ hx => mapOpt_endLft_lifetimes_subset Ξ τ
    (layoutEquiv_lifetimes_subset (h.layoutEquivalent_mapOpt hD (Δ := Δ) hw.toL hw.closed) hx)

/-- `extSubtype_endLifetimes_self` in any extended context, for a type avoiding the forbidden
    lifetimes (the steps are derived in the sealed context, which binds nothing). -/
theorem extSubtype_endLifetimes_selfC {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.ExtLftCtx} {Ξ : BC.LftCtx}
    (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ.ctx x) (Α : BC.LftSet)
    (m : BC.ExtSubtypeMode) {τ τ' : BC.Value} (hw : τ.WellFormed D Δ)
    (hnf : Γ.NoForbidden τ) (h : τ.EndLifetimes D Ξ τ') :
    BC.ExtSubtype D Δ Γ Α m τ' τ ∧ BC.ExtSubtype D Δ Γ Α m τ τ' := by
  have hw' : τ'.WellFormed D Δ := h.wf_fwd hD hw
  have hwc : (τ.mapOptLifetimes Ξ.endLft).WellFormed D Δ :=
    BC.Value.wellFormed_mapOptLifetimes hD _ hw
  have hnfs : Γ.seal.NoForbidden τ := by
    rw [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden_seal]
    exact hnf
  have hlay := BC.ExtSubtype.of_layout (Γ := Γ.seal) hD
    (h.layoutEquivalent_mapOpt hD (Δ := Δ) hw.toL hw.closed) hw'.closed hwc.closed hw'.toL
    hwc.toL Α m rfl (hnfs.of_subset fun _ hx => bcEnd_lifetimes_subset hD h hw hx)
    (hnfs.of_subset fun _ hx => mapOpt_endLft_lifetimes_subset Ξ τ hx)
  have hnfx : ∀ x : Option Lifetime, (x = none ∨ ∃ a ∈ τ.lifetimes, x = some a) →
      Γ.seal.NotForbidden x := by
    rintro x (rfl | ⟨a, ha, rfl⟩)
    · intro b hb
      cases hb
    · exact hnfs.notForbidden fun b hb => by
        cases hb
        exact ha
  have heq : ∀ x, BC.LftEq Γ.ctx (Ξ.endLft x) x := by
    intro x
    by_cases hd : BC.LftDead Ξ x
    case pos =>
      rw [BC.LftCtx.endLft, if_pos hd]
      exact ⟨.deadLe .empty, .deadLe (hΞ x hd)⟩
    case neg =>
      rw [BC.LftCtx.endLft, if_neg hd]
      exact ⟨.refl rfl, .refl rfl⟩
  have hdown := BC.ExtSubtype.of_mapOpt_equiv hD τ hw Γ.seal Α m Ξ.endLft (fun α => α) rfl
    (fun x hx => ⟨heq x, notForbidden_endLft (hnfx x hx), hnfx x hx⟩)
  have hup := BC.ExtSubtype.of_mapOpt_equiv hD τ hw Γ.seal Α m (fun α => α) Ξ.endLft rfl
    (fun x hx => ⟨⟨(heq x).2, (heq x).1⟩, hnfx x hx, notForbidden_endLft (hnfx x hx)⟩)
  rw [BC.Value.mapOptLifetimes_id] at hdown hup
  exact ⟨.transRule hlay.1 hdown, .transRule hup hlay.2⟩

/-- Consuming more lifetimes forbids more lifetimes. -/
theorem forbidden_subset_withConsumed (Γ : BC.ExtLftCtx) (S : Finset Lifetime) :
    Γ.forbidden ⊆ (Γ.withConsumed (Γ.consumed ∪ S)).forbidden := by
  intro x hx
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)

/-- A lifetime of a list of types avoiding the forbidden lifetimes is not forbidden. -/
theorem notMem_forbidden_foldl {Γ : BC.ExtLftCtx} {τs : List BC.Value} {x : Lifetime}
    (h : ∀ i (hi : i < τs.length), x ∈ τs[i].lifetimes → x ∉ Γ.forbidden)
    (hx : x ∈ τs.foldl (fun acc (τ : BC.Value) => acc ∪ τ.lifetimes) ∅) : x ∉ Γ.forbidden := by
  rcases BC.Values.mem_foldl_lifetimes_iff.mp hx with h0 | ⟨τ, hτ, hxτ⟩
  · exact absurd h0 (Finset.notMem_empty x)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
    exact h i hi hxτ

/-- The free lifetime of an optional lifetime seen as an optional lifetime variable. -/
theorem mem_freeLifetimes_coe {β : Option Lifetime} {x : Lifetime}
    (h : x ∈ BC.LftVar.freeLifetimes (β : Option BC.LftVar)) : β = some x := by
  rcases β with _ | b
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at h
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at h
    rw [h]


/-- Ending in `Ξ` keeps an outlives relation of a context `Γ` in which the lifetimes dead in
    `Ξ` are dead. -/
theorem lftLe_endLft {Γ Ξ : BC.LftCtx} (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ x)
    {a b : Option Lifetime} (h : BC.LftLe Γ a b) : BC.LftLe Γ (Ξ.endLft a) (Ξ.endLft b) := by
  by_cases ha : BC.LftDead Ξ a
  case pos =>
    rw [BC.LftCtx.endLft, if_pos ha]
    exact .deadLe .empty
  case neg =>
    have ea : Ξ.endLft a = a := by rw [BC.LftCtx.endLft, if_neg ha]
    rw [ea]
    by_cases hb : BC.LftDead Ξ b
    case pos =>
      have eb : Ξ.endLft b = none := by rw [BC.LftCtx.endLft, if_pos hb]
      have eb' : Γ.endLft b = none := by rw [BC.LftCtx.endLft, if_pos (hΞ b hb)]
      have h' := BC.LftLe.endLifetime h
      rw [eb, eb'] at *
      by_cases ha' : BC.LftDead Γ a
      case pos => exact .deadLe ha'
      case neg =>
        have ea' : Γ.endLft a = a := by rw [BC.LftCtx.endLft, if_neg ha']
        rw [ea'] at h'
        exact h'
    case neg =>
      have eb : Ξ.endLft b = b := by rw [BC.LftCtx.endLft, if_neg hb]
      rw [eb]
      exact h

/-- A type avoiding the forbidden lifetimes avoids those of the sealed context. -/
theorem noForbidden_seal {Γ : BC.ExtLftCtx} {τ : BC.Value} (h : Γ.NoForbidden τ) :
    Γ.seal.NoForbidden τ := by
  rw [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden_seal]
  exact h

/-- The lifetimes of a list of optional lifetimes are among those of another one. -/
theorem optLftSet_subset {αs βs : List (Option Lifetime)}
    (h : ∀ a, some a ∈ αs → some a ∈ βs) : optLftSet αs ⊆ optLftSet βs := by
  intro x hx
  simp only [optLftSet, List.mem_toFinset, List.mem_filterMap, id] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨some x, h x hy, rfl⟩

/-- Disjointness from a set is disjointness from any of its subsets. -/
theorem inter_eq_empty_of_subset {A B B' : Finset Lifetime} (h : A ∩ B = ∅)
    (hs : B' ⊆ B) : A ∩ B' = ∅ :=
  Finset.subset_empty.mp (h ▸ Finset.inter_subset_inter_left hs)

/-! #### Inversion of the endings of the shapes of the positional typing -/

theorem bcEnd_tuple_inv {Ξ : BC.LftCtx} {τs : List BC.Value} {out : BC.Value}
    (h : (BC.Value.tuple τs).EndLifetimes D Ξ out) :
    ∃ τs' : List BC.Value, out = .tuple τs' ∧ ∃ hlen : τs.length = τs'.length,
      ∀ i (hi : i < τs.length), BC.Value.EndLifetimes D Ξ τs[i] (τs'[i]'(hlen ▸ hi)) := by
  cases h with
  | tuple hs ho hlen hall =>
    cases hs
    exact ⟨_, ho, hlen, hall⟩
  | _ => simp only [reduceCtorEq] at *

theorem bcEnd_cons_inv {Ξ : BC.LftCtx} {T : String} {n : Nat} {τs υs : List BC.Value}
    {out : BC.Value} (h : (BC.Value.cons T n τs υs).EndLifetimes D Ξ out) :
    ∃ τs' υs' : List BC.Value, out = .cons T n τs' υs' ∧
      (∃ hlenτ : τs.length = τs'.length,
        ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      ∃ hlen : υs.length = υs'.length,
        ∀ k (hk : k < υs.length), BC.Value.EndLifetimes D Ξ υs[k] (υs'[k]'(hlen ▸ hk)) := by
  cases h with
  | cons hs ho hlenτ hcomp hlen hall =>
    cases hs
    exact ⟨_, _, ho, ⟨hlenτ, hcomp⟩, hlen, hall⟩
  | _ => simp only [reduceCtorEq] at *

theorem bcEnd_mutBorrow_inv {Ξ : BC.LftCtx} {β : Option Lifetime}
    {τ_p τ_c out : BC.Value} (h : (BC.Value.mutBorrow β τ_p τ_c).EndLifetimes D Ξ out) :
    ∃ p c, out = .mutBorrow (Ξ.endLft β) p c ∧ τ_p.EndLifetimes D Ξ p ∧
      τ_c.EndLifetimes D Ξ c := by
  cases h with
  | mutBorrowDead hs ho hd hp hc =>
    injection hs
    subst_free
    refine ⟨_, _, ?_, hp, hc⟩
    rw [BC.LftCtx.endLft, if_pos hd]
    rfl
  | mutBorrowLive hs ho hl hp hc =>
    injection hs
    subst_free
    refine ⟨_, _, ?_, hp, hc⟩
    rw [BC.LftCtx.endLft, if_neg hl.not_dead]
  | _ => simp only [reduceCtorEq] at *

theorem bcEnd_resLoan_inv {Ξ : BC.LftCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f out : BC.Value}
    (h : (BC.Value.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (Ξ.endLft α) p c (Ξ.endLft β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
    injection hs
    subst_free
    exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

theorem bcEnd_box_inv {Ξ : BC.LftCtx} {τ out : BC.Value}
    (h : (BC.Value.box τ).EndLifetimes D Ξ out) :
    ∃ τ', out = .box τ' ∧ τ.EndLifetimes D Ξ τ' := by
  cases h with
  | box hs ho h =>
    cases hs
    exact ⟨_, ho, h⟩
  | _ => simp only [reduceCtorEq] at *

theorem bcEnd_bot_inv {Ξ : BC.LftCtx} {τ out : BC.Value}
    (h : (BC.Value.bot τ).EndLifetimes D Ξ out) :
    ∃ τ', out = .bot τ' ∧ BC.Compat D τ τ' := by
  cases h with
  | bot hs ho h =>
    cases hs
    exact ⟨_, ho, h⟩
  | _ => simp only [reduceCtorEq] at *

theorem bcEnd_ifThenElse_inv {Ξ : BC.LftCtx} {s : SymbolId} {τ₀ τ₁ out : BC.Value}
    (h : (BC.Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧ τ₀.EndLifetimes D Ξ τ'₀ ∧
      τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse hs ho h₀ h₁ =>
    cases hs
    exact ⟨_, _, ho, h₀, h₁⟩
  | _ => simp only [reduceCtorEq] at *


end EndPad

/-- **The type of a positional typing avoids the forbidden lifetimes**: every rule records it
    for its target or gets it from its parts. -/
theorem HasTypeY.noForbidden_target {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value} (h : HasTypeY D Δ Γ Α Y U v τ) :
    Γ.NoForbidden τ := by
  induction h with
  | exact ht _ hnf =>
    subst ht
    exact hnf
  | tail _ _ _ _ _ _ _ hnf _ => exact hnf
  | tuple _ ht hlen hlenY _ _ hlenU _ _ _ ih =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes] at hx
    exact EndPad.notMem_forbidden_foldl (fun i hi hxi hf => (ih i (by omega) hi (by omega)
      (by omega)).not_mem hxi (EndPad.forbidden_subset_withConsumed _ _ hf)) hx
  | @cons Γ _ _ _ _ _ _ _ _ _ _ ηs _ _ Us _ ht hlen hlenY _ _ hlenU _ _ _ ih =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes] at hx
    refine EndPad.notMem_forbidden_foldl (fun i hi hxi hf => (ih i (by omega) hi (by omega)
      (by omega)).not_mem hxi ?_) hx
    have hf' := EndPad.forbidden_subset_withConsumed Γ
      (ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset) hf
    simpa only [Finset.union_assoc] using hf'
  | fold _ ht _ _ _ _ _ _ _ _ hnfα hnfτ =>
    subst ht
    exact BC.ExtLftCtx.noForbidden_adt hnfα hnfτ
  | cyclicMutBorrow _ ht _ hnfαβ _ _ hnfp' _ _ _ _ _ _ hnfc _ =>
    subst ht
    exact noForbidden_mutBorrow hnfαβ.2 hnfp' hnfc
  | mutBorrow _ ht _ hnfαβ _ _ hnfp' _ _ _ _ _ ih =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hnfαβ.2 x (EndPad.mem_freeLifetimes_coe hx)
    · exact hnfp'.not_mem hx
    · exact ih.not_mem hx
  | resLoan _ ht _ _ hnf4 _ _ _ hnfp' _ hnff' _ _ _ _ _ ih =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes, Finset.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact hnf4.2.1 x (EndPad.mem_freeLifetimes_coe hx)
    · exact hnfp'.not_mem hx
    · exact ih.not_mem hx
    · exact hnf4.2.2.2 x (EndPad.mem_freeLifetimes_coe hx)
    · exact hnff'.not_mem hx
  | shrLoanHidden _ _ ih => exact ih
  | ghost _ _ ih => exact ih
  | box _ ht _ ih =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes] at hx
    exact ih.not_mem hx
  | bot ht =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes] at hx
    exact absurd hx (Finset.notMem_empty x)
  | ifThenElseTrue _ ht _ _ _ _ hnfτ _ ih =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih.not_mem hx
    · exact hnfτ.not_mem hx
  | ifThenElseFalse _ ht _ _ _ _ hnfτ _ ih =>
    subst ht
    refine BC.ExtLftCtx.noForbidden_of_forall fun x hx => ?_
    simp only [BC.Value.lifetimes, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hnfτ.not_mem hx
    · exact ih.not_mem hx

/-- Retyping at another ending of the same type: two endings of a type are related through the
    type itself by steps binding nothing (HasType-Tail). -/
theorem HasTypeY.reEnd {Δ : TyVarCtx} (hD : D.WellFormed) {Ξ : LftCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value}
    {τ τ₁ τ₂ : BC.Value} (h : HasTypeY D Δ Γ Α Y U v τ₁)
    (hΞ : ∀ x, BC.LftDead Ξ x → BC.LftDead Γ.ctx x) (hUY : U ≤ Y)
    (hw : τ.WellFormed D Δ.toBC) (hnf : Γ.NoForbidden τ)
    (h₁ : τ.EndLifetimes D Ξ τ₁) (h₂ : τ.EndLifetimes D Ξ τ₂) :
    HasTypeY D Δ Γ Α Y U v τ₂ :=
  .tail (Y₂ := 0) h
    (Chain.cons (EndPad.extSubtype_endLifetimes_selfC hD hΞ Α .regular hw hnf h₁).1
      (Chain.of_ext (EndPad.extSubtype_endLifetimes_selfC hD hΞ Α .regular hw hnf h₂).2))
    (by simp) (by simp) hUY (by simp) (by simp)
    (hnf.of_subset fun _ hx => EndPad.bcEnd_lifetimes_subset hD h₂ hw hx)


end BorrowCheck.LLBCA

end
