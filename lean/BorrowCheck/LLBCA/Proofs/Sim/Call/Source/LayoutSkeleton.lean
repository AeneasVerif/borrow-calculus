module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.ToShared

/-! # The layout-free skeleton of a BC type

`skel(τ)` erases the layout annotations of `τ` (the contents of a bottom, the
type arguments of a constructor application), which no lifetime judgement
inspects. Layout-equivalent types have the same skeleton, and validity only
depends on the skeleton; hence validity is invariant under layout equivalence.
Proof-only. -/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- The layout-free skeleton of a BC type. Proof-only. -/
def BC.Value.skel : BC.Value → BC.Value
  | .lit τ => .lit τ
  | .var a => .var a
  | .tuple τs => .tuple (τs.map skel)
  | .mutBorrow α τ_p τ_c => .mutBorrow α (skel τ_p) (skel τ_c)
  | .shrBorrow α τ => .shrBorrow α (skel τ)
  | .mutLoan α τ => .mutLoan α (skel τ)
  | .shrLoan α τ => .shrLoan α (skel τ)
  | .resBorrow α τ_p β τ_f => .resBorrow α (skel τ_p) β (skel τ_f)
  | .resLoan α τ_p τ_c β τ_f => .resLoan α (skel τ_p) (skel τ_c) β (skel τ_f)
  | .box τ => .box (skel τ)
  | .adt T αs τs => .adt T αs (τs.map skel)
  | .cons T n _ υs => .cons T n [] (υs.map skel)
  | .bot _ => .bot (.tuple [])
  | .fnPtr n C τs τ => .fnPtr n C (τs.map skel) (skel τ)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (skel τ₀) (skel τ₁)

/-- The skeleton commutes with opening a binder. -/
theorem BC.Value.skel_openLft (βs : List (Option Lifetime)) (τ : BC.Value) :
    ∀ k, BC.Value.skel (τ.openLft k βs) = (BC.Value.skel τ).openLft k βs := by
  apply BorrowCheck.BC.Value.rec
    (motive_1 := fun τ => ∀ k, BC.Value.skel (τ.openLft k βs) = (BC.Value.skel τ).openLft k βs)
    (motive_2 := fun τs => ∀ k,
      (τs.map (BorrowCheck.BC.Value.openLft k βs)).map BC.Value.skel =
        (τs.map BC.Value.skel).map (BorrowCheck.BC.Value.openLft k βs))
    (t := τ)
  case lit | var | symbolic | bot =>
    intros; simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, List.map_nil]
  case tuple =>
    intro τs ih k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ih k]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ihp k, ihq k]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ih k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ihp k, ihf k]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ihp k, ihq k, ihf k]
  case adt =>
    intro T αs τs ih k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ih k]
  case cons =>
    intro T n τs υs _ ihυ k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ihυ k, List.map_nil]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, ihs (k + 1), ih (k + 1)]
  case ifThenElse =>
    intro s a b iha ihb k
    simp only [BorrowCheck.BC.Value.openLft, BC.Value.skel, iha k, ihb k]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih k, ihs k]

theorem BC.Value.skel_openBody (βs : List (Option Lifetime)) (τ : BC.Value) :
    BC.Value.skel (τ.openBody βs) = (BC.Value.skel τ).openBody βs :=
  BC.Value.skel_openLft βs τ 0

/-- Validity only depends on the skeleton. -/
theorem BC.Value.allValid_skel :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, τ.AllValidLifetimes Γ ↔ (BC.Value.skel τ).AllValidLifetimes Γ := by
  have hlist : ∀ {τs : List BC.Value},
      (∀ τ ∈ τs, ∀ {Γ : BC.LftCtx}, τ.AllValidLifetimes Γ ↔ (BC.Value.skel τ).AllValidLifetimes Γ) →
      ∀ {Γ : BC.LftCtx}, BorrowCheck.BC.Values.AllValidLifetimes Γ τs ↔
        BorrowCheck.BC.Values.AllValidLifetimes Γ (τs.map BC.Value.skel) := by
    intro τs ih Γ
    rw [BorrowCheck.BC.Values.allValid_iff, BorrowCheck.BC.Values.allValid_iff]
    constructor
    · intro h τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact (ih τ hτ).mp (h τ hτ)
    · intro h τ hτ
      exact (ih τ hτ).mpr (h _ (List.mem_map_of_mem hτ))
  intro τ
  induction τ using BorrowCheck.BC.Value.induct_open with
  | lit | var | symbolic => intro Γ; simp only [BC.Value.skel]
  | bot =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_bot, BC.Value.AllValidLifetimes_bot]
  | tuple τs ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_tuple, BC.Value.AllValidLifetimes_tuple]
      exact hlist ih
  | mutBorrow α p c ihp ihc =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_mutBorrow, BC.Value.AllValidLifetimes_mutBorrow]
      exact and_congr Iff.rfl (and_congr ihp ihc)
  | shrBorrow α p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_shrBorrow, BC.Value.AllValidLifetimes_shrBorrow]
      exact and_congr Iff.rfl ih
  | mutLoan α p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_mutLoan, BC.Value.AllValidLifetimes_mutLoan]
      exact and_congr Iff.rfl ih
  | shrLoan α p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_shrLoan, BC.Value.AllValidLifetimes_shrLoan]
      exact and_congr Iff.rfl ih
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_resLoan, BC.Value.AllValidLifetimes_resLoan]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp (and_congr ihc ihf)))
  | resBorrow α p β f ihp ihf =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_resBorrow, BC.Value.AllValidLifetimes_resBorrow]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp ihf))
  | box p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_box, BC.Value.AllValidLifetimes_box]
      exact ih
  | adt T αs τs ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_adt, BC.Value.AllValidLifetimes_adt]
      exact and_congr Iff.rfl (hlist ih)
  | cons T n τs υs _ ihυ =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_cons, BC.Value.AllValidLifetimes_cons]
      exact hlist ihυ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_ifThenElse, BC.Value.AllValidLifetimes_ifThenElse]
      exact and_congr ih₀ ih₁
  | fnPtr n C τs τ ihτs ihτ _ =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllValidLifetimes_fnPtr, BC.Value.AllValidLifetimes_fnPtr]
      exact and_congr Iff.rfl (and_congr (hlist ihτs) ihτ)

/-- Layout-equivalent types have the same skeleton. -/
theorem BC.Value.LayoutEquivalent.skel_eq {D : BorrowCheck.BC.DeclCtx} {v w : BC.Value}
    (h : BorrowCheck.BC.Value.LayoutEquivalent D v w) : BC.Value.skel v = BC.Value.skel w := by
  have hmap : ∀ {vs ws : List BC.Value} (hlen : vs.length = ws.length),
      (∀ i (hi : i < vs.length), BC.Value.skel vs[i] = BC.Value.skel (ws[i]'(hlen ▸ hi))) →
      vs.map BC.Value.skel = ws.map BC.Value.skel := by
    intro vs ws hlen h
    apply List.ext_getElem (by simpa using hlen)
    intro i hi hi'
    simp only [List.getElem_map]
    exact h i (by simpa using hi)
  induction h with
  | refl he => rw [he]
  | tuple hv hw hlen _ ih =>
      subst hv hw; simp only [BC.Value.skel, hmap hlen ih]
  | mutBorrow hv hw _ _ ihp ihc =>
      subst hv hw; simp only [BC.Value.skel, ihp, ihc]
  | shrBorrow hv hw _ ih | mutLoan hv hw _ ih | shrLoan hv hw _ ih | box hv hw _ ih =>
      subst hv hw; simp only [BC.Value.skel, ih]
  | resBorrow hv hw _ _ ihp ihf =>
      subst hv hw; simp only [BC.Value.skel, ihp, ihf]
  | resLoan hv hw _ _ _ ihp ihc ihf =>
      subst hv hw; simp only [BC.Value.skel, ihp, ihc, ihf]
  | adt hv hw _ hlen _ ih =>
      subst hv hw; simp only [BC.Value.skel, hmap hlen ih]
  | cons hv hw _ _ hlen _ ih =>
      subst hv hw; simp only [BC.Value.skel, hmap hlen ih]
  | bot hv hw _ =>
      subst hv hw; simp only [BC.Value.skel]
  | @fnPtr _ _ n C τs τs' τ τ' hv hw hlen _ _ ihs ih =>
      subst hv hw
      obtain ⟨βs, hlenβ, hnd, hfr⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        ((BC.Value.skel (.fnPtr n C τs τ)).fullLifetimes ∪
          (BC.Value.skel (.fnPtr n C τs' τ')).fullLifetimes) n
      have hinj : ∀ X Y : BC.Value, (∀ β ∈ βs, β ∉ X.fullLifetimes) →
          (∀ β ∈ βs, β ∉ Y.fullLifetimes) →
          X.openBody (βs.map some) = Y.openBody (βs.map some) → X = Y := by
        intro X Y hX hY he
        rw [← BC.Value.closeBody_openBody hnd hX, ← BC.Value.closeBody_openBody hnd hY, he]
      have hmem : ∀ (X : List BC.Value) (y : BC.Value), ∀ x, (x ∈ X ∨ x = y) →
          ∀ a ∈ (BC.Value.skel x).fullLifetimes,
            a ∈ (BC.Value.skel (.fnPtr n C X y)).fullLifetimes := by
        intro X y x hx a ha
        simp only [BC.Value.skel, BC.Value.fullLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (BC.Values.mem_foldl_fullLifetimes (List.mem_map_of_mem hx) ha))
        · exact Or.inr ha
      have hf₀ : ∀ x, (x ∈ τs ∨ x = τ) → ∀ β ∈ βs, β ∉ (BC.Value.skel x).fullLifetimes :=
        fun x hx β hβ hm => hfr β hβ (Finset.mem_union_left _ (hmem _ _ x hx β hm))
      have hf₁ : ∀ x, (x ∈ τs' ∨ x = τ') → ∀ β ∈ βs, β ∉ (BC.Value.skel x).fullLifetimes :=
        fun x hx β hβ hm => hfr β hβ (Finset.mem_union_right _ (hmem _ _ x hx β hm))
      simp only [BC.Value.skel]
      rw [hmap hlen (fun i hi => hinj _ _ (hf₀ _ (Or.inl (List.getElem_mem hi)))
          (hf₁ _ (Or.inl (List.getElem_mem (hlen ▸ hi))))
          (by rw [← BC.Value.skel_openBody, ← BC.Value.skel_openBody]; exact ihs βs hlenβ i hi)),
        hinj _ _ (hf₀ _ (Or.inr rfl)) (hf₁ _ (Or.inr rfl))
          (by rw [← BC.Value.skel_openBody, ← BC.Value.skel_openBody]; exact ih βs hlenβ)]
  | ifThenElse hv hw _ _ iha ihb =>
      subst hv hw; simp only [BC.Value.skel, iha, ihb]

/-- Validity is invariant under layout equivalence. -/
theorem BC.Value.LayoutEquivalent.allValid_iff {D : BorrowCheck.BC.DeclCtx} {v w : BC.Value}
    (h : BorrowCheck.BC.Value.LayoutEquivalent D v w) (Γ : BC.LftCtx) :
    v.AllValidLifetimes Γ ↔ w.AllValidLifetimes Γ := by
  rw [BC.Value.allValid_skel v, BC.Value.allValid_skel w, BC.Value.LayoutEquivalent.skel_eq h]

/-- Liveness only depends on the skeleton. -/
theorem BC.Value.allLive_skel :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx},
      τ.AllLiveLifetimes Γ ↔ (BC.Value.skel τ).AllLiveLifetimes Γ := by
  have hlist : ∀ {τs : List BC.Value},
      (∀ τ ∈ τs, ∀ {Γ : BC.LftCtx},
        τ.AllLiveLifetimes Γ ↔ (BC.Value.skel τ).AllLiveLifetimes Γ) →
      ∀ {Γ : BC.LftCtx}, (∀ τ ∈ τs, τ.AllLiveLifetimes Γ) ↔
        ∀ τ ∈ τs.map BC.Value.skel, τ.AllLiveLifetimes Γ := by
    intro τs ih Γ
    constructor
    · intro h τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact (ih τ hτ).mp (h τ hτ)
    · intro h τ hτ
      exact (ih τ hτ).mpr (h _ (List.mem_map_of_mem hτ))
  intro τ
  induction τ using BorrowCheck.BC.Value.induct_open with
  | lit | var | symbolic => intro Γ; simp only [BC.Value.skel]
  | bot =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_bot, BC.Value.AllLiveLifetimes_bot]
  | tuple τs ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_tuple, BC.Value.AllLiveLifetimes_tuple]
      exact hlist ih
  | mutBorrow α p c ihp ihc =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_mutBorrow, BC.Value.AllLiveLifetimes_mutBorrow]
      exact and_congr Iff.rfl (and_congr ihp ihc)
  | shrBorrow α p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_shrBorrow, BC.Value.AllLiveLifetimes_shrBorrow]
      exact and_congr Iff.rfl ih
  | mutLoan α p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_mutLoan, BC.Value.AllLiveLifetimes_mutLoan]
      exact and_congr Iff.rfl ih
  | shrLoan α p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_shrLoan, BC.Value.AllLiveLifetimes_shrLoan]
      exact and_congr Iff.rfl ih
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_resLoan, BC.Value.AllLiveLifetimes_resLoan]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp (and_congr ihc ihf)))
  | resBorrow α p β f ihp ihf =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_resBorrow, BC.Value.AllLiveLifetimes_resBorrow]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp ihf))
  | box p ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_box, BC.Value.AllLiveLifetimes_box]
      exact ih
  | adt T αs τs ih =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_adt, BC.Value.AllLiveLifetimes_adt]
      exact and_congr Iff.rfl (hlist ih)
  | cons T n τs υs _ ihυ =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_cons, BC.Value.AllLiveLifetimes_cons]
      exact hlist ihυ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_ifThenElse, BC.Value.AllLiveLifetimes_ifThenElse]
      exact and_congr ih₀ ih₁
  | fnPtr n C τs τ ihτs ihτ _ =>
      intro Γ; simp only [BC.Value.skel]
      rw [BC.Value.AllLiveLifetimes_fnPtr, BC.Value.AllLiveLifetimes_fnPtr]
      exact and_congr Iff.rfl (and_congr (hlist ihτs) ihτ)
/-- Liveness is invariant under layout equivalence. -/
theorem BC.Value.LayoutEquivalent.allLive_iff {D : BorrowCheck.BC.DeclCtx} {v w : BC.Value}
    (h : BorrowCheck.BC.Value.LayoutEquivalent D v w) (Γ : BC.LftCtx) :
    v.AllLiveLifetimes Γ ↔ w.AllLiveLifetimes Γ := by
  rw [BC.Value.allLive_skel v, BC.Value.allLive_skel w, BC.Value.LayoutEquivalent.skel_eq h]

/-- Liveness does not depend on symbol names. -/
theorem BC.Value.allLive_substSymbols (ρ : SymbolId → SymbolId) :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, τ.AllLiveLifetimes Γ →
      (τ.substSymbols ρ).AllLiveLifetimes Γ := by
  intro τ
  induction τ using BorrowCheck.BC.Value.induct_open with
  | lit =>
      intro _ _
      simp only [BorrowCheck.BC.Value.substSymbols]
      exact .lit rfl
  | var =>
      intro _ _
      simp only [BorrowCheck.BC.Value.substSymbols]
      exact .var rfl
  | symbolic =>
      intro _ _
      simp only [BorrowCheck.BC.Value.substSymbols]
      exact .symbolic rfl
  | bot =>
      intro _ _
      simp only [BorrowCheck.BC.Value.substSymbols]
      exact .bot rfl
  | tuple τs ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_tuple] at h ⊢
      intro τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ hτ (h τ hτ)
  | mutBorrow α p c ihp ihc =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_mutBorrow] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_shrBorrow] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | mutLoan α p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_mutLoan] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | shrLoan α p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_shrLoan] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_resLoan] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_resBorrow] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_box] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_adt] at h ⊢
      refine ⟨h.1, fun τ' hτ' => ?_⟩
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ hτ (h.2 τ hτ)
  | cons T n τs υs _ ihυ =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_cons] at h ⊢
      intro υ' hυ'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihυ υ hυ (h υ hυ)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_ifThenElse] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | fnPtr n C τs τ ihτs ihτ _ =>
      intro Γ h
      simp only [BorrowCheck.BC.Value.substSymbols]
      rw [BC.Value.AllLiveLifetimes_fnPtr] at h ⊢
      refine ⟨h.1, fun τ' hτ' => ?_, ihτ h.2.2⟩
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ihτs τ₀ hτ₀ (h.2.1 τ₀ hτ₀)

end BorrowCheck.LLBCA

end
