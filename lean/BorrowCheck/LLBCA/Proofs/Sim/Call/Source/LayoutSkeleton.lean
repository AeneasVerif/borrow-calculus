module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping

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

private theorem fresh_of_out {n : Nat} {βs : List Lifetime} {X : Finset Lifetime}
    (hlen : βs.length = n) (hnd : βs.Nodup) (hout : ∀ x ∈ βs, x ∉ X) :
    BorrowCheck.BC.Fresh n βs X :=
  ⟨hlen, hnd, Finset.eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨hxβ, hxX⟩ := Finset.mem_inter.mp hx
    exact hout x (List.mem_toFinset.mp hxβ) hxX⟩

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
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ
      obtain ⟨βs, hβlen, hβnd, hβout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (Γ.lifetimes ∪ (BorrowCheck.BC.Value.fnPtr n C τs τ).allLifetimes ∪
          (BC.Value.skel (BorrowCheck.BC.Value.fnPtr n C τs τ)).allLifetimes) n
      have hβ₁ : BorrowCheck.BC.Fresh n βs
          (Γ.lifetimes ∪ (BorrowCheck.BC.Value.fnPtr n C τs τ).allLifetimes) :=
        fresh_of_out hβlen hβnd fun x hx hX =>
          hβout x hx (Finset.mem_union_left _ hX)
      have hβ₂ : BorrowCheck.BC.Fresh n βs
          (Γ.lifetimes ∪ (BC.Value.skel (BorrowCheck.BC.Value.fnPtr n C τs τ)).allLifetimes) :=
        fresh_of_out hβlen hβnd fun x hx hX => by
          rcases Finset.mem_union.mp hX with h | h
          · exact hβout x hx (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact hβout x hx (Finset.mem_union_right _ h)
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      have hτs : ∀ {Γ' : BC.LftCtx},
          BorrowCheck.BC.Values.AllValidLifetimes Γ' (τs.map (·.openBody (βs.map some))) ↔
            BorrowCheck.BC.Values.AllValidLifetimes Γ'
              ((τs.map BC.Value.skel).map (·.openBody (βs.map some))) := by
        intro Γ'
        rw [BorrowCheck.BC.Values.allValid_iff, BorrowCheck.BC.Values.allValid_iff]
        constructor
        · intro h τ' hτ'
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
          obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.mp hσ
          rw [← BC.Value.skel_openBody]
          exact (ihτs σ₀ hσ₀).mp (h _ (List.mem_map_of_mem hσ₀))
        · intro h τ' hτ'
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
          have := h _ (List.mem_map_of_mem (List.mem_map_of_mem (f := BC.Value.skel) hσ))
          rw [← BC.Value.skel_openBody] at this
          exact (ihτs σ hσ).mpr this
      constructor
      · intro h
        obtain ⟨hC, hτs₁, hτ₁⟩ := BC.Value.AllValidLifetimes.fnPtr_at h hβlen
        simp only [BC.Value.skel]
        refine BC.Value.AllValidLifetimes.fnPtr_intro (by simpa [BC.Value.skel] using hβ₂)
          ⟨hC, hτs.mp hτs₁, ?_⟩
        rw [← BC.Value.skel_openBody]
        exact ihτ.mp hτ₁
      · intro h
        simp only [BC.Value.skel] at h
        obtain ⟨hC, hτs₁, hτ₁⟩ := BC.Value.AllValidLifetimes.fnPtr_at h hβlen
        refine BC.Value.AllValidLifetimes.fnPtr_intro hβ₁ ⟨hC, hτs.mpr hτs₁, ?_⟩
        rw [← BC.Value.skel_openBody] at hτ₁
        exact ihτ.mpr hτ₁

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
        ((BC.Value.skel (.fnPtr n C τs τ)).allLifetimes ∪
          (BC.Value.skel (.fnPtr n C τs' τ')).allLifetimes) n
      have hinj : ∀ X Y : BC.Value, (∀ β ∈ βs, β ∉ X.allLifetimes) →
          (∀ β ∈ βs, β ∉ Y.allLifetimes) →
          X.openBody (βs.map some) = Y.openBody (βs.map some) → X = Y := by
        intro X Y hX hY he
        rw [← BC.Value.closeBody_openBody hnd hX, ← BC.Value.closeBody_openBody hnd hY, he]
      have hmem : ∀ (X : List BC.Value) (y : BC.Value), ∀ x, (x ∈ X ∨ x = y) →
          ∀ a ∈ (BC.Value.skel x).allLifetimes,
            a ∈ (BC.Value.skel (.fnPtr n C X y)).allLifetimes := by
        intro X y x hx a ha
        simp only [BC.Value.skel, BC.Value.allLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (BC.Values.mem_foldl_allLifetimes (List.mem_map_of_mem hx) ha))
        · exact Or.inr ha
      have hf₀ : ∀ x, (x ∈ τs ∨ x = τ) → ∀ β ∈ βs, β ∉ (BC.Value.skel x).allLifetimes :=
        fun x hx β hβ hm => hfr β hβ (Finset.mem_union_left _ (hmem _ _ x hx β hm))
      have hf₁ : ∀ x, (x ∈ τs' ∨ x = τ') → ∀ β ∈ βs, β ∉ (BC.Value.skel x).allLifetimes :=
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

/-- The free lifetimes only depend on the skeleton. -/
theorem BC.Value.lifetimes_skel (τ : BC.Value) : (BC.Value.skel τ).lifetimes = τ.lifetimes := by
  have hlist : ∀ {τs : List BC.Value}, (∀ τ ∈ τs, (BC.Value.skel τ).lifetimes = τ.lifetimes) →
      ∀ acc : Finset Lifetime,
        (τs.map BC.Value.skel).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
          τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro τs ih
    induction τs with
    | nil => intro acc; rfl
    | cons τ τs ihs =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, ih τ (List.mem_cons_self ..)]
        exact ihs (fun τ hτ => ih τ (List.mem_cons_of_mem _ hτ)) _
  induction τ using BorrowCheck.BC.Value.induct with
  | lit | var | symbolic | bot => simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes]
  | tuple τs ih => simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, hlist ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, iha, ihb]
  | adt T αs τs ih => simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, hlist ih]
  | cons T n ts υs _ ihυ => simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, hlist ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.skel, BorrowCheck.BC.Value.lifetimes, hlist ihs, ih]

/-- Layout-equivalent types have the same free lifetimes. -/
theorem BC.Value.LayoutEquivalent.lifetimes_eq {D : BorrowCheck.BC.DeclCtx} {v w : BC.Value}
    (h : BorrowCheck.BC.Value.LayoutEquivalent D v w) : v.lifetimes = w.lifetimes := by
  rw [← BC.Value.lifetimes_skel v, ← BC.Value.lifetimes_skel w,
    BC.Value.LayoutEquivalent.skel_eq h]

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
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ
      obtain ⟨βs, hβlen, hβnd, hβout⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        (Γ.lifetimes ∪ (BorrowCheck.BC.Value.fnPtr n C τs τ).allLifetimes ∪
          (BC.Value.skel (BorrowCheck.BC.Value.fnPtr n C τs τ)).allLifetimes) n
      have hβ₁ : BorrowCheck.BC.Fresh n βs
          (Γ.lifetimes ∪ (BorrowCheck.BC.Value.fnPtr n C τs τ).allLifetimes) :=
        fresh_of_out hβlen hβnd fun x hx hX =>
          hβout x hx (Finset.mem_union_left _ hX)
      have hβ₂ : BorrowCheck.BC.Fresh n βs
          (Γ.lifetimes ∪ (BC.Value.skel (BorrowCheck.BC.Value.fnPtr n C τs τ)).allLifetimes) :=
        fresh_of_out hβlen hβnd fun x hx hX => by
          rcases Finset.mem_union.mp hX with h | h
          · exact hβout x hx (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact hβout x hx (Finset.mem_union_right _ h)
      obtain ⟨ihτs, ihτ⟩ := ihopen 0 (βs.map some)
      constructor
      · intro h
        obtain ⟨hC, hτs₁, hτ₁⟩ := BorrowCheck.BC.Value.AllLiveLifetimes.fnPtr_forall h hβ₁
        simp only [BC.Value.skel] at hβ₂ ⊢
        refine .fnPtr rfl hβ₂ hC (fun i hi => ?_) ?_
        · have hi' : i < τs.length := by simpa using hi
          rw [List.getElem_map, ← BC.Value.skel_openBody]
          exact (ihτs _ (List.getElem_mem hi')).mp (hτs₁ _ (List.getElem_mem hi'))
        · rw [← BC.Value.skel_openBody]
          exact ihτ.mp hτ₁
      · intro h
        simp only [BC.Value.skel] at h hβ₂
        obtain ⟨hC, hτs₁, hτ₁⟩ := BorrowCheck.BC.Value.AllLiveLifetimes.fnPtr_forall h hβ₂
        refine .fnPtr rfl hβ₁ hC (fun i hi => ?_) ?_
        · refine (ihτs _ (List.getElem_mem hi)).mpr ?_
          rw [BC.Value.skel_openLft]
          exact hτs₁ _ (List.mem_map_of_mem (List.getElem_mem hi))
        · refine ihτ.mpr ?_
          rw [BC.Value.skel_openLft]
          exact hτ₁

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
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ h
      obtain ⟨βs, hfr, hC, hτs, hτ⟩ := BorrowCheck.BC.Value.AllLiveLifetimes_fnPtr.mp h
      obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
      have hfr' : BorrowCheck.BC.Fresh n βs
          (Γ.lifetimes ∪ ((BorrowCheck.BC.Value.fnPtr n C τs τ).substSymbols ρ).allLifetimes) := by
        rwa [BorrowCheck.BC.Value.allLifetimes_substSymbols]
      simp only [BorrowCheck.BC.Value.substSymbols] at hfr' ⊢
      refine .fnPtr rfl hfr' hC (fun i hi => ?_) ?_
      · have hi' : i < τs.length := by simpa using hi
        rw [List.getElem_map, ← BorrowCheck.BC.Value.substSymbols_openBody]
        exact ihs _ (List.getElem_mem hi') (hτs _ (List.getElem_mem hi'))
      · rw [← BorrowCheck.BC.Value.substSymbols_openBody]
        exact ih hτ

end BorrowCheck.LLBCA

end
