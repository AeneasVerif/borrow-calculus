module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.VariantsPointwise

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
def BC.Ty.skel : BC.Ty → BC.Ty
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
  | .variants T _ V =>
      .variants T [] (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map skel))

theorem BC.Ty.skel_variants (T : String) (τs : List BC.Ty) (V : List (Option (List BC.Ty))) :
    BC.Ty.skel (.variants T τs V) = .variants T [] (V.map (Option.map (List.map BC.Ty.skel))) := by
  simp only [BC.Ty.skel, BorrowCheck.BC.Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

/-- The skeleton commutes with opening a binder. -/
theorem BC.Ty.skel_openLft (βs : List (Option Lifetime)) (τ : BC.Ty) :
    ∀ k, BC.Ty.skel (τ.open βs k) = (BC.Ty.skel τ).open βs k := by
  apply BorrowCheck.BC.Ty.rec
    (motive_1 := fun τ => ∀ k, BC.Ty.skel (τ.open βs k) = (BC.Ty.skel τ).open βs k)
    (motive_2 := fun τs => ∀ k,
      (τs.map (BorrowCheck.BC.Ty.open βs k)).map BC.Ty.skel =
        (τs.map BC.Ty.skel).map (BorrowCheck.BC.Ty.open βs k))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ k,
      (υs.map (BorrowCheck.BC.Ty.open βs k)).map BC.Ty.skel =
        (υs.map BC.Ty.skel).map (BorrowCheck.BC.Ty.open βs k))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ k,
      (υs.map (BorrowCheck.BC.Ty.open βs k)).map BC.Ty.skel =
        (υs.map BC.Ty.skel).map (BorrowCheck.BC.Ty.open βs k))
    (t := τ)
  case lit | var | symbolic | bot =>
    intros; simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, List.map_nil]
  case tuple =>
    intro τs ih k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ih k]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ihp k, ihq k]
  case shrBorrow | mutLoan | shrLoan | box =>
    intros
    rename_i ih k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ih k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ihp k, ihf k]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ihp k, ihq k, ihf k]
  case adt =>
    intro T αs τs ih k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ih k]
  case cons =>
    intro T n τs υs _ ihυ k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ihυ k, List.map_nil]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, ihs (k + 1), ih (k + 1)]
  case ifThenElse =>
    intro s a b iha ihb k
    simp only [BorrowCheck.BC.Ty.open, BC.Ty.skel, iha k, ihb k]
  case variants =>
    intro T τs V _ ihV k
    rw [BorrowCheck.BC.Ty.open_variants, BC.Ty.skel_variants, BC.Ty.skel_variants,
      BorrowCheck.BC.Ty.open_variants, List.map_nil,
      BorrowCheck.BC.Variants.map_optMap_comm fun υs h => ihV υs h k]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih k, ihs k]
  case nil => exact BorrowCheck.BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BorrowCheck.BC.Variants.forall_cons h₀ h
  case none => exact BorrowCheck.BC.OptTys.forall_none
  case some => intro υs h; exact BorrowCheck.BC.OptTys.forall_some h

theorem BC.Ty.skel_openBody (βs : List (Option Lifetime)) (τ : BC.Ty) :
    BC.Ty.skel (τ.open βs) = (BC.Ty.skel τ).open βs :=
  BC.Ty.skel_openLft βs τ 0

/-- Validity only depends on the skeleton. -/
theorem BC.Ty.allValid_skel :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, τ.ValidLifetimes Γ ↔ (BC.Ty.skel τ).ValidLifetimes Γ := by
  have hlist : ∀ {τs : List BC.Ty},
      (∀ τ ∈ τs, ∀ {Γ : BC.LftCtx}, τ.ValidLifetimes Γ ↔ (BC.Ty.skel τ).ValidLifetimes Γ) →
      ∀ {Γ : BC.LftCtx}, BorrowCheck.BC.Tys.ValidLifetimes Γ τs ↔
        BorrowCheck.BC.Tys.ValidLifetimes Γ (τs.map BC.Ty.skel) := by
    intro τs ih Γ
    rw [BorrowCheck.BC.Tys.allValid_iff, BorrowCheck.BC.Tys.allValid_iff]
    constructor
    · intro h τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact (ih τ hτ).mp (h τ hτ)
    · intro h τ hτ
      exact (ih τ hτ).mpr (h _ (List.mem_map_of_mem hτ))
  intro τ
  induction τ using BorrowCheck.BC.Ty.induct_open with
  | lit | var | symbolic => intro Γ; simp only [BC.Ty.skel]
  | bot =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_bot, BC.Ty.ValidLifetimes_bot]
  | tuple τs ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_tuple, BC.Ty.ValidLifetimes_tuple]
      exact hlist ih
  | mutBorrow α p c ihp ihc =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_mutBorrow, BC.Ty.ValidLifetimes_mutBorrow]
      exact and_congr Iff.rfl (and_congr ihp ihc)
  | shrBorrow α p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_shrBorrow, BC.Ty.ValidLifetimes_shrBorrow]
      exact and_congr Iff.rfl ih
  | mutLoan α p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_mutLoan, BC.Ty.ValidLifetimes_mutLoan]
      exact and_congr Iff.rfl ih
  | shrLoan α p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_shrLoan, BC.Ty.ValidLifetimes_shrLoan]
      exact and_congr Iff.rfl ih
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_resLoan, BC.Ty.ValidLifetimes_resLoan]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp (and_congr ihc ihf)))
  | resBorrow α p β f ihp ihf =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_resBorrow, BC.Ty.ValidLifetimes_resBorrow]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp ihf))
  | box p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_box, BC.Ty.ValidLifetimes_box]
      exact ih
  | adt T αs τs ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_adt, BC.Ty.ValidLifetimes_adt]
      exact and_congr Iff.rfl (hlist ih)
  | cons T n τs υs _ ihυ =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_cons, BC.Ty.ValidLifetimes_cons]
      exact hlist ihυ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_ifThenElse, BC.Ty.ValidLifetimes_ifThenElse]
      exact and_congr ih₀ ih₁
  | variants T τs V _ ihV =>
      intro Γ
      rw [BC.Ty.skel_variants, BC.Ty.ValidLifetimes_variants, BC.Ty.ValidLifetimes_variants,
        BorrowCheck.BC.Variants.forall_mem_map_optMap]
      exact forall₂_congr fun υs hυs => forall₂_congr fun υ hυ => ihV υs hυs υ hυ
  | fnPtr n C τs τ ihτs ihτ _ =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.ValidLifetimes_fnPtr, BC.Ty.ValidLifetimes_fnPtr]
      exact and_congr Iff.rfl (and_congr (hlist ihτs) ihτ)

/-- Layout-equivalent types have the same skeleton. -/
theorem BC.Ty.LayoutEquivalent.skel_eq {D : BorrowCheck.BC.DeclCtx} {v w : BC.Ty}
    (h : BorrowCheck.BC.Ty.LayoutEquivalent D v w) : BC.Ty.skel v = BC.Ty.skel w := by
  have hmap : ∀ {vs ws : List BC.Ty} (hlen : vs.length = ws.length),
      (∀ i (hi : i < vs.length), BC.Ty.skel vs[i] = BC.Ty.skel (ws[i]'(hlen ▸ hi))) →
      vs.map BC.Ty.skel = ws.map BC.Ty.skel := by
    intro vs ws hlen h
    apply List.ext_getElem (by simpa using hlen)
    intro i hi hi'
    simp only [List.getElem_map]
    exact h i (by simpa using hi)
  induction h with
  | refl he => rw [he]
  | tuple hv hw hlen _ ih =>
      subst hv hw; simp only [BC.Ty.skel, hmap hlen ih]
  | mutBorrow hv hw _ _ ihp ihc =>
      subst hv hw; simp only [BC.Ty.skel, ihp, ihc]
  | shrBorrow hv hw _ ih | mutLoan hv hw _ ih | shrLoan hv hw _ ih | box hv hw _ ih =>
      subst hv hw; simp only [BC.Ty.skel, ih]
  | resBorrow hv hw _ _ ihp ihf =>
      subst hv hw; simp only [BC.Ty.skel, ihp, ihf]
  | resLoan hv hw _ _ _ ihp ihc ihf =>
      subst hv hw; simp only [BC.Ty.skel, ihp, ihc, ihf]
  | adt hv hw _ hlen _ ih =>
      subst hv hw; simp only [BC.Ty.skel, hmap hlen ih]
  | cons hv hw _ _ hlen _ ih =>
      subst hv hw; simp only [BC.Ty.skel, hmap hlen ih]
  | bot hv hw _ =>
      subst hv hw; simp only [BC.Ty.skel]
  | @fnPtr _ _ n C τs τs' τ τ' hv hw hlen _ _ ihs ih =>
      subst hv hw
      obtain ⟨βs, hlenβ, hnd, hfr⟩ := BorrowCheck.BC.Lifetime.exists_fresh_list
        ((BC.Ty.skel (.fnPtr n C τs τ)).fullLifetimes ∪
          (BC.Ty.skel (.fnPtr n C τs' τ')).fullLifetimes) n
      have hinj : ∀ X Y : BC.Ty, (∀ β ∈ βs, β ∉ X.fullLifetimes) →
          (∀ β ∈ βs, β ∉ Y.fullLifetimes) →
          X.open (βs.map some) = Y.open (βs.map some) → X = Y := by
        intro X Y hX hY he
        rw [← BC.Ty.closeBody_openBody hnd hX, ← BC.Ty.closeBody_openBody hnd hY, he]
      have hmem : ∀ (X : List BC.Ty) (y : BC.Ty), ∀ x, (x ∈ X ∨ x = y) →
          ∀ a ∈ (BC.Ty.skel x).fullLifetimes,
            a ∈ (BC.Ty.skel (.fnPtr n C X y)).fullLifetimes := by
        intro X y x hx a ha
        simp only [BC.Ty.skel, BC.Ty.fullLifetimes, Finset.mem_union]
        rcases hx with hx | rfl
        · exact Or.inl (Or.inr (BC.Tys.mem_foldl_fullLifetimes (List.mem_map_of_mem hx) ha))
        · exact Or.inr ha
      have hf₀ : ∀ x, (x ∈ τs ∨ x = τ) → ∀ β ∈ βs, β ∉ (BC.Ty.skel x).fullLifetimes :=
        fun x hx β hβ hm => hfr β hβ (Finset.mem_union_left _ (hmem _ _ x hx β hm))
      have hf₁ : ∀ x, (x ∈ τs' ∨ x = τ') → ∀ β ∈ βs, β ∉ (BC.Ty.skel x).fullLifetimes :=
        fun x hx β hβ hm => hfr β hβ (Finset.mem_union_right _ (hmem _ _ x hx β hm))
      simp only [BC.Ty.skel]
      rw [hmap hlen (fun i hi => hinj _ _ (hf₀ _ (Or.inl (List.getElem_mem hi)))
          (hf₁ _ (Or.inl (List.getElem_mem (hlen ▸ hi))))
          (by rw [← BC.Ty.skel_openBody, ← BC.Ty.skel_openBody]; exact ihs βs hlenβ i hi)),
        hinj _ _ (hf₀ _ (Or.inr rfl)) (hf₁ _ (Or.inr rfl))
          (by rw [← BC.Ty.skel_openBody, ← BC.Ty.skel_openBody]; exact ih βs hlenβ)]
  | ifThenElse hv hw _ _ iha ihb =>
      subst hv hw; simp only [BC.Ty.skel, iha, ihb]
  | variants hv hw _ _ hV hnone hlenυ _ ih =>
      subst hv hw
      rw [BC.Ty.skel_variants, BC.Ty.skel_variants,
        BorrowCheck.BC.Variants.map_optMap_eq_of_pointwise hV hnone hlenυ ih]

/-- Validity is invariant under layout equivalence. -/
theorem BC.Ty.LayoutEquivalent.allValid_iff {D : BorrowCheck.BC.DeclCtx} {v w : BC.Ty}
    (h : BorrowCheck.BC.Ty.LayoutEquivalent D v w) (Γ : BC.LftCtx) :
    v.ValidLifetimes Γ ↔ w.ValidLifetimes Γ := by
  rw [BC.Ty.allValid_skel v, BC.Ty.allValid_skel w, BC.Ty.LayoutEquivalent.skel_eq h]

/-- The free lifetimes only depend on the skeleton. -/
theorem BC.Ty.lifetimes_skel (τ : BC.Ty) : (BC.Ty.skel τ).lifetimes = τ.lifetimes := by
  have hlist : ∀ {τs : List BC.Ty}, (∀ τ ∈ τs, (BC.Ty.skel τ).lifetimes = τ.lifetimes) →
      ∀ acc : Finset Lifetime,
        (τs.map BC.Ty.skel).foldl (fun acc τ => acc ∪ τ.lifetimes) acc =
          τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
    intro τs ih
    induction τs with
    | nil => intro acc; rfl
    | cons τ τs ihs =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, ih τ (List.mem_cons_self ..)]
        exact ihs (fun τ hτ => ih τ (List.mem_cons_of_mem _ hτ)) _
  induction τ using BorrowCheck.BC.Ty.induct with
  | lit | var | symbolic | bot => simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes]
  | tuple τs ih => simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, hlist ih]
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, ihp, ihc]
  | shrBorrow α p ih | mutLoan α p ih | shrLoan α p ih | box p ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, ih]
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, ihp, ihc, ihf]
  | ifThenElse s a b iha ihb =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, iha, ihb]
  | adt T αs τs ih => simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, hlist ih]
  | cons T n ts υs _ ihυ => simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, hlist ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.skel, BorrowCheck.BC.Ty.lifetimes, hlist ihs, ih]
  | variants T τs V _ ihV =>
      ext α
      rw [BC.Ty.skel_variants, BorrowCheck.BC.Ty.mem_lifetimes_variants,
        BorrowCheck.BC.Ty.mem_lifetimes_variants]
      constructor
      · rintro ⟨υs', hV', υ', hυ', hα⟩
        obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hV'
        obtain ⟨υs, rfl, rfl⟩ := Option.map_eq_some_iff.mp hfx
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
        exact ⟨υs, hx, υ, hυ, ihV υs hx υ hυ ▸ hα⟩
      · rintro ⟨υs, hV, υ, hυ, hα⟩
        exact ⟨υs.map BC.Ty.skel, List.mem_map.mpr ⟨some υs, hV, rfl⟩, BC.Ty.skel υ,
          List.mem_map_of_mem hυ, (ihV υs hV υ hυ).symm ▸ hα⟩

/-- Layout-equivalent types have the same free lifetimes. -/
theorem BC.Ty.LayoutEquivalent.lifetimes_eq {D : BorrowCheck.BC.DeclCtx} {v w : BC.Ty}
    (h : BorrowCheck.BC.Ty.LayoutEquivalent D v w) : v.lifetimes = w.lifetimes := by
  rw [← BC.Ty.lifetimes_skel v, ← BC.Ty.lifetimes_skel w,
    BC.Ty.LayoutEquivalent.skel_eq h]

/-- Liveness only depends on the skeleton. -/
theorem BC.Ty.allLive_skel :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx},
      τ.LiveLifetimes Γ ↔ (BC.Ty.skel τ).LiveLifetimes Γ := by
  have hlist : ∀ {τs : List BC.Ty},
      (∀ τ ∈ τs, ∀ {Γ : BC.LftCtx},
        τ.LiveLifetimes Γ ↔ (BC.Ty.skel τ).LiveLifetimes Γ) →
      ∀ {Γ : BC.LftCtx}, (∀ τ ∈ τs, τ.LiveLifetimes Γ) ↔
        ∀ τ ∈ τs.map BC.Ty.skel, τ.LiveLifetimes Γ := by
    intro τs ih Γ
    constructor
    · intro h τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact (ih τ hτ).mp (h τ hτ)
    · intro h τ hτ
      exact (ih τ hτ).mpr (h _ (List.mem_map_of_mem hτ))
  intro τ
  induction τ using BorrowCheck.BC.Ty.induct_open with
  | lit | var | symbolic => intro Γ; simp only [BC.Ty.skel]
  | bot =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_bot, BC.Ty.LiveLifetimes_bot]
  | tuple τs ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_tuple, BC.Ty.LiveLifetimes_tuple]
      exact hlist ih
  | mutBorrow α p c ihp ihc =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_mutBorrow, BC.Ty.LiveLifetimes_mutBorrow]
      exact and_congr Iff.rfl (and_congr ihp ihc)
  | shrBorrow α p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_shrBorrow, BC.Ty.LiveLifetimes_shrBorrow]
      exact and_congr Iff.rfl ih
  | mutLoan α p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_mutLoan, BC.Ty.LiveLifetimes_mutLoan]
      exact and_congr Iff.rfl ih
  | shrLoan α p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_shrLoan, BC.Ty.LiveLifetimes_shrLoan]
      exact and_congr Iff.rfl ih
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_resLoan, BC.Ty.LiveLifetimes_resLoan]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp (and_congr ihc ihf)))
  | resBorrow α p β f ihp ihf =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_resBorrow, BC.Ty.LiveLifetimes_resBorrow]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr ihp ihf))
  | box p ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_box, BC.Ty.LiveLifetimes_box]
      exact ih
  | adt T αs τs ih =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_adt, BC.Ty.LiveLifetimes_adt]
      exact and_congr Iff.rfl (hlist ih)
  | cons T n τs υs _ ihυ =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_cons, BC.Ty.LiveLifetimes_cons]
      exact hlist ihυ
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_ifThenElse, BC.Ty.LiveLifetimes_ifThenElse]
      exact and_congr ih₀ ih₁
  | variants T τs V _ ihV =>
      intro Γ
      rw [BC.Ty.skel_variants, BC.Ty.LiveLifetimes_variants, BC.Ty.LiveLifetimes_variants,
        BorrowCheck.BC.Variants.forall_mem_map_optMap]
      exact forall₂_congr fun υs hυs => forall₂_congr fun υ hυ => ihV υs hυs υ hυ
  | fnPtr n C τs τ ihτs ihτ _ =>
      intro Γ; simp only [BC.Ty.skel]
      rw [BC.Ty.LiveLifetimes_fnPtr, BC.Ty.LiveLifetimes_fnPtr]
      exact and_congr Iff.rfl (and_congr (hlist ihτs) ihτ)
/-- Liveness is invariant under layout equivalence. -/
theorem BC.Ty.LayoutEquivalent.allLive_iff {D : BorrowCheck.BC.DeclCtx} {v w : BC.Ty}
    (h : BorrowCheck.BC.Ty.LayoutEquivalent D v w) (Γ : BC.LftCtx) :
    v.LiveLifetimes Γ ↔ w.LiveLifetimes Γ := by
  rw [BC.Ty.allLive_skel v, BC.Ty.allLive_skel w, BC.Ty.LayoutEquivalent.skel_eq h]

/-- Liveness does not depend on symbol names. -/
theorem BC.Ty.allLive_substSymbolicIds (ρ : SymbolicId → SymbolicId) :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, τ.LiveLifetimes Γ →
      (τ.substSymbolicIds ρ).LiveLifetimes Γ := by
  intro τ
  induction τ using BorrowCheck.BC.Ty.induct_open with
  | lit =>
      intro _ _
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      exact .lit rfl
  | var =>
      intro _ _
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      exact .var rfl
  | symbolic =>
      intro _ _
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      exact .symbolic rfl
  | bot =>
      intro _ _
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      exact .bot rfl
  | tuple τs ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_tuple] at h ⊢
      intro τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ hτ (h τ hτ)
  | mutBorrow α p c ihp ihc =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_mutBorrow] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_shrBorrow] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | mutLoan α p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_mutLoan] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | shrLoan α p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_shrLoan] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_resLoan] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_resBorrow] at h ⊢
      exact ⟨h.1, h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box p ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_box] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_adt] at h ⊢
      refine ⟨h.1, fun τ' hτ' => ?_⟩
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ hτ (h.2 τ hτ)
  | cons T n τs υs _ ihυ =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_cons] at h ⊢
      intro υ' hυ'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihυ υ hυ (h υ hυ)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_ifThenElse] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | fnPtr n C τs τ ihτs ihτ _ =>
      intro Γ h
      simp only [BorrowCheck.BC.Ty.substSymbolicIds]
      rw [BC.Ty.LiveLifetimes_fnPtr] at h ⊢
      refine ⟨h.1, fun τ' hτ' => ?_, ihτ h.2.2⟩
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ihτs τ₀ hτ₀ (h.2.1 τ₀ hτ₀)
  | variants T τs V _ ihV =>
      intro Γ h
      rw [BorrowCheck.BC.Ty.substSymbolicIds_variants]
      rw [BC.Ty.LiveLifetimes_variants] at h ⊢
      exact BorrowCheck.BC.Variants.forall_map_optMap_of
        (fun υs hυs υ hυ hl => ihV υs hυs υ hυ hl) h

end BorrowCheck.LLBCA

end
