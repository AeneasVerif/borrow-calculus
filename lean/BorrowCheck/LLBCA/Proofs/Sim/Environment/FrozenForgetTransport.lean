/- Well-formed relational transport through semantic lifetime morphisms. -/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForget
public import BorrowCheck.BC.Proofs.KillLifetimes

@[expose] public section

namespace BorrowCheck.LLBCA.FrozenForget

private theorem killRels_shapes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ : BC.LftCtx}
    {ts ss : List BC.Value} (h : BC.KillRels Ξ ts ss)
    (ht : ∀ t ∈ ts, t.WellFormed D Δ) (hs : ∀ s ∈ ss, s.WellFormed D Δ) :
    ts.map BC.Value.shape = ss.map BC.Value.shape := by
  apply List.ext_getElem
  · simpa only [List.length_map] using h.length
  · intro i hi hi'
    simp only [List.length_map] at hi hi'
    simpa only [List.getElem_map] using
      (BC.KillRel.toCompat (ht _ (List.getElem_mem hi))
        (hs _ (List.getElem_mem hi')) (h.get i hi hi')).toShape

private theorem compatArgs_of_shapes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {ts us ss rs : List BC.Value} (hlen : ts.length = us.length)
    (hc : ∀ i (hi : i < ts.length), BC.Compat D ts[i] us[i])
    (h₁ : ts.map BC.Value.shape = ss.map BC.Value.shape)
    (h₂ : us.map BC.Value.shape = rs.map BC.Value.shape)
    (hs : ∀ s ∈ ss, s.WellFormed D Δ) (hr : ∀ r ∈ rs, r.WellFormed D Δ) :
    ∃ hlen' : ss.length = rs.length,
      ∀ i (hi : i < ss.length), BC.Compat D ss[i] rs[i] := by
  have hl₁ := BC.Values.shape_map_length h₁
  have hl₂ := BC.Values.shape_map_length h₂
  refine ⟨by omega, ?_⟩
  intro i hi
  exact BC.Compat.ofShape (hs _ (List.getElem_mem hi))
    (hr _ (List.getElem_mem (by omega)))
    ((BC.Values.shape_map_getElem h₁ i (by omega) hi).symm.trans
      ((hc i (by omega)).toShape.trans
        (BC.Values.shape_map_getElem h₂ i (by omega) (by omega))))

theorem LftMorphism.adtLftForgettable
    {D : BC.DeclCtx} {Ξ Γ Γ_f : BC.LftCtx} {T : String}
    {αs : List (Option Lifetime)}
    (hm : LftMorphism Ξ.killOpt Γ Γ_f)
    (h : BC.AdtLftForgettable D Γ T αs) :
    BC.AdtLftForgettable D Γ_f T (αs.map Ξ.killOpt) := by
  obtain ⟨T_d, hd, βs, hlen, hcomp, hconstraints⟩ := h
  refine ⟨T_d, hd, βs.map Ξ.killOpt, by simpa using hlen, ?_, ?_⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact hm.comp (hcomp i hi)
  · intro c hc
    rw [← BC.TypeDecl.lftArg_map hm.empty, ← BC.TypeDecl.lftArg_map hm.empty]
    exact hm.le (hconstraints c hc)

/-- Bottom payloads are related by shape rather than by literal erasure.
    Well-formedness supplies the compatibility needed when subtyping observes
    their layouts. The target context remains arbitrary under recursive kills. -/
theorem sharedSubtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {a b : BC.Value}
    (h : BC.SharedSubtype D Δ Γ a b) :
    ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.SharedSubtype D Δ Γ_f a' b' := by
  refine BC.SharedSubtype.rec
    (motive_1 := fun Γ a b _ =>
      ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
      ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
        a'.WellFormed D Δ → b'.WellFormed D Δ →
        BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
        BC.SharedSubtype D Δ Γ_f a' b')
    (motive_2 := fun Γ q τ τ' _ =>
      ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
      ∀ {σ σ' : BC.Value}, τ.WellFormed D Δ → τ'.WellFormed D Δ →
        σ.WellFormed D Δ → σ'.WellFormed D Δ →
        BC.KillRel Ξ τ σ → BC.KillRel Ξ τ' σ' →
        BC.SharedSubtypeV D Δ Γ_f q σ σ')
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h
  case refl =>
    intro _ _ _ he _ _ a' b' _ _ hwa' hwb' hra hrb
    subst he
    exact BC.KillRel.sharedSubtypeDiag _ hwa' hwb' hra hrb
  case transRule =>
    intro Γ a m b h₀ h₁ ih₀ ih₁ Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    have hwm := (h₀.wellFormed_iff hD).mp hwa
    exact .transRule
      (ih₀ _ hm hwa hwm hwa' (BC.Value.wellFormed_killOutside hD hwm)
        hra (BC.KillRel.killOutside Ξ _))
      (ih₁ _ hm hwm hwb (BC.Value.wellFormed_killOutside hD hwm) hwb'
        (BC.KillRel.killOutside Ξ _) hrb)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlft hcp _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, hp₁, hc₁⟩ := hra
      obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.mutBorrow_iff] at hwa hwb hwa' hwb'
      exact .mutBorrow rfl rfl (hm.le hlft)
        (BC.Compat.killRel hwa.2.1 hwb.2.1 hwa'.2.1 hwb'.2.1 hp₁ hp₂ hcp)
        (ih _ hm hwa.2.2 hwb.2.2 hwa'.2.2 hwb'.2.2 hc₁ hc₂)
  case shrBorrow =>
    intro _ _ _ _ _ _ _ he₀ he₁ hlft _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .shrBorrow _ _, .shrBorrow _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, h₁⟩ := hra
      obtain ⟨hl₂, h₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.shrBorrow_iff] at hwa hwb hwa' hwb'
      exact .shrBorrow rfl rfl (hm.le hlft)
        (ih _ hm hwa hwb hwa' hwb' h₁ h₂)
  case mutLoan =>
    intro _ _ _ _ _ _ _ he₀ he₁ hlft _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .mutLoan _ _, .mutLoan _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, h₁⟩ := hra
      obtain ⟨hl₂, h₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.mutLoan_iff] at hwa hwb hwa' hwb'
      exact .mutLoan rfl rfl (hm.le hlft)
        (ih _ hm hwa hwb hwa' hwb' h₁ h₂)
  case shrLoan =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .shrLoan _ _, .shrLoan _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, h₁⟩ := hra
      obtain ⟨hl₂, h₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwb hwa' hwb'
      exact .shrLoan rfl rfl (ih _ hm hwa hwb hwa' hwb' h₁ h₂)
  case box =>
    intro _ _ _ _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .box _, .box _ =>
      simp only [BC.KillRel] at hra hrb
      rw [BC.Value.WellFormed.box_iff] at hwa hwb hwa' hwb'
      exact .box rfl rfl (ih _ hm hwa hwb hwa' hwb' hra hrb)
  case tuple =>
    intro _ _ _ τs τs' he₀ he₁ hlen _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .tuple σs, .tuple σs' =>
      simp only [BC.KillRel] at hra hrb
      rw [BC.Value.WellFormed.tuple_iff] at hwa hwb hwa' hwb'
      have hl₁ := hra.length
      have hl₂ := hrb.length
      refine .tuple rfl rfl (by omega) ?_
      intro i hi
      have hi₀ : i < τs.length := by omega
      have hi₁ : i < τs'.length := by omega
      have hi' : i < σs'.length := by omega
      exact ih i hi₀ _ hm
        (hwa _ (List.getElem_mem hi₀)) (hwb _ (List.getElem_mem hi₁))
        (hwa' _ (List.getElem_mem hi)) (hwb' _ (List.getElem_mem hi'))
        (hra.get i hi₀ hi) (hrb.get i hi₁ hi')
  case bot =>
    intro _ _ _ _ _ he₀ he₁ hcp _ _ a' b' hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match b' with
    | .bot _ =>
      simp only [BC.KillRel] at hrb
      rw [BC.Value.WellFormed.bot_iff] at hwb hwb'
      exact .bot rfl rfl
        (BC.Compat.trans (BC.Compat.symm (BC.KillRel.toCompat hwa hwa' hra))
          (BC.Compat.trans hcp (BC.Compat.ofShape hwb hwb' hrb)))
  case mutBorrowDeadRight =>
    intro _ _ _ _ _ _ he₁ hdead hcp Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    subst he₁
    match b' with
    | .mutBorrow _ _ _ =>
      have hrb' := hrb
      simp only [BC.KillRel] at hrb'
      obtain ⟨hl, _, _⟩ := hrb'
      subst hl
      exact .mutBorrowDeadRight rfl (hm.dead hdead)
        (BC.Compat.killRel hwa hwb hwa' hwb' hra hrb hcp)
  case shrBorrowDeadRight =>
    intro _ _ _ _ _ he₁ hdead hcp Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    subst he₁
    match b' with
    | .shrBorrow _ _ =>
      have hrb' := hrb
      simp only [BC.KillRel] at hrb'
      obtain ⟨hl, _⟩ := hrb'
      subst hl
      exact .shrBorrowDeadRight rfl (hm.dead hdead)
        (BC.Compat.killRel hwa hwb hwa' hwb' hra hrb hcp)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ he₀ he₁ hdead _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a' with
    | .mutLoan _ _ =>
      simp only [BC.KillRel] at hra
      obtain ⟨hl, h₁⟩ := hra
      subst hl
      rw [BC.Value.WellFormed.mutLoan_iff] at hwa hwa'
      exact .mutLoanDeadLeft rfl rfl (hm.dead hdead)
        (ih _ hm hwa hwb hwa' hwb' h₁ hrb)
  case shrLoanLeft =>
    intro _ _ _ _ _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a' with
    | .shrLoan _ _ =>
      simp only [BC.KillRel] at hra
      obtain ⟨_, h₁⟩ := hra
      rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwa'
      exact .shrLoanLeft rfl rfl (ih _ hm hwa hwb hwa' hwb' h₁ hrb)
  case mutLoanRight =>
    intro _ _ _ α _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match b' with
    | .mutLoan _ _ =>
      simp only [BC.KillRel] at hrb
      obtain ⟨hl, h₁⟩ := hrb
      subst hl
      rw [BC.Value.WellFormed.mutLoan_iff] at hwb hwb'
      exact .mutLoanRight rfl rfl
        (ih _ (hm.kill α) hwa hwb hwa' hwb' hra h₁)
  case shrLoanRight =>
    intro _ _ _ _ _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match b' with
    | .shrLoan _ _ =>
      simp only [BC.KillRel] at hrb
      obtain ⟨_, h₁⟩ := hrb
      rw [BC.Value.WellFormed.shrLoan_iff] at hwb hwb'
      exact .shrLoanRight rfl rfl (ih _ hm hwa hwb hwa' hwb' hra h₁)
  case adt =>
    intro _ _ _ _ _ αs αs' τs τs' he₀ he₁ hd hlenα hα _ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .adt _ _ σs, .adt _ _ σs' =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hα₁, hs₁⟩ := hra
      obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
      subst hT₁; subst hT₂; subst hα₁; subst hα₂
      rw [BC.Value.WellFormed.adt_iff] at hwa hwb hwa' hwb'
      have hl₁ := hs₁.length
      have hl₂ := hs₂.length
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlenα) ?_
        (by omega) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact hm.comp (hα i hi)
      · intro j hj
        have hj₀ : j < τs.length := by omega
        have hj₁ : j < τs'.length := by omega
        have hj' : j < σs'.length := by omega
        exact ih j hj₀ _ hm
          (hwa.2 _ (List.getElem_mem hj₀)) (hwb.2 _ (List.getElem_mem hj₁))
          (hwa'.2 _ (List.getElem_mem hj)) (hwb'.2 _ (List.getElem_mem hj'))
          (hs₁.get j hj₀ hj) (hs₂.get j hj₁ hj')
  case cons =>
    intro _ _ _ T n τs τs' υs υs' he₀ he₁ hlenτ hcomp hlenυ _ ihυ Γ_f hm
      a' b' hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .cons _ _ σs ωs, .cons _ _ σs' ωs' =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hn₁, hs₁, hu₁⟩ := hra
      obtain ⟨hT₂, hn₂, hs₂, hu₂⟩ := hrb
      subst hT₁; subst hT₂; subst hn₁; subst hn₂
      rw [BC.Value.WellFormed.cons_iff] at hwa hwb hwa' hwb'
      have hm₁ := hu₁.length
      have hm₂ := hu₂.length
      obtain ⟨hlen', hargs'⟩ := compatArgs_of_shapes hlenτ hcomp hs₁ hs₂ hwa'.1 hwb'.1
      refine .cons rfl rfl hlen' hargs' (by omega) ?_
      intro k hk
      have hk₀ : k < υs.length := by omega
      have hk₁ : k < υs'.length := by omega
      have hk' : k < ωs'.length := by omega
      exact ihυ k hk₀ _ hm
        (hwa.2.2 _ (List.getElem_mem hk₀)) (hwb.2.2 _ (List.getElem_mem hk₁))
        (hwa'.2.2 _ (List.getElem_mem hk)) (hwb'.2.2 _ (List.getElem_mem hk'))
        (hu₁.get k hk₀ hk) (hu₂.get k hk₁ hk')
  case consAdt =>
    intro _ _ _ T T_d n αs' τs τs' υs _ he₀ he₁ hd hlenα hlenτ hcomp hn hf hlenυ _ ihυ
      Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁; subst hf
    match a', b' with
    | .cons _ _ σs ωs, .adt _ _ σs' =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hn₁, hs₁, hu₁⟩ := hra
      obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
      subst hT₁; subst hT₂; subst hn₁; subst hα₂
      rw [BC.Value.WellFormed.cons_iff] at hwa hwa'
      have hfr : BC.KillRels Ξ (T_d.fieldTypes n αs' τs')
          (T_d.fieldTypes n (αs'.map Ξ.killOpt) σs') :=
        BC.KillRels.fieldTypes hs₂
      have hm₁ := hu₁.length
      have hmf := hfr.length
      obtain ⟨hlen', hargs'⟩ := compatArgs_of_shapes hlenτ hcomp hs₁
        (killRels_shapes hs₂ (BC.Value.WellFormed.adt_iff.mp hwb).2
          (BC.Value.WellFormed.adt_iff.mp hwb').2)
        hwa'.1 (BC.Value.WellFormed.adt_iff.mp hwb').2
      refine .consAdt rfl rfl hd (by simpa only [List.length_map] using hlenα)
        hlen' hargs' hn rfl (by omega) ?_
      intro k hk
      have hk₀ : k < υs.length := by omega
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by omega
      have hkf' : k < (T_d.fieldTypes n (αs'.map Ξ.killOpt) σs').length := by omega
      exact ihυ k hk₀ _ hm
        (hwa.2.2 _ (List.getElem_mem hk₀))
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwb k hkf)
        (hwa'.2.2 _ (List.getElem_mem hk))
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwb' k hkf')
        (hu₁.get k hk₀ hk) (hfr.get k hkf hkf')
  case adtStruct =>
    intro _ _ _ T T_d αs τs τs' υs _ he₀ he₁ hd hlenα hone hlenτ hcomp hf hlenυ _ ihυ
      Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁; subst hf
    match a', b' with
    | .adt _ _ σs, .cons _ _ σs' ωs =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hα₁, hs₁⟩ := hra
      obtain ⟨hT₂, hn₂, hs₂, hu₂⟩ := hrb
      subst hT₁; subst hT₂; subst hn₂; subst hα₁
      rw [BC.Value.WellFormed.cons_iff] at hwb hwb'
      have hfr : BC.KillRels Ξ (T_d.fieldTypes 0 αs τs)
          (T_d.fieldTypes 0 (αs.map Ξ.killOpt) σs) :=
        BC.KillRels.fieldTypes hs₁
      have hm₂ := hu₂.length
      have hmf := hfr.length
      obtain ⟨hlen', hargs'⟩ := compatArgs_of_shapes hlenτ hcomp
        (killRels_shapes hs₁ (BC.Value.WellFormed.adt_iff.mp hwa).2
          (BC.Value.WellFormed.adt_iff.mp hwa').2) hs₂
        (BC.Value.WellFormed.adt_iff.mp hwa').2 hwb'.1
      refine .adtStruct rfl rfl hd (by simpa only [List.length_map] using hlenα)
        hone hlen' hargs' rfl (by omega) ?_
      intro k hk
      have hkf : k < (T_d.fieldTypes 0 αs τs).length := by omega
      have hk₀ : k < υs.length := by omega
      have hk' : k < ωs.length := by omega
      exact ihυ k hkf _ hm
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwa k hkf)
        (hwb.2.2 _ (List.getElem_mem hk₀))
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwa' k hk)
        (hwb'.2.2 _ (List.getElem_mem hk'))
        (hfr.get k hkf hk) (hu₂.get k hk₀ hk')
  case covariant =>
    intro _ _ _ _ ih Γ_f hm σ σ' hwa hwb hwa' hwb' hra hrb
    exact .covariant (ih _ hm hwa hwb hwa' hwb' hra hrb)
  case contravariant =>
    intro _ _ _ _ ih Γ_f hm σ σ' hwa hwb hwa' hwb' hra hrb
    exact .contravariant (ih _ hm hwb hwa hwb' hwa' hrb hra)
  case invariant =>
    intro _ _ _ _ _ ih₀ ih₁ Γ_f hm σ σ' hwa hwb hwa' hwb' hra hrb
    exact .invariant (ih₀ _ hm hwa hwb hwa' hwb' hra hrb)
      (ih₁ _ hm hwb hwa hwb' hwa' hrb hra)

/- Share the explicit joint induction, as in BC's killRelCases, so both
   subtype and forgettability transport expose the same checked cases. -/
local syntax "lftMorphismProof " ident : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| lftMorphismProof $rec:ident) => `(tactic| (
  refine $rec (t := h)
    (motive_1 := fun Γ Α a b _ =>
      ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
      ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
        a'.WellFormed D Δ → b'.WellFormed D Δ →
        BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
        BC.Subtype D Δ Γ_f (Α.image Ξ.killOpt) a' b')
    (motive_2 := fun Γ q τ τ' _ =>
      ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
      ∀ {σ σ' : BC.Value}, τ.WellFormed D Δ → τ'.WellFormed D Δ →
        σ.WellFormed D Δ → σ'.WellFormed D Δ →
        BC.KillRel Ξ τ σ → BC.KillRel Ξ τ' σ' →
        BC.SubtypeV D Δ Γ_f q σ σ')
    (motive_3 := fun Γ Α inside τ _ =>
      ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
      ∀ {σ : BC.Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
        BC.KillRel Ξ τ σ →
        BC.Forgettable D Δ Γ_f (Α.image Ξ.killOpt) inside σ)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot
  case refl =>
    intro _ _ _ _ he₀ _ _ a' b' _ _ hwa' hwb' hra hrb
    subst he₀
    exact (BC.KillRel.subtypeDiag _ hwa' hwb' hra hrb).of_empty_alpha
  case transRule =>
    intro _ _ _ _ _ h₀ _ ih₀ ih₁ Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    have hwm := (BC.Subtype.wellFormed_compat hD h₀).1.mp hwa
    exact .transRule
      (ih₀ _ hm hwa hwm hwa'
        (BC.Value.wellFormed_killOutside hD hwm) hra (BC.KillRel.killOutside Ξ _))
      (ih₁ _ hm hwm hwb
        (BC.Value.wellFormed_killOutside hD hwm) hwb'
        (BC.KillRel.killOutside Ξ _) hrb)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, hp₁, hc₁⟩ := hra
      obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.mutBorrow_iff] at hwa hwb hwa' hwb'
      have hsp := ihp _ hm hwb.2.1 hwa.2.1 hwb'.2.1 hwa'.2.1 hp₂ hp₁
      have hsc := ihc _ hm hwa.2.2 hwb.2.2 hwa'.2.2 hwb'.2.2 hc₁ hc₂
      rw [Finset.image_empty] at hsp hsc
      exact .mutBorrow rfl rfl (hm.le hlft) hsp hsc
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .shrBorrow _ _, .shrBorrow _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, h₁⟩ := hra
      obtain ⟨hl₂, h₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.shrBorrow_iff] at hwa hwb hwa' hwb'
      exact .shrBorrow rfl rfl (hm.le hlft)
        (sharedSubtype_morphism hD hss _ hm hwa hwb hwa' hwb' h₁ h₂)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .mutLoan _ _, .mutLoan _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, h₁⟩ := hra
      obtain ⟨hl₂, h₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.mutLoan_iff] at hwa hwb hwa' hwb'
      exact .mutLoan rfl rfl (hm.le hlft) (ih _ hm hwa hwb hwa' hwb' h₁ h₂)
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .shrLoan _ _, .shrLoan _ _ =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hl₁, h₁⟩ := hra
      obtain ⟨hl₂, h₂⟩ := hrb
      subst hl₁; subst hl₂
      rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwb hwa' hwb'
      have hin := ih _ hm hwa hwb hwa' hwb' h₁ h₂
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hm.le hlft) hin
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a' with
    | .shrLoan _ _ =>
      simp only [BC.KillRel] at hra
      obtain ⟨hl, h₁⟩ := hra
      subst hl
      rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwa'
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
        (hm.le hlft) (ih _ hm hwa hwb hwa' hwb' h₁ hrb)
  case box =>
    intro _ _ _ _ _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .box _, .box _ =>
      simp only [BC.KillRel] at hra hrb
      rw [BC.Value.WellFormed.box_iff] at hwa hwb hwa' hwb'
      exact .box rfl rfl (ih _ hm hwa hwb hwa' hwb' hra hrb)
  case tuple =>
    intro _ _ _ _ τs τs' he₀ he₁ hlen _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .tuple σs, .tuple σs' =>
      simp only [BC.KillRel] at hra hrb
      rw [BC.Value.WellFormed.tuple_iff] at hwa hwb hwa' hwb'
      have hl₁ := hra.length
      have hl₂ := hrb.length
      refine .tuple rfl rfl (by omega) ?_
      intro i hi
      have hi₀ : i < τs.length := by omega
      have hi₁ : i < τs'.length := by omega
      have hi' : i < σs'.length := by omega
      exact ih i hi₀ _ hm
        (hwa _ (List.getElem_mem hi₀)) (hwb _ (List.getElem_mem hi₁))
        (hwa' _ (List.getElem_mem hi)) (hwb' _ (List.getElem_mem hi'))
        (hra.get i hi₀ hi) (hrb.get i hi₁ hi')
  case bot =>
    intro _ _ _ _ _ _ he₀ he₁ _ hcp ihf Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match b' with
    | .bot _ =>
      simp only [BC.KillRel] at hrb
      rw [BC.Value.WellFormed.bot_iff] at hwb hwb'
      exact .bot rfl rfl (ihf _ hm hwa hwa' hra)
        (BC.Compat.trans (BC.Compat.ofShape hwb' hwb hrb.symm)
          (BC.Compat.trans hcp (BC.KillRel.toCompat hwa hwa' hra)))
  case mutBorrowDeadRight =>
    intro _ _ _ _ _ _ _ he₁ hdead _ hpc hc ihf Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₁
    match b' with
    | .mutBorrow _ _ _ =>
      have hrb' := hrb
      simp only [BC.KillRel] at hrb'
      obtain ⟨hl, hp, hc'⟩ := hrb'
      subst hl
      have hwbi := hwb
      have hwbi' := hwb'
      rw [BC.Value.WellFormed.mutBorrow_iff] at hwbi hwbi'
      exact .mutBorrowDeadRight rfl (hm.dead hdead)
        (ihf _ hm hwa hwa' hra)
        (BC.Compat.killRel hwbi.2.1 hwbi.2.2 hwbi'.2.1 hwbi'.2.2 hp hc' hpc)
        (BC.Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
  case shrBorrowDeadRight =>
    intro _ _ _ _ _ _ he₁ hdead _ hc ihf Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₁
    match b' with
    | .shrBorrow _ _ =>
      have hrb' := hrb
      simp only [BC.KillRel] at hrb'
      obtain ⟨hl, _⟩ := hrb'
      subst hl
      exact .shrBorrowDeadRight rfl (hm.dead hdead)
        (ihf _ hm hwa hwa' hra)
        (BC.Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a' with
    | .mutLoan _ _ =>
      simp only [BC.KillRel] at hra
      obtain ⟨hl, h₁⟩ := hra
      subst hl
      rw [BC.Value.WellFormed.mutLoan_iff] at hwa hwa'
      exact .mutLoanDeadLeft rfl rfl (hm.dead hdead)
        (ih _ hm hwa hwb hwa' hwb' h₁ hrb)
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a' with
    | .shrLoan _ _ =>
      simp only [BC.KillRel] at hra
      obtain ⟨hl, h₁⟩ := hra
      subst hl
      rw [BC.Value.WellFormed.shrLoan_iff] at hwa hwa'
      exact .shrLoanDeadLeft rfl rfl (hm.dead hdead)
        (ih _ hm hwa hwb hwa' hwb' h₁ hrb)
  case mutLoanRight =>
    intro _ _ _ _ α _ _ he₀ he₁ _ _ ih ihf Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match b' with
    | .mutLoan _ _ =>
      simp only [BC.KillRel] at hrb
      obtain ⟨hl, h₁⟩ := hrb
      subst hl
      rw [BC.Value.WellFormed.mutLoan_iff] at hwb hwb'
      exact .mutLoanRight rfl rfl
        (ih _ (hm.kill α) hwa hwb hwa' hwb' hra h₁)
        (ihf _ hm hwa hwa' hra)
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match b' with
    | .mutLoan _ _ =>
      simp only [BC.KillRel] at hrb
      obtain ⟨_, h₁⟩ := hrb
      rw [BC.Value.WellFormed.mutLoan_iff] at hwb hwb'
      exact .mutLoanSame rfl rfl (ih _ hm hwa hwb hwa' hwb' hra h₁)
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match b' with
    | .shrLoan _ _ =>
      simp only [BC.KillRel] at hrb
      obtain ⟨hl, h₁⟩ := hrb
      subst hl
      rw [BC.Value.WellFormed.shrLoan_iff] at hwb hwb'
      have hin := ih _ hm hwa hwb hwa' hwb' hra h₁
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
    intro _ _ _ _ _ _ αs αs' τs τs' he₀ he₁ hd hlenα hα _ _ ih Γ_f hm a' b'
      hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .adt _ _ σs, .adt _ _ σs' =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hα₁, hs₁⟩ := hra
      obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
      subst hT₁; subst hT₂; subst hα₁; subst hα₂
      rw [BC.Value.WellFormed.adt_iff] at hwa hwb hwa' hwb'
      have hl₁ := hs₁.length
      have hl₂ := hs₂.length
      refine .adt rfl rfl hd (by simpa only [List.length_map] using hlenα) ?_
        (by omega) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact hm.comp (hα i hi)
      · intro j hj
        have hj₀ : j < τs.length := by omega
        have hj₁ : j < τs'.length := by omega
        have hj' : j < σs'.length := by omega
        exact ih j hj₀ _ hm
          (hwa.2 _ (List.getElem_mem hj₀)) (hwb.2 _ (List.getElem_mem hj₁))
          (hwa'.2 _ (List.getElem_mem hj)) (hwb'.2 _ (List.getElem_mem hj'))
          (hs₁.get j hj₀ hj) (hs₂.get j hj₁ hj')
  case cons =>
    intro _ _ _ _ T n τs τs' υs υs' he₀ he₁ hlenτ hcomp hlenυ _ ihυ Γ_f hm
      a' b' hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁
    match a', b' with
    | .cons _ _ σs ωs, .cons _ _ σs' ωs' =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hn₁, hs₁, hu₁⟩ := hra
      obtain ⟨hT₂, hn₂, hs₂, hu₂⟩ := hrb
      subst hT₁; subst hT₂; subst hn₁; subst hn₂
      rw [BC.Value.WellFormed.cons_iff] at hwa hwb hwa' hwb'
      have hm₁ := hu₁.length
      have hm₂ := hu₂.length
      obtain ⟨hlen', hargs'⟩ := compatArgs_of_shapes hlenτ hcomp hs₁ hs₂ hwa'.1 hwb'.1
      refine .cons rfl rfl hlen' hargs' (by omega) ?_
      intro k hk
      have hk₀ : k < υs.length := by omega
      have hk₁ : k < υs'.length := by omega
      have hk' : k < ωs'.length := by omega
      exact ihυ k hk₀ _ hm
        (hwa.2.2 _ (List.getElem_mem hk₀)) (hwb.2.2 _ (List.getElem_mem hk₁))
        (hwa'.2.2 _ (List.getElem_mem hk)) (hwb'.2.2 _ (List.getElem_mem hk'))
        (hu₁.get k hk₀ hk) (hu₂.get k hk₁ hk')
  case consAdt =>
    intro _ _ _ _ T T_d n αs' τs τs' υs _ he₀ he₁ hd hlenα hlenτ hcomp hn hf hlenυ _ ihυ
      Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁; subst hf
    match a', b' with
    | .cons _ _ σs ωs, .adt _ _ σs' =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hn₁, hs₁, hu₁⟩ := hra
      obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
      subst hT₁; subst hT₂; subst hn₁; subst hα₂
      rw [BC.Value.WellFormed.cons_iff] at hwa hwa'
      have hfr : BC.KillRels Ξ (T_d.fieldTypes n αs' τs')
          (T_d.fieldTypes n (αs'.map Ξ.killOpt) σs') :=
        BC.KillRels.fieldTypes hs₂
      have hm₁ := hu₁.length
      have hmf := hfr.length
      obtain ⟨hlen', hargs'⟩ := compatArgs_of_shapes hlenτ hcomp hs₁
        (killRels_shapes hs₂ (BC.Value.WellFormed.adt_iff.mp hwb).2
          (BC.Value.WellFormed.adt_iff.mp hwb').2)
        hwa'.1 (BC.Value.WellFormed.adt_iff.mp hwb').2
      refine .consAdt rfl rfl hd (by simpa only [List.length_map] using hlenα)
        hlen' hargs' hn rfl (by omega) ?_
      intro k hk
      have hk₀ : k < υs.length := by omega
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by omega
      have hkf' : k < (T_d.fieldTypes n (αs'.map Ξ.killOpt) σs').length := by omega
      exact ihυ k hk₀ _ hm
        (hwa.2.2 _ (List.getElem_mem hk₀))
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwb k hkf)
        (hwa'.2.2 _ (List.getElem_mem hk))
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwb' k hkf')
        (hu₁.get k hk₀ hk) (hfr.get k hkf hkf')
  case adtStruct =>
    intro _ _ _ _ T T_d αs τs τs' υs _ he₀ he₁ hd hlenα hone hlenτ hcomp hf hlenυ _ ihυ
      Γ_f hm a' b' hwa hwb hwa' hwb' hra hrb
    subst he₀; subst he₁; subst hf
    match a', b' with
    | .adt _ _ σs, .cons _ _ σs' ωs =>
      simp only [BC.KillRel] at hra hrb
      obtain ⟨hT₁, hα₁, hs₁⟩ := hra
      obtain ⟨hT₂, hn₂, hs₂, hu₂⟩ := hrb
      subst hT₁; subst hT₂; subst hn₂; subst hα₁
      rw [BC.Value.WellFormed.cons_iff] at hwb hwb'
      have hfr : BC.KillRels Ξ (T_d.fieldTypes 0 αs τs)
          (T_d.fieldTypes 0 (αs.map Ξ.killOpt) σs) :=
        BC.KillRels.fieldTypes hs₁
      have hm₂ := hu₂.length
      have hmf := hfr.length
      obtain ⟨hlen', hargs'⟩ := compatArgs_of_shapes hlenτ hcomp
        (killRels_shapes hs₁ (BC.Value.WellFormed.adt_iff.mp hwa).2
          (BC.Value.WellFormed.adt_iff.mp hwa').2) hs₂
        (BC.Value.WellFormed.adt_iff.mp hwa').2 hwb'.1
      refine .adtStruct rfl rfl hd (by simpa only [List.length_map] using hlenα)
        hone hlen' hargs' rfl (by omega) ?_
      intro k hk
      have hkf : k < (T_d.fieldTypes 0 αs τs).length := by omega
      have hk₀ : k < υs.length := by omega
      have hk' : k < ωs.length := by omega
      exact ihυ k hkf _ hm
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwa k hkf)
        (hwb.2.2 _ (List.getElem_mem hk₀))
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hwa' k hk)
        (hwb'.2.2 _ (List.getElem_mem hk'))
        (hfr.get k hkf hk) (hu₂.get k hk₀ hk')
  case covariant =>
    intro _ _ _ _ ih Γ_f hm σ σ' hwa hwb hwa' hwb' hra hrb
    exact .covariant (ih _ hm hwa hwb hwa' hwb' hra hrb)
  case contravariant =>
    intro _ _ _ _ ih Γ_f hm σ σ' hwa hwb hwa' hwb' hra hrb
    exact .contravariant (ih _ hm hwb hwa hwb' hwa' hrb hra)
  case invariant =>
    intro _ _ _ _ _ ih₀ ih₁ Γ_f hm σ σ' hwa hwb hwa' hwb' hra hrb
    exact .invariant (ih₀ _ hm hwa hwb hwa' hwb' hra hrb)
      (ih₁ _ hm hwb hwa hwb' hwa' hrb hra)
  case fVar =>
    intro _ _ _ _ _ _ he hforget himp _ _ σ _ _ hr
    subst he
    match σ with
    | .var _ =>
      simp only [BC.KillRel] at hr
      subst hr
      exact .var rfl hforget himp
  case fBox =>
    intro _ _ _ _ _ he _ ih Γ_f hm σ hw hw' hr
    subst he
    match σ with
    | .box _ =>
      simp only [BC.KillRel] at hr
      rw [BC.Value.WellFormed.box_iff] at hw hw'
      exact .box rfl (ih _ hm hw hw' hr)
  case fTuple =>
    intro _ _ _ _ τs he _ ih Γ_f hm σ hw hw' hr
    subst he
    match σ with
    | .tuple σs =>
      simp only [BC.KillRel] at hr
      rw [BC.Value.WellFormed.tuple_iff] at hw hw'
      have hl := hr.length
      refine .tuple rfl ?_
      intro i hi
      have hi₀ : i < τs.length := by omega
      exact ih i hi₀ _ hm
        (hw _ (List.getElem_mem hi₀)) (hw' _ (List.getElem_mem hi))
        (hr.get i hi₀ hi)
  case fLit =>
    intro _ _ _ _ _ he _ _ σ _ _ hr
    subst he
    match σ with
    | .lit _ =>
      simp only [BC.KillRel] at hr
      subst hr
      exact .lit rfl
  case fMutBorrow =>
    intro _ _ _ _ α _ _ he _ _ ihs ihf Γ_f hm σ hw hw' hr
    subst he
    match σ with
    | .mutBorrow _ _ _ =>
      simp only [BC.KillRel] at hr
      obtain ⟨hl, hp, hc⟩ := hr
      subst hl
      rw [BC.Value.WellFormed.mutBorrow_iff] at hw hw'
      have hf := ihf _ hm hw.2.2 hw'.2.2 hc
      rw [Finset.image_empty] at hf
      refine .mutBorrow rfl ?_ hf
      have hs := ihs _ (hm.kill α) hw.2.2 hw.2.1 hw'.2.2 hw'.2.1 hc hp
      rwa [Finset.image_empty] at hs
  case fShrBorrow =>
    intro _ _ _ _ _ _ he _ _ σ _ _ hr
    subst he
    match σ with
    | .shrBorrow _ _ => exact .shrBorrow rfl
  case fMutLoan =>
    intro _ _ _ _ _ _ he _ hor ih Γ_f hm σ hw hw' hr
    subst he
    match σ with
    | .mutLoan _ _ =>
      simp only [BC.KillRel] at hr
      obtain ⟨hl, h₁⟩ := hr
      subst hl
      rw [BC.Value.WellFormed.mutLoan_iff] at hw hw'
      exact .mutLoan rfl (ih _ hm hw hw' h₁) (hor.imp id hm.dead)
  case fShrLoan =>
    intro _ _ _ _ _ _ he _ hor ih Γ_f hm σ hw hw' hr
    subst he
    match σ with
    | .shrLoan _ _ =>
      simp only [BC.KillRel] at hr
      obtain ⟨hl, h₁⟩ := hr
      subst hl
      rw [BC.Value.WellFormed.shrLoan_iff] at hw hw'
      refine .shrLoan rfl (ih _ hm hw hw' h₁) ?_
      rcases hor with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hm.dead hdead))
      · exact Or.inr (Or.inr ⟨Ξ.killOpt γ, Finset.mem_image_of_mem _ hγ, hm.le hle⟩)
  case fAdt =>
    intro _ _ _ _ _ _ _ _ τs he hd hlenα hlenτ hforget himp hlft _ ih
      Γ_f hm σ hw hw' hr
    subst he
    match σ with
    | .adt _ _ σs =>
      simp only [BC.KillRel] at hr
      obtain ⟨hT, hα, hs⟩ := hr
      subst hT; subst hα
      rw [BC.Value.WellFormed.adt_iff] at hw hw'
      have hl := hs.length
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by omega) hforget himp (hm.adtLftForgettable hlft) ?_
      intro j hj inside_j hcv
      have hj₀ : j < τs.length := by omega
      have hfj := ih j hj₀ inside_j hcv _ hm
        (hw.2 _ (List.getElem_mem hj₀)) (hw'.2 _ (List.getElem_mem hj))
        (hs.get j hj₀ hj)
      rwa [Finset.image_empty] at hfj
  case fCons =>
    intro Γ Α inside v T Td n τs υs he hd hlenτ hn hlenυ hfields ih Γ_f hm σ hw hw' hr
    subst he
    match σ with
    | .cons _ _ σs ωs =>
      simp only [BC.KillRel] at hr
      obtain ⟨hT, hnn, hs, hu⟩ := hr
      subst hT; subst hnn
      rw [BC.Value.WellFormed.cons_iff] at hw hw'
      have hl := BC.Values.shape_map_length hs
      have hlen := hu.length
      refine .cons rfl hd (by omega) hn (by omega) ?_
      intro k hk
      have hk₀ : k < υs.length := by omega
      exact ih k hk₀ _ hm
        (hw.2.2 _ (List.getElem_mem hk₀)) (hw'.2.2 _ (List.getElem_mem hk))
        (hu.get k hk₀ hk)
  case fStruct =>
    intro _ _ _ _ T T_d αs τs _ he hd hlenα hlenτ hone hf _ ih Γ_f hm σ hw hw' hr
    subst he; subst hf
    match σ with
    | .adt _ _ σs =>
      simp only [BC.KillRel] at hr
      obtain ⟨hT, hα, hs⟩ := hr
      subst hT; subst hα
      have hfr : BC.KillRels Ξ (T_d.fieldTypes 0 αs τs)
          (T_d.fieldTypes 0 (αs.map Ξ.killOpt) σs) :=
        BC.KillRels.fieldTypes hs
      have hl := hs.length
      have hmf := hfr.length
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by omega) hone rfl ?_
      intro k hk
      have hkf : k < (T_d.fieldTypes 0 αs τs).length := by omega
      exact ih k hkf _ hm
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hkf)
        (BC.TypeDecl.fieldTypes_wellFormed hD hd hw' k hk)
        (hfr.get k hkf hk)
  case fBot =>
    intro _ _ _ _ _ he _ _ σ _ _ hr
    subst he
    match σ with
    | .bot _ => exact .bot rfl

  ))
end

set_option maxHeartbeats 1000000 in
/-- Transport the entire mutual subtyping/forgettability derivation, including
    arbitrary intermediate types. Those intermediates use their canonical
    `killOutside` images; the given endpoints may retain opaque bottom syntax. -/
theorem subtype_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (h : BC.Subtype D Δ Γ Α a b) :
    ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
    ∀ {a' b' : BC.Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      BC.KillRel Ξ a a' → BC.KillRel Ξ b b' →
      BC.Subtype D Δ Γ_f (Α.image Ξ.killOpt) a' b' := by
  lftMorphismProof BC.Subtype.rec

set_option maxHeartbeats 1000000 in
/-- Forgettability projection of the same explicit mutual transport proof. -/
theorem forgettable_morphism {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {τ : BC.Value} (h : BC.Forgettable D Δ Γ Α inside τ) :
    ∀ Γ_f, LftMorphism Ξ.killOpt Γ Γ_f →
    ∀ {σ : BC.Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
      BC.KillRel Ξ τ σ →
      BC.Forgettable D Δ Γ_f (Α.image Ξ.killOpt) inside σ := by
  lftMorphismProof BC.Forgettable.rec

private theorem killRels_self {Ξ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, BC.KillRel Ξ τ τ) : BC.KillRels Ξ τs τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
    exact ⟨h τ (by simp), ih (fun υ hυ => h υ (by simp [hυ]))⟩

theorem frozenOnly_killOpt (Γ : BC.LftCtx) :
    Γ.frozenOnly.killOpt = keepFrozen Γ := by
  funext α
  cases α with
  | none => rfl
  | some α =>
      by_cases h : α ∈ Γ.frozen
      · have h' : BC.LftLive Γ.frozenOnly α := h
        rw [BC.LftCtx.killOpt, if_pos h', keepFrozen, if_pos h]
      · have h' : ¬ BC.LftLive Γ.frozenOnly α := h
        rw [BC.LftCtx.killOpt, if_neg h', keepFrozen, if_neg h]

/-- Frozen support fixes observable lifetime positions. The bottom case is
    reflexive shape equality, so no claim is made about its hidden lifetimes. -/
theorem allFrozen_killRel {Γ : BC.LftCtx} {τ : BC.Value}
    (h : τ.AllFrozen Γ) : BC.KillRel Γ.frozenOnly τ τ := by
  have hopt : ∀ {α}, BC.LftFrozenOpt Γ α → α = Γ.frozenOnly.killOpt α := by
    rw [frozenOnly_killOpt]
    exact fun hα => (keepFrozen_fixed hα).symm
  have hmap : ∀ {αs : List (Option Lifetime)},
      (∀ α ∈ αs, BC.LftFrozenOpt Γ α) → αs = αs.map Γ.frozenOnly.killOpt := by
    intro αs hf
    calc
      αs = αs.map id := by simp
      _ = αs.map Γ.frozenOnly.killOpt :=
        List.map_congr_left (fun α hα => hopt (hf α hα))
  induction τ using BC.Value.induct with
  | lit | var | bot => rfl
  | tuple τs ih =>
    rw [BC.Value.AllFrozen] at h
    exact killRels_self (fun τ hτ => ih τ hτ (h τ hτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
    rw [BC.Value.AllFrozen] at h
    exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
    rw [BC.Value.AllFrozen] at h
    exact ⟨hopt h.1, ih h.2⟩
  | box τ ih =>
    rw [BC.Value.AllFrozen] at h
    exact ih h
  | adt T αs τs ih =>
    rw [BC.Value.AllFrozen] at h
    exact ⟨rfl, hmap h.1,
      killRels_self (fun τ hτ => ih τ hτ (h.2 τ hτ))⟩
  | cons T n τs υs ihτ ihυ =>
    rw [BC.Value.AllFrozen.eq_def] at h
    exact ⟨rfl, rfl, rfl,
      killRels_self (fun υ hυ => ihυ υ hυ (h υ hυ))⟩

/-- Frozen-only forget constraints survive lifetime-context growth for
    well-formed concretizations, without restricting growth of the frozen set. -/
theorem forget_frozenOnly_mono {D : BC.DeclCtx} {Γ Γ_f : BC.LftCtx}
    {τ : BC.Value} {inside : Bool}
    (hD : D.WellFormed) (hle : Γ.Le Γ_f)
    (hw : τ.WellFormed D BC.TyVarCtx.empty) (hfrozen : τ.AllFrozen Γ)
    (h : BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ) :
    BC.Forgettable D BC.TyVarCtx.empty Γ_f.frozenOnly ∅ inside τ := by
  have hm : LftMorphism Γ.frozenOnly.killOpt Γ.frozenOnly Γ_f.frozenOnly := by
    rw [frozenOnly_killOpt]
    exact keepFrozen_morphism hle
  simpa only [Finset.image_empty] using
    forgettable_morphism hD h _ hm hw hw (allFrozen_killRel hfrozen)

end BorrowCheck.LLBCA.FrozenForget

end
