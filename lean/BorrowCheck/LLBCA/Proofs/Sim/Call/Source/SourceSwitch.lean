module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.BC.Proofs.Basic


@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private BorrowCheck.LLBCA.shared_scalar_view
  from BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

private theorem literal_hasType_of_view {lit : BC.Literal.Val} {ty : BC.Literal.Ty}
    (h : ty = .val lit ∨ ty = lit.ty) : lit.HasType (.lit ty) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by simp only [BC.Literal.Val.toType])

theorem normalize_literal_place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω : Env}
    {pre ρ : Path} {root v : Value} {P : Projs} {k : Capa} {π : Path}
    {ty : BC.Literal.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid : ∀ x ∈ Ω.hidden, x ∈ Γ.live)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hclosed : Ω.ClosedCycles) (hacyc : Ω.BorrowDepAcyclic)
    (hcap : k = .immut ∨ ∃ γ, k = .deref γ)
    (hroot : EnvRead Ω ρ root)
    (hpl : PlaceEval Γp Ω pre root P k v π)
    (hrel : SharedSubtypeVT D Δ Γ v (.lit ty))
    (hal : v.AllValidLifetimes Γ) :
    ∃ q lv π_v, PlaceEval Γp Ω pre root P k (.lit q lv) π_v ∧
      lv.lit.HasType (.lit ty) := by
  generalize htarget : BC.Ty.lit ty = target at hrel
  induction hrel generalizing pre ρ root P k π with
  | lit hv ht hs =>
      subst hv
      cases htarget.trans ht
      subst ht
      exact ⟨none, _, π, hpl, literal_hasType_of_view hs.literal_view⟩
  | symbolicElim hv ht hs ih =>
      subst hv
      cases htarget.trans ht
      subst ht
      exact ⟨_, _, π, hpl, literal_hasType_of_view (shared_scalar_view hs)⟩
  | botEnter hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal htarget
  | deadMutBorrowEnter hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterDeadMutBorrow rfl (.base rfl rfl))) hal.2.2.2.2.2 htarget
  | deadShrBorrowEnter hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterDeadShrBorrow rfl (.base rfl rfl))) hal.2.2.2 htarget
  | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases htarget.trans ht
  | shrLoanLeft hv hi ih =>
      subst hv
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2 htarget
  | virtualMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl))) hal.2.2.1 htarget
  | fakeMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2 htarget
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1 htarget
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1 htarget
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      rw [← htarget] at hs
      exact ((SharedReservedRoot.resLoan
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1) hs).copy
        (.lit rfl) (BC.Copy.lit (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      rw [← htarget] at hs
      exact ((SharedReservedRoot.resBorrow (current := .tuple [])
        (fun hd => (BC.LftDead.leDead hd ha).not_live hal.1) hs).copy
        (.lit rfl) (BC.Copy.lit (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicResLoan hv hb hm hs =>
      subst hv
      rw [← htarget] at hs
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.1) hs
        (.lit rfl) (BC.Copy.lit (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | mutLoan hv hle hmem hs =>
      subst hv
      rw [← htarget] at hs
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        (not_dead_of_live_le hal.1 hle) hs
        (.lit rfl) (BC.Copy.lit (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      rw [← htarget] at hs
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        (not_dead_of_live_le hal.1 hle) hs
        (.lit rfl) (BC.Copy.lit (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicMutLoan hv hmem hs =>
      subst hv
      rw [← htarget] at hs
      obtain ⟨ρ_l, hr⟩ := hpl.outputEnvRead hroot
      exact (sharedView_not_copyable_le hwf hhid hcl hclosed hacyc hr hmem hs
        (.lit rfl) (.lit rfl) (.lit rfl)).elim
  | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons
  | bot | mutLoanRight | shrLoanRight
  | activatedResLoan | activatedResBorrow | cyclicResBorrow | resLoanDeadRight
  | resBorrowRight | symbolicSubtype | ifThenElseTrue | ifThenElseFalse
  | variants | consVariants | variantsAdt | variantsCons =>
      simp_all only [reduceCtorEq]
  | folded hv hne hs =>
      subst hv
      obtain ⟨ρ_l, hr⟩ := hpl.outputEnvRead hroot
      obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
      obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
      rw [← htarget] at hs
      exact absurd hs.toShape (by simp [BC.Ty.shape])
  | fnPtr hv hτ' =>
      rw [← htarget] at hτ'
      cases hτ'

theorem source_literalPlace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path} {ty : BC.Literal.Ty}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut (.lit ty) π) :
    ∃ q lv π_v, Place Γ E p .immut (.lit q lv) π_v ∧ lv.lit.HasType (.lit ty) := by
  classical
  obtain ⟨ι, hι⟩ := hinj.hasLeftInverse
  have hid : ι ∘ ν = id := funext hι
  have hraw := ha.substSymbolicIds ι
  simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds] at hraw
  have hwf := hi.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ E := by simpa only [Env.consAnonList_nil] using hi.hiddenWf
  obtain ⟨v, π_v, ρ, hp, hs, hr, hl⟩ := access_shared_hctx hwf hhw hi.borrowDepAcyclic hraw
  cases hp with
  | @base i root hfind hlook hplace =>
      have hroot : EnvRead E ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨q, lv, π_out, hplace', htype⟩ :=
        normalize_literal_place (hwf.hctx_self hhw.not_live)
          (fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
          (by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _) hi.closedCycles hi.borrowDepAcyclic
          (Or.inl rfl) hroot hplace hs hl
      exact ⟨q, lv, π_out, .base hfind hlook hplace', htype⟩

theorem source_literalPlace_layout
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path}
    {τ : BC.Ty} {ty : BC.Literal.Ty}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut τ π)
    (hl : BC.Ty.LayoutEquivalent D τ (.lit ty)) :
    ∃ q lv π_v, Place Γ E p .immut (.lit q lv) π_v ∧ lv.lit.HasType (.lit ty) := by
  cases hl with
  | refl he => subst τ; exact source_literalPlace hinj hi ha
  | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
  | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
  | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he'
  | variants he he' => cases he'

theorem literal_branch_symbolicIds {branches : BC.PartialMap BC.Literal.Val BC.Block}
    {tag : BC.Literal.Val} {b : BC.Block} (hm : branches[tag]? = some b) :
    blockSymbolicIds b ⊆ literalBranchSymbolicIds branches := by
  obtain ⟨hk, rfl⟩ := BC.PartialMap.getElem?_eq_some_iff.mp hm
  cases branches with
  | mk dom get =>
      intro a ha
      rw [literalBranchSymbolicIds]
      exact Finset.mem_sup.mpr ⟨⟨tag, hk⟩, Finset.mem_attach _ _, ha⟩

theorem literal_type_exists {τ : BC.Ty} (h : τ.IsLitType) :
    ∃ ty, τ = .lit ty := by
  cases τ with
  | lit ty => exact ⟨ty, rfl⟩
  | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | symbolic | ifThenElse | fnPtr | variants =>
      simp only [BC.Ty.IsLitType] at h

theorem source_symbolicPlace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path} {s : SymbolicId}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut (.symbolic s .bool) π) :
    ∃ s_r q transparent c π_v,
      ν s_r = s ∧
      BC.Env.PlaceProj Γ E.toBC p .immut (.symbolic s_r .bool) π ∧
      Place Γ E p .immut (.lit q ⟨transparent, .bool c⟩) π_v := by
  classical
  obtain ⟨ι, hι⟩ := hinj.hasLeftInverse
  have hid : ι ∘ ν = id := funext hι
  have hraw := ha.substSymbolicIds ι
  simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds] at hraw
  have hback : ν (ι s) = s := by
    have hm : s ∈ (E.toBCWithSymbolicIds ν).symbolicIds :=
      envRead_symbolicIds_subset ha.toRead (by simp only [BC.Ty.symbolicIds, Finset.mem_singleton])
    rw [Env.toBCWithSymbolicIds, BC.Env.symbolicIds_substSymbolicIds] at hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    rw [hι t]
  have hwf := hi.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ E := by simpa only [Env.consAnonList_nil] using hi.hiddenWf
  obtain ⟨v, π_v, ρ, hp, hs, hr, hl⟩ := access_shared_hctx hwf hhw hi.borrowDepAcyclic hraw
  obtain ⟨Α, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
  have hscalar := SharedSubtypeVT.trans hwf.declsWf hwv hs
    (BC.SubtypeM.symbolicElim rfl rfl (by decide))
  cases hp with
  | @base i root hfind hlook hplace =>
      have hroot : EnvRead E ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨q, ⟨transparent, lit⟩, π_out, hplace', htype⟩ :=
        normalize_literal_place (hwf.hctx_self hhw.not_live)
          (fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
          (by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _) hi.closedCycles hi.borrowDepAcyclic
          (Or.inl rfl) hroot hplace hscalar hl
      cases lit with
      | bool c =>
          exact ⟨ι s, q, transparent, c, π_out, hback, hraw, .base hfind hlook hplace'⟩
      | int τ_int n =>
          simp [BC.Literal.Val.HasType, BC.Literal.Val.toType, BC.Literal.Val.ty] at htype

/-- A shared view `symbolic s ty` of a place is realized by a physical literal
    carrying the same tag `s`, whatever its visibility. -/
theorem normalize_symbolic_place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω : Env}
    {pre ρ : Path} {root v : Value} {P : Projs} {k : Capa} {π : Path}
    {s : SymbolicId} {ty : BC.Literal.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhid : ∀ x ∈ Ω.hidden, x ∈ Γ.live)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    (hclosed : Ω.ClosedCycles) (hacyc : Ω.BorrowDepAcyclic)
    (hcap : k = .immut ∨ ∃ γ, k = .deref γ)
    (hroot : EnvRead Ω ρ root)
    (hpl : PlaceEval Γp Ω pre root P k v π)
    (hrel : SharedSubtypeVT D Δ Γ v (.symbolic s ty))
    (hal : v.AllValidLifetimes Γ) :
    ∃ vis lv π_v, PlaceEval Γp Ω pre root P k (.lit (some (s, vis)) lv) π_v ∧
      lv.lit.HasType (.lit ty) := by
  generalize htarget : BC.Ty.symbolic s ty = target at hrel
  induction hrel generalizing pre ρ root P k π with
  | symbolicSubtype hv ht hs =>
      subst hv
      cases htarget.trans ht
      exact ⟨_, _, π, hpl, literal_hasType_of_view (shared_scalar_view hs)⟩
  | botEnter hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal htarget
  | deadMutBorrowEnter hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterDeadMutBorrow rfl (.base rfl rfl))) hal.2.2.2.2.2 htarget
  | deadShrBorrowEnter hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterDeadShrBorrow rfl (.base rfl rfl))) hal.2.2.2 htarget
  | mutBorrowDeadRight ht | shrBorrowDeadRight ht => cases htarget.trans ht
  | shrLoanLeft hv hi ih =>
      subst hv
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2 htarget
  | virtualMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl))) hal.2.2.1 htarget
  | fakeMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2 htarget
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1 htarget
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hhid hcl hcap hroot
        (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1 htarget
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      rw [← htarget] at hs
      exact ((SharedReservedRoot.resLoan
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1) hs).copy
        (.symbolic rfl)
        (BC.Copy.symbolic (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      rw [← htarget] at hs
      exact ((SharedReservedRoot.resBorrow (current := .tuple [])
        (fun hd => (BC.LftDead.leDead hd ha).not_live hal.1) hs).copy
        (.symbolic rfl)
        (BC.Copy.symbolic (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicResLoan hv hb hm hs =>
      subst hv
      rw [← htarget] at hs
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.1) hs
        (.symbolic rfl)
        (BC.Copy.symbolic (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | mutLoan hv hle hmem hs =>
      subst hv
      rw [← htarget] at hs
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        (not_dead_of_live_le hal.1 hle) hs
        (.symbolic rfl)
        (BC.Copy.symbolic (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      rw [← htarget] at hs
      exact (BC.SharedSubtype.usableMutLoan_not_copy
        (not_dead_of_live_le hal.1 hle) hs
        (.symbolic rfl)
        (BC.Copy.symbolic (D := D) (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicMutLoan hv hmem hs =>
      subst hv
      rw [← htarget] at hs
      obtain ⟨ρ_l, hr⟩ := hpl.outputEnvRead hroot
      exact (sharedView_not_copyable_le hwf hhid hcl hclosed hacyc hr hmem hs
        (.symbolic rfl) (.symbolic rfl) (.symbolic rfl)).elim
  | lit | symbolicElim | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow
  | deadMutBorrow | shrBorrow | deadShrBorrow | fakeMutLoan | shrLoan | box | botBot | adt | cons
  | bot | mutLoanRight | shrLoanRight
  | activatedResLoan | activatedResBorrow | cyclicResBorrow | resLoanDeadRight
  | resBorrowRight | ifThenElseTrue | ifThenElseFalse
  | variants | consVariants | variantsAdt | variantsCons =>
      simp_all only [reduceCtorEq]
  | folded hv hne hs =>
      subst hv
      obtain ⟨ρ_l, hr⟩ := hpl.outputEnvRead hroot
      obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_hctx hr
      obtain ⟨αs₀, τs₀, rfl⟩ := hwv.pinnedHeader_adt
      rw [← htarget] at hs
      exact absurd hs.toShape (by simp [BC.Ty.shape])
  | fnPtr hv hτ' =>
      rw [← htarget] at hτ'
      cases hτ'

/-- `source_symbolicPlace`, additionally exposing the physical tag of the
    observed Boolean literal: it is the guard's preimage `s_r`. -/
theorem source_symbolicPlace_tagged
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path} {s : SymbolicId}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut (.symbolic s .bool) π) :
    ∃ s_r vis transparent c π_v,
      ν s_r = s ∧
      BC.Env.PlaceProj Γ E.toBC p .immut (.symbolic s_r .bool) π ∧
      Place Γ E p .immut (.lit (some (s_r, vis)) ⟨transparent, .bool c⟩) π_v := by
  classical
  obtain ⟨ι, hι⟩ := hinj.hasLeftInverse
  have hid : ι ∘ ν = id := funext hι
  have hraw := ha.substSymbolicIds ι
  simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds] at hraw
  have hback : ν (ι s) = s := by
    have hm : s ∈ (E.toBCWithSymbolicIds ν).symbolicIds :=
      envRead_symbolicIds_subset ha.toRead (by simp only [BC.Ty.symbolicIds, Finset.mem_singleton])
    rw [Env.toBCWithSymbolicIds, BC.Env.symbolicIds_substSymbolicIds] at hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    rw [hι t]
  have hwf := hi.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ E := by simpa only [Env.consAnonList_nil] using hi.hiddenWf
  obtain ⟨v, π_v, ρ, hp, hs, hr, hl⟩ := access_shared_hctx hwf hhw hi.borrowDepAcyclic hraw
  cases hp with
  | @base i root hfind hlook hplace =>
      have hroot : EnvRead E ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨vis, ⟨transparent, lit⟩, π_out, hplace', htype⟩ :=
        normalize_symbolic_place (hwf.hctx_self hhw.not_live)
          (fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx))
          (by rw [Env.hctx_idem]; exact BC.Ctx.Le.refl _) hi.closedCycles
          hi.borrowDepAcyclic
          (Or.inl rfl) hroot hplace hs hl
      cases lit with
      | bool c =>
          exact ⟨ι s, vis, transparent, c, π_out, hback, hraw, .base hfind hlook hplace'⟩
      | int τ_int n =>
          simp [BC.Literal.Val.HasType, BC.Literal.Val.toType, BC.Literal.Val.ty] at htype

theorem source_symbolicPlace_layout
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env}
    {ν : SymbolicId → SymbolicId} {p : BC.Place} {π : BC.Path}
    {τ : BC.Ty} {s : SymbolicId}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E)
    (ha : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .immut τ π)
    (hl : BC.Ty.LayoutEquivalent D τ (.symbolic s .bool)) :
    ∃ s_r q transparent c π_v,
      ν s_r = s ∧
      BC.Env.PlaceProj Γ E.toBC p .immut (.symbolic s_r .bool) π ∧
      Place Γ E p .immut (.lit q ⟨transparent, .bool c⟩) π_v := by
  cases hl with
  | refl he => subst τ; exact source_symbolicPlace hinj hi ha
  | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
  | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
  | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he'
  | variants he he' => cases he'

theorem source_guard_not_imported
    {Γ : BC.LftCtx} {Ω : BC.Env}
    {p : BC.Place} {π : BC.Path} {s : SymbolicId} {F K : Finset SymbolicId}
    (hp : PreparedSourceNamespace F K Ω)
    (ha : BC.Env.PlaceProj Γ Ω p .immut (.symbolic s .bool) π) : s ∉ F := by
  have hm : s ∈ Ω.symbolicIds :=
    envRead_symbolicIds_subset ha.toRead (by simp only [BC.Ty.symbolicIds, Finset.mem_singleton])
  exact Finset.disjoint_left.mp hp (Finset.mem_union_left K hm)

theorem physical_guard_not_imported
    {ν₀ ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    {s_r s : SymbolicId} (he : ν s_r = s)
    (hag : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν)
    (hs : s ∉ imported.image ν₀) : s_r ∉ imported := by
  intro hm
  apply hs
  exact Finset.mem_image.mpr
    ⟨s_r, hm, (hag s_r (Finset.mem_union_left _ hm)).symm.trans he⟩

end BorrowCheck.LLBCA.Call

end
