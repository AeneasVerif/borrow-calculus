module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceAccess
import all BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {pre ρ : Path} {root v : Value} {P : Projs} {k : Capa} {π : Path}
    {m : BC.ExtSubtypeMode} {ty : BC.Literal.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Ω.ClosedCycles) (hacyc : Ω.BorrowDepAcyclic) (hm : ExtModeLive Γ m)
    (hcap : k = .immut ∨ ∃ γ, k = .deref γ)
    (hroot : EnvRead Ω ρ root)
    (hpl : PlaceEval Γ Ω pre root P k v π)
    (hrel : SharedSubtypeVT D Δ Γ m v (BC.Value.lit ty))
    (hal : v.AllValidLifetimes Γ) :
    ∃ q lv π_v, PlaceEval Γ Ω pre root P k (.lit q lv) π_v ∧
      lv.lit.HasType (.lit ty) := by
  have halτ : BC.Value.AllValidLifetimes Γ (BC.Value.lit ty) := by
    simp
  generalize htarget : BC.Value.lit ty = target at hrel halτ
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
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal htarget halτ
  | shrLoanLeft hv hi ih =>
      subst hv
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2 htarget halτ
  | virtualMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl))) hal.2.2.1 htarget halτ
  | fakeMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2 htarget halτ
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1 htarget halτ
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1 htarget halτ
  | ghost hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterGhost rfl (.base rfl rfl))) hal htarget halτ
  | lower hmρ hle hi ih =>
      exact ih hwf ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun _ h hd => by
          cases h
          exact hm.2 _ hmρ (BC.LftDead.leDead hd hle)⟩ hcap hroot hpl hal htarget halτ
  | resLoan hv ha hb hp hc hmem hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resLoan hm
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1) hs).copy halτ
        (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | resLoanExists hv hmρ _ ha hb hp hc hmem hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resLoan hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hb)) hs).copy halτ
        (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | resBorrow hv ha hb hmem hf hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm
        (fun hd => (BC.LftDead.leDead hd ha).not_live hal.1) hs).copy halτ
        (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | resBorrowExists hv hmρ ha hb hmem hc hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd ha)) hs).copy halτ
        (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicResLoan hv hb hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.1) hs halτ
        (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicResLoanExists hv hmρ hb hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hb)) hs halτ
        (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | mutLoan hv hle hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (not_dead_of_live_le hal.1 hle) hs halτ (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | mutLoanExists hv hmρ hle hmem hs | virtualMutLoanExists hv hmρ hle hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hle)) hs halτ (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (not_dead_of_live_le hal.1 hle) hs halτ (BC.Copy.lit (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicMutLoan hv hmem hs =>
      subst hv
      subst htarget
      obtain ⟨ρ_l, hr⟩ := hpl.outputEnvRead hroot
      exact (sharedView_not_copyable hwf hclosed hacyc hr hmem hm.2 hs halτ
        (copyable_of_copy (BC.Copy.lit (Δ := Δ.toBC) rfl rfl))).elim
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a literal or symbolic type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the head inversion of that chain at a literal or
         symbolic type (loans above it), with mode liveness (`ExtModeLive`). -/
      sorry
  | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
  | deadMutBorrow | deadMutBorrowExists | shrBorrow | deadShrBorrow | fakeMutLoan
  | fakeMutLoanExists | shrLoan | box | botBot | adt | adtView | cons | bot | mutLoanRight
    | shrLoanRight | activatedResLoan
  | activatedResBorrow | cyclicResBorrow
  | cyclicResBorrowExists | resLoanDeadRight | resBorrowRight | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse | fnPtr =>
      simp_all only [reduceCtorEq]

theorem source_literalPlace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path} {ty : BC.Literal.Ty}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (ha : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut (.lit ty) π) :
    ∃ q lv π_v, Place Γ E p .immut (.lit q lv) π_v ∧ lv.lit.HasType (.lit ty) := by
  have hsatL : Env.LoansHiddenSat Γ _ :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hi.hiddenWf.2.1.2.2)
  classical
  have haBC := ha
  replace ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut _ π :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) ha
  obtain ⟨ι, hι⟩ := hinj.hasLeftInverse
  have hid : ι ∘ ν = id := funext hι
  have hraw := ha.substSymbols ι
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, BC.Value.substSymbols] at hraw
  have hrawBC := haBC.substSymbols ι
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, BC.Value.substSymbols] at hrawBC
  have hwf := hi.core.wellFormedAndLive
  obtain ⟨v, π_v, ρ, hp, ⟨m, hm, hs, hprovS⟩, hr, hl⟩ := access_shared hwf hsatL
    (by simpa [Env.consAnonList] using hi.hiddenWf.2.2) hi.borrowDepAcyclic hraw
  cases hp with
  | @base i root hfind hlook hplace =>
      have hroot : EnvRead E ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨q, lv, π_out, hplace', htype⟩ :=
        normalize_literal_place hwf hi.closedCycles hi.borrowDepAcyclic
          hm (Or.inl rfl) hroot hplace hs hl
      exact ⟨q, lv, π_out, .base hfind hlook hplace', htype⟩

theorem source_literalPlace_layout
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {τ : BC.Value} {ty : BC.Literal.Ty}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (ha : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut τ π)
    (hl : BC.Value.LayoutEquivalent D τ (.lit ty)) :
    ∃ q lv π_v, Place Γ E p .immut (.lit q lv) π_v ∧ lv.lit.HasType (.lit ty) := by
  cases hl with
  | refl he => subst τ; exact source_literalPlace hinj hi hsat ha
  | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
  | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
  | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he' => cases he'

theorem literal_branch_symbols {branches : BC.PartialMap BC.Literal.Val BC.Block}
    {tag : BC.Literal.Val} {b : BC.Block} (hm : branches[tag]? = some b) :
    blockSymbols b ⊆ literalBranchSymbols branches := by
  obtain ⟨hk, rfl⟩ := BC.PartialMap.getElem?_eq_some_iff.mp hm
  cases branches with
  | mk dom get =>
      intro a ha
      rw [literalBranchSymbols]
      exact Finset.mem_sup.mpr ⟨⟨tag, hk⟩, Finset.mem_attach _ _, ha⟩

theorem literal_type_exists {τ : BC.Value} (h : τ.IsLitType) :
    ∃ ty, τ = .lit ty := by
  cases τ with
  | lit ty => exact ⟨ty, rfl⟩
  | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | symbolic | ifThenElse | fnPtr =>
      simp only [BC.Value.IsLitType] at h

theorem source_symbolicPlace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path} {s : SymbolId}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (ha : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut (.symbolic s .bool) π) :
    ∃ s_r q transparent c π_v,
      ν s_r = s ∧
      BC.EnvAccess Γ.toBC E.toBC p .immut (.symbolic s_r .bool) π ∧
      Place Γ E p .immut (.lit q ⟨transparent, .bool c⟩) π_v := by
  have hsatL : Env.LoansHiddenSat Γ _ :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hi.hiddenWf.2.1.2.2)
  classical
  have haBC := ha
  replace ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut _ π :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) ha
  obtain ⟨ι, hι⟩ := hinj.hasLeftInverse
  have hid : ι ∘ ν = id := funext hι
  have hraw := ha.substSymbols ι
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, BC.Value.substSymbols] at hraw
  have hrawBC := haBC.substSymbols ι
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, BC.Value.substSymbols] at hrawBC
  have hback : ν (ι s) = s := by
    have hm : s ∈ (E.toBCWithSymbols ν).symbols :=
      envRead_symbols_subset ha.toRead (by simp only [BC.Value.symbols, Finset.mem_singleton])
    rw [Env.toBCWithSymbols, BC.Env.symbols_substSymbols] at hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    rw [hι t]
  have hwf := hi.core.wellFormedAndLive
  obtain ⟨v, π_v, ρ, hp, ⟨m, hm, hs, hprovS⟩, hr, hl⟩ := access_shared hwf hsatL
    (by simpa [Env.consAnonList] using hi.hiddenWf.2.2) hi.borrowDepAcyclic hraw
  obtain ⟨Α, hwv⟩ := hwf.wellFormed_of_envRead hr
  have hscalar := SharedSubtypeVT.trans hm.1 hwf.declsWf hwv hprovS.satBelowMode hs
    (BC.ExtSubtype.symbolicElim (Α := ∅) rfl rfl (by
      rintro rfl
      rcases hm.1 with h | ⟨_, h⟩
      · cases h
      · cases h))
  cases hp with
  | @base i root hfind hlook hplace =>
      have hroot : EnvRead E ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨q, ⟨transparent, lit⟩, π_out, hplace', htype⟩ :=
        normalize_literal_place hwf hi.closedCycles hi.borrowDepAcyclic
          hm (Or.inl rfl) hroot hplace hscalar hl
      cases lit with
      | bool c =>
          exact ⟨ι s, q, transparent, c, π_out, hback, hrawBC, .base hfind hlook hplace'⟩
      | int τ_int n =>
          simp [BC.Literal.Val.HasType, BC.Literal.Val.toType, BC.Literal.Val.ty] at htype

/-- A shared view `symbolic s ty` of a place is realized by a physical literal
    carrying the same tag `s`, whatever its visibility. -/
theorem normalize_symbolic_place
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {pre ρ : Path} {root v : Value} {P : Projs} {k : Capa} {π : Path}
    {m : BC.ExtSubtypeMode} {s : SymbolId} {ty : BC.Literal.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hclosed : Ω.ClosedCycles) (hacyc : Ω.BorrowDepAcyclic) (hm : ExtModeLive Γ m)
    (hcap : k = .immut ∨ ∃ γ, k = .deref γ)
    (hroot : EnvRead Ω ρ root)
    (hpl : PlaceEval Γ Ω pre root P k v π)
    (hrel : SharedSubtypeVT D Δ Γ m v (BC.Value.symbolic s ty))
    (hal : v.AllValidLifetimes Γ) :
    ∃ vis lv π_v, PlaceEval Γ Ω pre root P k (.lit (some (s, vis)) lv) π_v ∧
      lv.lit.HasType (.lit ty) := by
  have halτ : BC.Value.AllValidLifetimes Γ (BC.Value.symbolic s ty) := by
    simp
  generalize htarget : BC.Value.symbolic s ty = target at hrel halτ
  induction hrel generalizing pre ρ root P k π with
  | symbolicSubtype hv ht hs =>
      subst hv
      cases htarget.trans ht
      exact ⟨_, _, π, hpl, literal_hasType_of_view (shared_scalar_view hs)⟩
  | botEnter hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterVirtualBottom rfl (.base rfl rfl))) hal htarget halτ
  | shrLoanLeft hv hi ih =>
      subst hv
      have hnotMut : k ≠ .mut := by
        rcases hcap with rfl | ⟨γ, rfl⟩
        · decide
        · simp
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterSharedLoan rfl hnotMut (.base rfl rfl))) hal.2 htarget halτ
  | virtualMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterVirtualMutLoan rfl hcap (.base rfl rfl))) hal.2.2.1 htarget halτ
  | fakeMutLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterFakeMutLoan rfl (.base rfl rfl))) hal.2 htarget halτ
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterActivatedResLoan rfl (.base rfl rfl))) hal.2.2.1 htarget halτ
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl))) hal.2.2.1 htarget halτ
  | ghost hv hi ih =>
      subst hv
      exact ih hwf hm hcap hroot
        (hpl.then_empty (.enterGhost rfl (.base rfl rfl))) hal htarget halτ
  | lower hmρ hle hi ih =>
      exact ih hwf ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun _ h hd => by
          cases h
          exact hm.2 _ hmρ (BC.LftDead.leDead hd hle)⟩ hcap hroot hpl hal htarget halτ
  | resLoan hv ha hb hp hc hmem hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resLoan hm
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1) hs).copy halτ
        (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | resLoanExists hv hmρ _ ha hb hp hc hmem hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resLoan hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hb)) hs).copy halτ
        (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | resBorrow hv ha hb hmem hf hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm
        (fun hd => (BC.LftDead.leDead hd ha).not_live hal.1) hs).copy halτ
        (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | resBorrowExists hv hmρ ha hb hmem hc hs =>
      subst hv
      subst htarget
      exact ((ExtReservedRoot.resBorrow (current := .tuple []) hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd ha)) hs).copy halτ
        (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicResLoan hv hb hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (fun hd => (BC.LftDead.leDead hd hb).not_live hal.1) hs halτ
        (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicResLoanExists hv hmρ hb hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hb)) hs halτ
        (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | mutLoan hv hle hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (not_dead_of_live_le hal.1 hle) hs halτ (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | mutLoanExists hv hmρ hle hmem hs | virtualMutLoanExists hv hmρ hle hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (fun hd => hm.2 _ hmρ (BC.LftDead.leDead hd hle)) hs halτ (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      subst htarget
      exact (BC.ExtSubtype.usableMutLoan_not_copy hm
        (not_dead_of_live_le hal.1 hle) hs halτ (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl)).elim
  | cyclicMutLoan hv hmem hs =>
      subst hv
      subst htarget
      obtain ⟨ρ_l, hr⟩ := hpl.outputEnvRead hroot
      exact (sharedView_not_copyable hwf hclosed hacyc hr hmem hm.2 hs halτ
        (copyable_of_copy (BC.Copy.symbolic (Δ := Δ.toBC) rfl rfl))).elim
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a literal or symbolic type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the head inversion of that chain at a literal or
         symbolic type (loans above it), with mode liveness (`ExtModeLive`). -/
      sorry
  | lit | symbolicElim | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow
  | cyclicMutBorrowExists | deadMutBorrow | deadMutBorrowExists | shrBorrow | deadShrBorrow
  | fakeMutLoan | fakeMutLoanExists | shrLoan | box | botBot | adt | adtView | cons | bot
  | mutLoanRight | shrLoanRight | activatedResLoan | activatedResBorrow
  | cyclicResBorrow | cyclicResBorrowExists | resLoanDeadRight | resBorrowRight
  | ifThenElseTrue | ifThenElseFalse | fnPtr =>
      simp_all only [reduceCtorEq]

/-- `source_symbolicPlace`, additionally exposing the physical tag of the
    observed Boolean literal: it is the guard's preimage `s_r`. -/
theorem source_symbolicPlace_tagged
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path} {s : SymbolId}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (ha : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut (.symbolic s .bool) π) :
    ∃ s_r vis transparent c π_v,
      ν s_r = s ∧
      BC.EnvAccess Γ.toBC E.toBC p .immut (.symbolic s_r .bool) π ∧
      Place Γ E p .immut (.lit (some (s_r, vis)) ⟨transparent, .bool c⟩) π_v := by
  have hsatL : Env.LoansHiddenSat Γ _ :=
    hsat.loansHiddenSat (by simpa [Env.consAnonList] using hi.hiddenWf.2.1.2.2)
  classical
  have haBC := ha
  replace ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut _ π :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) ha
  obtain ⟨ι, hι⟩ := hinj.hasLeftInverse
  have hid : ι ∘ ν = id := funext hι
  have hraw := ha.substSymbols ι
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, BC.Value.substSymbols] at hraw
  have hrawBC := haBC.substSymbols ι
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, BC.Value.substSymbols] at hrawBC
  have hback : ν (ι s) = s := by
    have hm : s ∈ (E.toBCWithSymbols ν).symbols :=
      envRead_symbols_subset ha.toRead (by simp only [BC.Value.symbols, Finset.mem_singleton])
    rw [Env.toBCWithSymbols, BC.Env.symbols_substSymbols] at hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    rw [hι t]
  have hwf := hi.core.wellFormedAndLive
  obtain ⟨v, π_v, ρ, hp, ⟨m, hm, hs, hprovS⟩, hr, hl⟩ := access_shared hwf hsatL
    (by simpa [Env.consAnonList] using hi.hiddenWf.2.2) hi.borrowDepAcyclic hraw
  cases hp with
  | @base i root hfind hlook hplace =>
      have hroot : EnvRead E ⟨i, []⟩ root := .base hlook (.base rfl rfl)
      obtain ⟨vis, ⟨transparent, lit⟩, π_out, hplace', htype⟩ :=
        normalize_symbolic_place hwf hi.closedCycles hi.borrowDepAcyclic
          hm (Or.inl rfl) hroot hplace hs hl
      cases lit with
      | bool c =>
          exact ⟨ι s, vis, transparent, c, π_out, hback, hrawBC, .base hfind hlook hplace'⟩
      | int τ_int n =>
          simp [BC.Literal.Val.HasType, BC.Literal.Val.toType, BC.Literal.Val.ty] at htype

theorem source_symbolicPlace_layout
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {E : Env}
    {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {τ : BC.Value} {s : SymbolId}
    (hinj : Function.Injective ν) (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E)
    (ha : BC.EnvAccess Γ.toBC (E.toBCWithSymbols ν) p .immut τ π)
    (hl : BC.Value.LayoutEquivalent D τ (.symbolic s .bool)) :
    ∃ s_r q transparent c π_v,
      ν s_r = s ∧
      BC.EnvAccess Γ.toBC E.toBC p .immut (.symbolic s_r .bool) π ∧
      Place Γ E p .immut (.lit q ⟨transparent, .bool c⟩) π_v := by
  cases hl with
  | refl he => subst τ; exact source_symbolicPlace hinj hi hsat ha
  | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
  | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
  | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he' => cases he'

theorem source_guard_not_imported
    {Γ : BC.LftCtx} {Ω : BC.Env}
    {p : BC.Place} {π : BC.Path} {s : SymbolId} {F K : Finset SymbolId}
    (hp : PreparedSourceNamespace F K Ω)
    (ha : BC.EnvAccess Γ Ω p .immut (.symbolic s .bool) π) : s ∉ F := by
  have hm : s ∈ Ω.symbols :=
    envRead_symbols_subset ha.toRead (by simp only [BC.Value.symbols, Finset.mem_singleton])
  exact Finset.disjoint_left.mp hp (Finset.mem_union_left K hm)

theorem physical_guard_not_imported
    {ν₀ ν : SymbolId → SymbolId} {imported protectedSymbols : Finset SymbolId}
    {s_r s : SymbolId} (he : ν s_r = s)
    (hag : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν)
    (hs : s ∉ imported.image ν₀) : s_r ∉ imported := by
  intro hm
  apply hs
  exact Finset.mem_image.mpr
    ⟨s_r, hm, (hag s_r (Finset.mem_union_left _ hm)).symm.trans he⟩

end BorrowCheck.LLBCA.Call

end
