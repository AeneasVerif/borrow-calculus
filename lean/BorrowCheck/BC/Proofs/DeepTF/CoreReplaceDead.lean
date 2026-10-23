/-
  BorrowCheck.BC.Proofs.DeepTF.CoreReplaceDead — the core (shared and regular)
  subtyping between `callable`, well-formed types is transported along
  `replace_dead(Γ, γ, ·)` (R4).

  A core derivation may pass, by `Subtype-Trans`, through types that are not `callable`
  (with dead loans, which `replace_dead` makes live), so it is first made deep and
  trans-free by the completeness of the shared form (`SharedSubtype.toSharedDTF`, which
  does not use the regular cut). Between `callable` types a deep shared derivation only
  uses rules with a regular counterpart (`SharedDTF.toSubtypeDTFC`), so the regular form
  follows from the shared one: a regular derivation is a shared one (`Subtype.toShared`),
  the shared one is transported (`SharedDTF.replaceDead`), and turned back into a regular
  one.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Completeness

@[expose] public section

namespace BorrowCheck.BC

/-! ### Shared derivations between `callable` types are regular -/

set_option maxHeartbeats 1000000 in
/-- A deep shared derivation between `callable`, well-formed types is a deep regular one,
    at any index: `callable` types have no loan, reserved borrow, `⊥`, symbolic value or
    conditional type, and the remaining shared rules have regular counterparts whose
    premises are again between `callable`, well-formed types. -/
theorem SharedDTF.toSubtypeDTFC {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {a b : Value} (h : SharedDTF D Δ Γ a b) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) (Α : LftSet) :
    SubtypeDTF D Δ Γ Α a b := by
  refine SharedDTF.rec
    (motive_1 := fun _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ a b _ => a.Callable D Δ → b.Callable D Δ → a.WellFormed D Δ →
      b.WellFormed D Δ → ∀ Α : LftSet, SubtypeDTF D Δ Γ Α a b)
    (motive_4 := fun Γ q a b _ => a.Callable D Δ → b.Callable D Δ → a.WellFormed D Δ →
      b.WellFormed D Δ → SubtypeVDTF D Δ Γ q a b)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant
    ?srefl ?sliteralValue ?smutBorrow ?sshrBorrow ?smutLoan ?sshrLoan ?sresBorrow ?sresLoan
    ?ssymbolicLeft ?sresBorrowLeft ?sresBorrowRightF ?sresLoanLeft ?sresLoanRightF
    ?sbox ?stuple ?sbot ?smutLoanDeadLeft ?sshrLoanLeft ?smutLoanRight ?sshrLoanRight
    ?sadt ?scons ?sconsAdt ?sadtStruct ?sadtStructAdt ?sfnPtr ?ssymbolicElim
    ?ssymbolicSubtype ?sifThenElse ?scovariant ?scontravariant ?sinvariant
    h hca hcb hwa hwb Α
  case refl | literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft
    | resBorrowLeft | resLoanRight | resBorrowRight | shrLoanSubsumed | box | tuple | bot
    | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame | shrLoanRight | adt
    | cons | consAdt | adtStruct | adtStructAdt | fnPtr | covariant | contravariant
    | invariant => intros; trivial
  case srefl =>
    intros; rename_i he _ _ _ _ _
    exact .refl he
  case sliteralValue =>
    intros; rename_i he₀ he₁ _ _ _ _ _
    exact .literalValue he₀ he₁
  case smutBorrow =>
    intros; rename_i he₀ he₁ hl _ _ hw ihp ihc hca hcb hwa hwb Α
    subst he₀ he₁
    obtain ⟨hcap, hcac⟩ := hca.inv
    obtain ⟨hcbp, hcbc⟩ := hcb.inv
    simp only [Value.WellFormed.mutBorrow_iff] at hwa hwb
    exact .mutBorrow rfl rfl hl (ihp hcbp hcap hwb.2.1 hwa.2.1 ∅)
      (ihc hcac hcbc hwa.2.2.1 hwb.2.2.1 _) hw
  case sshrBorrow =>
    intros; rename_i he₀ he₁ hl h _ _ _ _ _ _
    exact .shrBorrow he₀ he₁ hl h
  case sbox =>
    intros; rename_i he₀ he₁ _ ih hca hcb hwa hwb Α
    subst he₀ he₁
    simp only [Value.WellFormed.box_iff] at hwa hwb
    exact .box rfl rfl (ih hca.inv hcb.inv hwa hwb Α)
  case stuple =>
    intros; rename_i he₀ he₁ hlen _ ih hca hcb hwa hwb Α
    subst he₀ he₁
    have hca' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hca.inv
    have hcb' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hcb.inv
    simp only [Value.WellFormed.tuple_iff] at hwa hwb
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
        (hwa _ (List.getElem_mem _)) (hwb _ (List.getElem_mem _)) Α)
  case sadt =>
    intros; rename_i he₀ he₁ hd hlenα hα hlenτ _ hcall hw' hw ih hca hcb _ _ _
    subst he₀ he₁
    have hca' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hca.inv
    have hcb' : ∀ τ' ∈ _, Value.Callable D Δ τ' := hcb.inv
    exact .adt rfl rfl hd hlenα hα hlenτ (fun j hj =>
      ih j hj (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _)) (hw j hj)
        (hw' j (hlenτ ▸ hj))) hcall hw' hw
  case scons =>
    intros; rename_i he₀ he₁ hlenτ hc hlenυ _ hw' ih hca hcb hwa hwb Α
    subst he₀ he₁
    have hca' : ∀ υ ∈ _, Value.Callable D Δ υ := hca.inv
    have hcb' : ∀ υ ∈ _, Value.Callable D Δ υ := hcb.inv
    obtain ⟨-, -, hwaυ⟩ := Value.WellFormed.cons_iff.mp hwa
    obtain ⟨-, -, hwbυ⟩ := Value.WellFormed.cons_iff.mp hwb
    exact .cons rfl rfl hlenτ hc hlenυ (fun k hk =>
      ih k hk (hca' _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
        (hwaυ _ (List.getElem_mem _)) (hwbυ _ (List.getElem_mem _)) Α) hw'
  case sconsAdt =>
    intro _ _ _ _ T_d n _ _ _ _ τf he₀ he₁ hd hα hlenτ hc hcall hw' hn hf hlenυ _ ih hca hcb
      hwa hwb Α
    subst he₀ he₁
    have hca' : ∀ υ ∈ _, Value.Callable D Δ υ := hca.inv
    have hcbf : ∀ τ ∈ τf, τ.Callable D Δ := hf ▸ Value.Callable.fieldTypes hD hd hcb hwb n
    have hwbf : ∀ τ ∈ τf, τ.WellFormed D Δ := by
      subst hf
      intro τ hτ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      exact TypeDecl.fieldTypes_wellFormed hD hd hwb k hk
    obtain ⟨-, -, hwaυ⟩ := Value.WellFormed.cons_iff.mp hwa
    exact .consAdt rfl rfl hd hα hlenτ hc hcall hw' hn hf hlenυ (fun k hk =>
      ih k hk (hca' _ (List.getElem_mem _)) (hcbf _ (List.getElem_mem _))
        (hwaυ _ (List.getElem_mem _)) (hwbf _ (List.getElem_mem _)) Α)
  case sadtStruct =>
    intro _ _ _ _ T_d _ _ _ _ τf he₀ he₁ hd hα hn1 hlenτ hc hf hlenυ _ hcall hw hw' ih hca hcb
      hwa hwb Α
    subst he₀ he₁
    have hcb' : ∀ υ ∈ _, Value.Callable D Δ υ := hcb.inv
    have hcaf : ∀ τ ∈ τf, τ.Callable D Δ := hf ▸ Value.Callable.fieldTypes hD hd hca hwa 0
    have hwaf : ∀ τ ∈ τf, τ.WellFormed D Δ := by
      subst hf
      intro τ hτ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      exact TypeDecl.fieldTypes_wellFormed hD hd hwa k hk
    obtain ⟨-, -, hwbυ⟩ := Value.WellFormed.cons_iff.mp hwb
    exact .adtStruct rfl rfl hd hα hn1 hlenτ hc hf hlenυ (fun k hk =>
      ih k hk (hcaf _ (List.getElem_mem _)) (hcb' _ (List.getElem_mem _))
        (hwaf _ (List.getElem_mem _)) (hwbυ _ (List.getElem_mem _)) Α) hcall hw hw'
  case sadtStructAdt =>
    intro _ _ _ _ T_d _ _ _ _ he₀ he₁ hd hn1 hα hα' hlenτ hc hcall' hw' _ hcall hw ih hca hcb
      hwa hwb Α
    subst he₀ he₁
    have hcaf := Value.Callable.fieldTypes hD hd hca hwa 0
    have hwaf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwa
    have hcbf := Value.Callable.fieldTypes hD hd hcb hwb 0
    have hwbf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwb
    exact .adtStructAdt rfl rfl hd hn1 hα hα' hlenτ hc hcall' hw' (fun k hk =>
      ih k hk (hcaf _ (List.getElem_mem _)) (hcbf _ (List.getElem_mem _)) (hwaf _ _)
        (hwbf _ _) Α) hcall hw
  case sfnPtr =>
    intro Γ _ _ _ _ C C' τs τs' τ τ' he₀ he₁ hcs hcs' hlen L ιf hsat _ _ hwN ihs ihr hca hcb hwa
      hwb Α
    subst he₀ he₁
    refine .fnPtr rfl rfl hcs hcs' hlen L ιf hsat (fun γ hγ βs hfr δ hδ k hk => ?_)
      (fun γ hγ βs hfr δ hδ => ?_) hwN
    · have hιlen := (hsat γ hγ βs hfr δ hδ).2.1
      have hcm₀ := hca.mapOpt (Γ.substDead γ)
      have hcm₁ := hcb.mapOpt (Γ.substDead γ)
      simp only [Value.mapOptLifetimes] at hcm₀ hcm₁
      obtain ⟨hc₀, -⟩ := hcm₀.fnPtr_open hιlen
      obtain ⟨hc₁, -⟩ := hcm₁.fnPtr_open hfr.1
      obtain ⟨hw₀, -⟩ := Value.fnPtr_mapOpt_open_WF hD (Γ.substDead γ) hwa hιlen
      obtain ⟨hw₁, -⟩ := Value.fnPtr_mapOpt_open_WF hD (Γ.substDead γ) hwb hfr.1
      have hk' : k < τs'.length := hlen ▸ hk
      have hc₀k := hc₀ k (by simpa using hk)
      have hc₁k := hc₁ k (by simpa using hk')
      simp only [List.getElem_map] at hc₀k hc₁k
      exact ihs γ hγ βs hfr δ hδ k hk hc₁k hc₀k (hw₁ _ (List.getElem_mem _))
        (hw₀ _ (List.getElem_mem _)) ∅
    · have hιlen := (hsat γ hγ βs hfr δ hδ).2.1
      have hcm₀ := hca.mapOpt (Γ.substDead γ)
      have hcm₁ := hcb.mapOpt (Γ.substDead γ)
      simp only [Value.mapOptLifetimes] at hcm₀ hcm₁
      obtain ⟨-, hc₀⟩ := hcm₀.fnPtr_open hιlen
      obtain ⟨-, hc₁⟩ := hcm₁.fnPtr_open hfr.1
      obtain ⟨-, hw₀⟩ := Value.fnPtr_mapOpt_open_WF hD (Γ.substDead γ) hwa hιlen
      obtain ⟨-, hw₁⟩ := Value.fnPtr_mapOpt_open_WF hD (Γ.substDead γ) hwb hfr.1
      exact ihr γ hγ βs hfr δ hδ hc₀ hc₁ hw₀ hw₁ ∅
  case smutLoan =>
    intros; rename_i he _ _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sshrLoan =>
    intros; rename_i he _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sresBorrow =>
    intros; rename_i he _ _ _ _ _ _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sresLoan =>
    intros; rename_i he _ _ _ _ _ _ _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case ssymbolicLeft =>
    intros; rename_i he _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sresBorrowLeft =>
    intros; rename_i he _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sresBorrowRightF =>
    intros; rename_i he _ _ _ hcb _ _ _
    subst he
    exact absurd hcb.head (by simp [Value.CSHead])
  case sresLoanLeft =>
    intros; rename_i he _ _ _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sresLoanRightF =>
    intros; rename_i he _ _ _ _ _ _ _ _ hcb _ _ _
    subst he
    exact absurd hcb.head (by simp [Value.CSHead])
  case sbot =>
    intros; rename_i _ he _ _ _ hcb _ _ _
    subst he
    exact absurd hcb.head (by simp [Value.CSHead])
  case smutLoanDeadLeft =>
    intros; rename_i he _ _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sshrLoanLeft =>
    intros; rename_i he _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case smutLoanRight =>
    intros; rename_i _ he _ _ _ hcb _ _ _
    subst he
    exact absurd hcb.head (by simp [Value.CSHead])
  case sshrLoanRight =>
    intros; rename_i _ he _ _ _ hcb _ _ _
    subst he
    exact absurd hcb.head (by simp [Value.CSHead])
  case ssymbolicElim =>
    intros; rename_i he _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case ssymbolicSubtype =>
    intros; rename_i he _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case sifThenElse =>
    intros; rename_i he _ _ _ _ _ hca _ _ _ _
    subst he
    exact absurd hca.head (by simp [Value.CSHead])
  case scovariant =>
    intros; rename_i ih hca hcb hwa hwb
    exact .covariant (ih hca hcb hwa hwb ∅)
  case scontravariant =>
    intros; rename_i ih hca hcb hwa hwb
    exact .contravariant (ih hcb hca hwb hwa ∅)
  case sinvariant =>
    intros; rename_i ih ih' hca hcb hwa hwb
    exact .invariant (ih hca hcb hwa hwb ∅) (ih' hcb hca hwb hwa ∅)

/-- `SharedDTF.toSubtypeDTFC`, variance-indexed. -/
theorem SharedVDTF.toSubtypeVDTFC {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {q : Variance} {a b : Value} (h : SharedVDTF D Δ Γ q a b)
    (hca : a.Callable D Δ) (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ)
    (hwb : b.WellFormed D Δ) : SubtypeVDTF D Δ Γ q a b := by
  cases h with
  | covariant h => exact .covariant (h.toSubtypeDTFC hD hca hcb hwa hwb ∅)
  | contravariant h => exact .contravariant (h.toSubtypeDTFC hD hcb hca hwb hwa ∅)
  | invariant h₁ h₂ =>
      exact .invariant (h₁.toSubtypeDTFC hD hca hcb hwa hwb ∅)
        (h₂.toSubtypeDTFC hD hcb hca hwb hwa ∅)

/-! ### Core subtyping along `replace_dead` -/

/-- **Core shared subtyping along `replace_dead`** (R4), between `callable`, well-formed
    types (`SharedSubtype.toSharedDTF`, `SharedDTF.replaceDead`, `SharedDTF.toShared`). -/
theorem SharedSubtype.replaceDeadC {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {a b : Value} {γ : Lifetime} (h : SharedSubtype D Δ Γ a b)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SharedSubtype D Δ (Γ.freshBelow γ) (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) :=
  ((SharedSubtype.toSharedDTF hD h hwa (hwb.closed _)).replaceDead hD hγ hca hcb hwa
    hwb).toShared

/-- **Core regular subtyping along `replace_dead`** (R4), between `callable`, well-formed
    types: through the shared form (`SharedSubtype.replaceDeadC`, deep), back to the
    regular one between `callable` types (`SharedDTF.toSubtypeDTFC`). -/
theorem Subtype.replaceDeadC {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {a b : Value} {γ : Lifetime} (h : Subtype D Δ Γ Α a b)
    (hγ : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) (hca : a.Callable D Δ)
    (hcb : b.Callable D Δ) (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) (Α' : LftSet) :
    Subtype D Δ (Γ.freshBelow γ) Α' (a.mapOptLifetimes (Γ.substDead γ))
      (b.mapOptLifetimes (Γ.substDead γ)) :=
  (SharedDTF.toSubtypeDTFC hD
    ((SharedSubtype.toSharedDTF hD (h.toShared) hwa (hwb.closed _)).replaceDead hD hγ
      hca hcb hwa hwb)
    (hca.mapOpt _) (hcb.mapOpt _) (hwa.mapOpt hD _) (hwb.mapOpt hD _) Α').toSubtype

/-- **The core transport along `replace_dead`** (`CoreRDStmt`) holds for every declaration
    context. -/
theorem CoreRDStmt.holds (D : DeclCtx) : CoreRDStmt D := by
  intro hD
  refine ⟨fun {Δ Γ q a b γ} h hγ hca hcb hwa hwb => ?_, fun {Δ Γ q a b γ} h hγ hca hcb hwa hwb => ?_⟩
  · obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
    cases h with
    | covariant h => exact .covariant (SharedSubtype.replaceDeadC (h := h) hD hγ hca hcb hwa hwb)
    | contravariant h =>
        exact .contravariant (SharedSubtype.replaceDeadC (h := h) hD (fresh_join hγΓ hγb hγa) hcb
            hca hwb hwa)
    | invariant h₁ h₂ =>
        exact .invariant (SharedSubtype.replaceDeadC (h := h₁) hD hγ hca hcb hwa hwb)
          (SharedSubtype.replaceDeadC (h := h₂) hD (fresh_join hγΓ hγb hγa) hcb hca hwb hwa)
  · obtain ⟨hγΓ, hγa, hγb⟩ := fresh_split hγ
    cases h with
    | covariant h => exact .covariant (Subtype.replaceDeadC (h := h) hD hγ hca hcb hwa hwb ∅)
    | contravariant h =>
        exact .contravariant (Subtype.replaceDeadC (h := h) hD (fresh_join hγΓ hγb hγa) hcb hca
            hwb hwa ∅)
    | invariant h₁ h₂ =>
        exact .invariant (Subtype.replaceDeadC (h := h₁) hD hγ hca hcb hwa hwb ∅)
          (Subtype.replaceDeadC (h := h₂) hD (fresh_join hγΓ hγb hγa) hcb hca hwb hwa ∅)

/-- Shared subtyping between `callable`, well-formed types is regular subtyping at any index:
    made deep trans-free (`SharedSubtype.toSharedDTF`), read as a deep regular derivation
    (`SharedDTF.toSubtypeDTFC`), flattened (`SubtypeDTF.toSubtype`). -/
theorem SharedRegCStmt.holds (D : DeclCtx) : SharedRegCStmt D := by
  intro hD Δ Γ a b h hca hcb hwa hwb Α
  exact (SharedDTF.toSubtypeDTFC hD (SharedSubtype.toSharedDTF hD h hwa (hwb.closed _)) hca hcb
    hwa hwb Α).toSubtype

/-- The global instance discharging `CoreRD` (`SharedSubtypeV.replaceDead`,
    `SubtypeV.replaceDead` and their dependents upstream). -/
instance CoreRD.inst (D : DeclCtx) : CoreRD D := ⟨CoreRDStmt.holds D, SharedRegCStmt.holds D⟩

end BorrowCheck.BC

end
