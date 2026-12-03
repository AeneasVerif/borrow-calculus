module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSeries
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

@[expose] public section

namespace BorrowCheck.LLBCA

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_adt_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Ty} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.adt T αs τs)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.adt T αs τs) := by
  exact ⟨h.mutLoan_adt_dead, BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_adt_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ τ : BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) τ) :
    BC.SharedSubtype D Δ Γ σ τ :=
  BC.SubtypeM.trans (.shrLoanRightOld rfl rfl (.refl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_mutBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ_p σ_c : BC.Ty} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α σ_p σ_c) (.adt T αs τs)) : False := by
  have he := h.toShape
  simp only [BC.Ty.shape, reduceCtorEq] at he

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_shrBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ : BC.Ty} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.shrBorrow α σ) (.adt T αs τs)) : False := by
  have he := h.toShape
  simp only [BC.Ty.shape, reduceCtorEq] at he

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_bot
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {σ : BC.Ty} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : BC.SharedSubtype D Δ Γ (.bot σ) (.adt T αs τs)) : False := by
  exact h.not_bot_adt

/-- The leaf of a match preparation: an ADT value or a set of variants whose actual
    constructor is `C_c` of `T` (proof-only). -/
def Value.ConsLeaf (T : String) (c : Nat) (v : Value) : Prop :=
  (∃ cons αs τs vs, v = .adt T c cons αs τs vs) ∨ (∃ τs vs V, v = .variants T c τs vs V)

/-- The access target `τ_p` of a match on `T` and the constructor view `τ_n` written there
    (proof-only): a folded ADT `T⟨αs⟩τs` with `T.C_c⟨τs⟩` at the declared field types,
    or a set of variants `T⟨τs⟩.W` with `T.C_c⟨τs⟩ W(c)`. -/
def _root_.BorrowCheck.BC.Ty.MatchTarget (T : String) (T_d : BC.TypeDecl) (c : Nat)
    (τ_p τ_n : BC.Ty) : Prop :=
  (∃ (αs : List (Option Lifetime)) (τs : List BC.Ty),
    τ_p = .adt T (αs.map BC.LftVar.ofOpt) τs ∧ τ_n = .cons T c τs (T_d.fieldTypes c αs τs)) ∨
  (∃ (τs : List BC.Ty) (W : List (Option (List BC.Ty))) (υs : List BC.Ty),
    τ_p = .variants T τs W ∧ BC.Variants.lookup W c = some υs ∧ τ_n = .cons T c τs υs)

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.adt_head {Γ : BC.LftCtx} {T : String}
    {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty} (h : BC.Ty.MatchTarget T T_d c τ_p τ_n) :
    sharedAdtHead Γ τ_p = true := by
  rcases h with ⟨αs, τs, rfl, -⟩ | ⟨τs, W, υs, rfl, -, -⟩
  · simp only [sharedAdtHead]
  · simp only [sharedAdtHead]

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.shape {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {τ_p τ_n : BC.Ty} (h : BC.Ty.MatchTarget T T_d c τ_p τ_n) :
    ∃ xs, τ_p.shape = .adt T xs := by
  rcases h with ⟨αs, τs, rfl, -⟩ | ⟨τs, W, υs, rfl, -, -⟩
  · exact ⟨τs.map BC.Ty.shape, by simp only [BC.Ty.shape]⟩
  · exact ⟨τs.map BC.Ty.shape, by simp only [BC.Ty.shape]⟩

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.mutLoan_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {τ_p τ_n : BC.Ty} {α : Option Lifetime} {σ : BC.Ty}
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) τ_p) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ τ_p := by
  have hh := sharedAdtHead_back h htgt.adt_head
  have ht : BC.LftDead Γ α ∧ sharedAdtHead Γ σ = true := by
    simpa only [sharedAdtHead, Bool.and_eq_true, decide_eq_true_eq, BC.LftVar.toFree?_monadLift]
      using hh
  exact ⟨ht.1, BC.SubtypeM.trans (.sharedMutLoanRightOld rfl rfl rfl (.refl)) h⟩

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.not_bot
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {τ_p τ_n σ : BC.Ty} (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : BC.SharedSubtype D Δ Γ (.bot σ) τ_p) : False := by
  have hh := sharedAdtHead_back h htgt.adt_head
  simp only [sharedAdtHead, Bool.false_eq_true] at hh

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.not_mutBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {τ_p τ_n : BC.Ty} {α : Option BC.LftVar} {σ_p σ_c : BC.Ty}
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α σ_p σ_c) τ_p) : False := by
  obtain ⟨xs, hx⟩ := htgt.shape
  have he := h.toShape
  rw [hx] at he
  simp only [BC.Ty.shape, reduceCtorEq] at he

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.not_shrBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {τ_p τ_n : BC.Ty} {α : Option BC.LftVar} {σ : BC.Ty}
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : BC.SharedSubtype D Δ Γ (.shrBorrow α σ) τ_p) : False := by
  obtain ⟨xs, hx⟩ := htgt.shape
  have he := h.toShape
  rw [hx] at he
  simp only [BC.Ty.shape, reduceCtorEq] at he

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.not_resBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {τ_p τ_n : BC.Ty} {α β : Option BC.LftVar} {p f : BC.Ty}
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : BC.SharedSubtype D Δ Γ (.resBorrow α p β f) τ_p) : False := by
  obtain ⟨xs, hx⟩ := htgt.shape
  have he := h.toShape
  rw [hx] at he
  simp only [BC.Ty.shape, reduceCtorEq] at he

theorem _root_.BorrowCheck.BC.Ty.MatchTarget.not_reservedRoot
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {τ_p τ_n : BC.Ty} {observe : Bool} {observer : Option Lifetime}
    {current : BC.Ty} (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : SharedReservedRoot D Δ Γ observe observer current τ_p) : False := by
  rcases htgt with ⟨αs, τs, rfl, -⟩ | ⟨τs, W, υs, rfl, -, -⟩
  · exact h
  · exact h

/-- A shared view at a set of variants of a constructor `C_c` (an ADT value or a set of
    variants) is a shared view at the constructor view `T.C_c⟨τs⟩ W(c)`. -/
theorem SharedSubtypeVT.leaf_variants_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {T : String} {c : Nat}
    {τs υs : List BC.Ty} {W : List (Option (List BC.Ty))} {v : Value}
    (h : SharedSubtypeVT D Δ Γ v (.variants T τs W)) (hleaf : v.ConsLeaf T c)
    (hlk : BC.Variants.lookup W c = some υs) :
    SharedSubtypeVT D Δ Γ v (.cons T c τs υs) := by
  rcases hleaf with ⟨cons, αs, τs₀, vs, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
  · cases h with
    | consVariants hv ht hT hlenτ hcompat hlenV hμ hlen hfields =>
        cases hv
        cases ht
        rw [hlk] at hμ
        cases hμ
        exact .cons rfl rfl hlenτ hcompat hlen hfields
    | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
    | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
    | activatedResBorrowSkip hv => cases hv
    | resLoanDeadRight ht => cases ht
    | resBorrowRight ht => cases ht
    | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | shrBorrow | deadShrBorrow
    | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
    | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
    | deadMutBorrowEnter | deadShrBorrowEnter | mutBorrowDeadRight | shrBorrowDeadRight
    | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | symbolicElim | symbolicSubtype
    | ifThenElseTrue | ifThenElseFalse | fnPtr
    | adt | variants | variantsAdt | variantsCons => simp_all only [reduceCtorEq]
  · cases h with
    | variants hv ht hT hlenτ hcompat hlenV hμ hlen hfields =>
        cases hv
        cases ht
        rw [hlk] at hμ
        cases hμ
        exact .variantsCons rfl rfl hlenτ hcompat hlen hfields
    | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
    | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
    | activatedResBorrowSkip hv => cases hv
    | resLoanDeadRight ht => cases ht
    | resBorrowRight ht => cases ht
    | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | shrBorrow | deadShrBorrow
    | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan
    | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan | box | botBot | botEnter
    | deadMutBorrowEnter | deadShrBorrowEnter | mutBorrowDeadRight | shrBorrowDeadRight
    | cons | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | symbolicElim | symbolicSubtype
    | ifThenElseTrue | ifThenElseFalse | fnPtr
    | adt | consVariants | variantsAdt | variantsCons => simp_all only [reduceCtorEq]

/-- A shared view of a match-preparation leaf at a match target is a shared view at the
    constructor view written there. -/
theorem SharedSubtypeVT.leaf_target
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {τ_p τ_n : BC.Ty} {v : Value}
    (h : SharedSubtypeVT D Δ Γ v τ_p) (hT : D.HasTypeDecl T T_d)
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n) (hleaf : v.ConsLeaf T c) :
    SharedSubtypeVT D Δ Γ v τ_n := by
  rcases htgt with ⟨αs, τs, rfl, rfl⟩ | ⟨τs, W, υs, rfl, hlk, rfl⟩
  · rcases hleaf with ⟨cons, αs₀, τs₀, vs, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
    · exact h.adt_constructor hT
    · exact h.variants_constructor hT
  · exact h.leaf_variants_cons hleaf hlk

/-- The ordinary-decreasing pass exposes an actual constructor without
    guessing field types or identifying shared views with actual conversion. -/
theorem Value.cyclicSnapshot_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} {vs : List Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (Value.adt T c cons αs τs vs).WellFormed D Δ Γ Α allow)
    (hb : (Value.adt T c cons αs τs vs).SnapshotBounds D Δ Γ Α bases)
    (hs : BC.SharedSubtype D Δ.toBC Γ
      (Value.adt T c cons αs τs vs).toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.adt T c cons αs τs vs).cyclicSnapshot bases true Α).toBC
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hw' := Value.cyclicSnapshot_wellFormed _ true hD hw.to_allowDead hb (fun _ => rfl)
  have hr := Value.cyclicSnapshot_repr _ true hD hw hb
  have hd := hr.toBC_sharedSubtype hD hw hw'
  have hfold := BC.SubtypeM.trans hd hs
  simp only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] at hfold ⊢
  exact BC.SharedSubtype.constructor_target hfold hD hT (by
    simpa only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] using (hw'.weak hD).toBCWF)

/-- `Value.cyclicSnapshot_constructor` for a set of variants: the hidden pass exposes it
    to its actual constructor. -/
theorem Value.cyclicSnapshot_constructor_variants
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (Value.variants T c τs vs V).WellFormed D Δ Γ Α allow)
    (hb : (Value.variants T c τs vs V).SnapshotBounds D Δ Γ Α bases)
    (hs : BC.SharedSubtype D Δ.toBC Γ
      (Value.variants T c τs vs V).toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.variants T c τs vs V).cyclicSnapshot bases true Α).toBC
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hw' := Value.cyclicSnapshot_wellFormed _ true hD hw.to_allowDead hb (fun _ => rfl)
  have hr := Value.cyclicSnapshot_repr _ true hD hw hb
  have hd := hr.toBC_sharedSubtype hD hw hw'
  have hfold := BC.SubtypeM.trans hd hs
  simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC] at hfold ⊢
  exact BC.SharedSubtype.constructor_target hfold hD hT (by
    simpa only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC] using (hw'.weak hD).toBCWF)

/-- `Value.cyclicSnapshot_constructor` for any match-preparation leaf. -/
theorem Value.cyclicSnapshot_constructor_leaf
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {αs' : List (Option Lifetime)}
    {τs' : List BC.Ty} {v : Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hleaf : v.ConsLeaf T c)
    (hw : v.WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  rcases hleaf with ⟨cons, αs, τs, vs, rfl⟩ | ⟨τs, vs, V, rfl⟩
  · exact Value.cyclicSnapshot_constructor hD hT hw hb hs
  · exact Value.cyclicSnapshot_constructor_variants hD hT hw hb hs

/-- `Value.cyclicSnapshot_constructor_leaf` for any match target. -/
theorem Value.cyclicSnapshot_constructor_target
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty} {v : Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n) (hleaf : v.ConsLeaf T c)
    (hw : v.WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ_p) :
    BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true Α).toBC τ_n := by
  rcases htgt with ⟨αs', τs', rfl, rfl⟩ | ⟨τs', W, υs, rfl, hlk, rfl⟩
  · exact Value.cyclicSnapshot_constructor_leaf hD hT hleaf hw hb hs
  have hw' := Value.cyclicSnapshot_wellFormed _ true hD hw.to_allowDead hb (fun _ => rfl)
  have hr := Value.cyclicSnapshot_repr _ true hD hw hb
  have hd := hr.toBC_sharedSubtype hD hw hw'
  have hfold := BC.SubtypeM.trans hd hs
  have hwF := (hw'.weak hD).toBCWF
  rcases hleaf with ⟨cons, αs, τs, vs, rfl⟩ | ⟨τs, vs, V, rfl⟩
  · simp only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] at hfold hwF ⊢
    exact BC.SharedSubtype.cons_variants_select hfold hD hwF hlk
  · simp only [Value.cyclicSnapshot, ↓reduceIte, Value.toBC] at hfold hwF ⊢
    exact BC.SharedSubtype.cons_variants_select hfold hD hwF hlk

/-- Source retained typing and the actual indexed future chain recover every
    selected future as a shared bound on the retained BC image. -/
theorem Env.WellFormed.cml_payload_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {π π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f τ_view : BC.Ty} {τs : List BC.Ty} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow)
    (hl : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (hm : τ_view ∈ τ_f :: τs) :
    BC.SharedSubtype D Δ.toBC Γ v.toBC τ_view := by
  obtain ⟨Α, hlw⟩ := hΩ.wellFormed_read hl
  obtain ⟨π_b', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v', hb', ht⟩ := hΩ.cmlToCmb hl
  have hπ := hΩ.cmbUnique hb hb'
  subst π_b'
  have heq := hb.det hb'
  cases heq
  exact BC.SubtypeM.trans
    (BC.Subtype.toSharedRec ht)
    ((hlw.2.2.1.mem_subtype hm).toSharedRec)

private theorem PlaceEval.snapshot_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval Γ Ω pre v P k out π) :
    ∀ {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty},
      out.ConsLeaf T c →
      P = [] →
      EnvRead Ω pre v → PathElem.cycle ∈ pre.projs →
      D.HasTypeDecl T T_d → BC.Ty.MatchTarget T T_d c τ_p τ_n →
      BC.SharedSubtype D Δ.toBC Γ v.toBC τ_p →
      ∃ (tables : List SnapTable) (w : Value),
        Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
        BC.SharedSubtype D Δ.toBC Γ w.toBC τ_n := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | ifThenElse hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst hv
      have hh' := sharedAdtHead_back hs htgt.adt_head
      simp only [Value.toBC] at hh'
      split at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
  | @enterReservedLoan pre endPath source child out res vis ℓ α₀ β₀ α β p f ts P k
      hv hcap hp ih =>
      intro T Td c τ_p τ_n ho hn hr hh hT htgt hs
      subst source
      obtain ⟨Α, hw⟩ := hΩ.wellFormed_of_envRead hr
      obtain ⟨β, rfl, hβ⟩ := LftLe.live_right_coe hw.2.1 β₀ rfl (hΩ.allLive_of_envRead hr).2.2.1
      cases res with
      | false =>
          cases vis with
          | false =>
              exact ((hw.2.2.2.2.2.2.2.2.1 rfl).not_live hβ).elim
          | true =>
              simp only [Value.toBC] at hs
              exact ((htgt.mutLoan_inv hs).1.not_live hβ).elim
      | true =>
          simp only [Value.toBC] at hs
          have hfalse : False :=
            htgt.not_reservedRoot (SharedReservedRoot.resLoan (fun hd => hd.not_live hβ) hs)
          exact hfalse.elim
  | enterDeadMutBorrow hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst hv
      simp only [Value.toBC] at hs
      exact (htgt.not_mutBorrow hs).elim
  | enterDeadShrBorrow hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst hv
      simp only [Value.toBC] at hs
      exact (htgt.not_shrBorrow hs).elim
  | enterActivatedResBorrow hv hp ih =>
      intro T Td c τ_p τ_n ho hn hr hh hT htgt hs
      subst hv
      simp only [Value.toBC] at hs
      exact (htgt.not_resBorrow hs).elim
  | cyclicResBorrow hv hP hcap hloan hp ih =>
      intro T Td c τ_p τ_n ho hn hr hh hT htgt hs
      rw [hn] at hP
      cases hP
  | @enterActivatedResLoan pre endPath source child out α β p current f P k hv hp ih =>
      intro T Td c τ_p τ_n ho hn hr hh hT htgt hs
      subst source
      have hwr := Env.wellFormed_read_at hΩ.bindingsWf hr hΩ.declsWf
      have hvr := hΩ.allLive_of_envRead hr
      simp only [Value.toBC] at hs
      cases β with
      | some β =>
          have hfalse : False := htgt.not_reservedRoot
            (SharedReservedRoot.resLoan (fun hd => hd.not_live (BC.LftValid_some.mp (hvr.2.1))) hs)
          exact hfalse.elim
      | none =>
          have hhead := BC.Ty.WellFormedL.resLoan_iff.mp hwr.2.1.toL
          have hchildType := hwr.2.2.2.toSharedRec
          have hchildView : BC.SharedSubtype D Δ.toBC Γ child.toBC τ_p :=
            BC.SubtypeM.trans hchildType (BC.SubtypeM.trans
              (.resLoanDeadRight rfl rfl (by decide) hwr.1 hhead.1
                (hhead.1.symm.trans hhead.2.1)) hs)
          have hchildRead := hr.append (.activatedResLoan rfl rfl (.base rfl rfl))
          have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
            List.mem_append_left _ hh
          obtain ⟨tables, w, ht, hwread, hobs⟩ := ih ho hn hchildRead hhchild hT htgt hchildView
          obtain ⟨href, hi, hbc⟩ := ht.refines hinv
          have hwf : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots tables) := by
            simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
          obtain ⟨bases, htable⟩ := hwf.toWellFormed.snapshot_table hwf.allLive
          obtain ⟨f₁, u, hroot⟩ := hr.cyclicSnapshots_activatedResLoan tables
          have hu := (hroot.append (Read.activatedResLoan rfl rfl (.base rfl rfl))).det hwread
          subst hu
          have hpost := Env.wellFormed_read_at hwf.bindingsWf hwread hwf.declsWf
          have hbounds := hwf.toWellFormed.snapshot_bounds_read htable hwread
            (hwf.allLive_of_envRead hwread) hwf.allLive
          have hidx : (Ω.cyclicSnapshots tables).alphaAt Γ (pre ++ [PathElem.loan]) =
              (Ω.cyclicSnapshots tables).alphaAt Γ pre := by
            rw [Env.alphaAt_append hroot]
            rfl
          rw [hidx] at hpost hbounds
          have hnew := Value.cyclicSnapshot_wellFormed u true hΩ.declsWf
            (hpost.to_allowDead hΩ.declsWf)
            hbounds (fun _ => rfl)
          have hrepr := Value.cyclicSnapshot_repr u true hΩ.declsWf hpost hbounds
          have hdec := hrepr.toBC_sharedSubtype hΩ.declsWf hpost hnew
          have hobs' := BC.SubtypeM.trans hdec hobs
          obtain ⟨r, hrr, hstar⟩ := hroot.cyclicSnapshot bases
          rw [hroot.snapshotPathMode_of_cycle hh, htable.ctx, htable.decls] at hstar
          simp only [Value.cyclicSnapshot, Option.isNone, Bool.true_and, ↓reduceIte] at hstar
          obtain ⟨f', rfl, hf'⟩ := Value.RealizedStar.inv_activatedResLoan hstar
          have ht' := ht.snoc htable
          obtain ⟨href', hi', hbc'⟩ := ht'.refines hinv
          have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots (tables ++ [bases])) := by
            simpa only [Env.consAnonList_nil] using hi'.core.wellFormedAndLive
          rw [← Env.cyclicSnapshots_snoc] at hrr
          have hnewRoot := Env.wellFormed_read_at hwf'.bindingsWf hrr hwf'.declsWf
          refine ⟨tables ++ [bases], _, ht', hrr, ?_⟩
          have hnewHead := BC.Ty.WellFormedL.resLoan_iff.mp hnewRoot.2.1.toL
          simp only [Value.toBC]
          apply BC.SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl hnewRoot.1 hnewHead.1
            (hnewHead.1.symm.trans hnewHead.2.1))
          apply BC.SubtypeM.mutLoanDeadLeftOld rfl rfl (by decide) (.emptyDead rfl)
          have hxW := (hnew.weak hΩ.declsWf).toBCWF
          exact BC.SubtypeM.trans
            ((hf' _ hΩ.declsWf ((htable.erase _ _ _).wellFormed hΩ.declsWf hxW)).2 _)
            (BC.SubtypeM.trans ((htable.erase _ _ _).shared hΩ.declsWf hxW Γ) hobs')
  | base hP hout =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst_vars
      obtain ⟨bases, htable⟩ := hΩ.toWellFormed.snapshot_table hΩ.allLive
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hr hΩ.declsWf
      have hb := hΩ.toWellFormed.snapshot_bounds_read htable hr (hΩ.allLive_of_envRead hr)
        hΩ.allLive
      have hsnap := Value.cyclicSnapshot_constructor_target hΩ.declsWf hT htgt ho hw hb hs
      have hsw := Value.cyclicSnapshot_wellFormed _ true hΩ.declsWf (hw.to_allowDead hΩ.declsWf) hb
        (fun _ => rfl)
      obtain ⟨r, hrr, hstar⟩ := hr.cyclicSnapshot bases
      rw [hr.snapshotPathMode_of_cycle hh, htable.ctx, htable.decls] at hstar
      exact ⟨[bases], r, .cons rfl htable (.nil rfl), hrr,
        BC.SubtypeM.trans (Value.RealizedStar.toBC_shared hstar _ hΩ.declsWf
          (hsw.weak hΩ.declsWf).toBCWF _) hsnap⟩
  | derefBox hv hP hp ih
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih
  | fieldTuple hv hget hP hp ih
  | fieldAdt hv hget hP hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      rw [hn] at hP
      cases hP
  | fieldVariants hv hget hP hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      rw [hn] at hP
      cases hP
  | derefShrBorrow hv hloan hk hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      cases hn
  | enterVirtualBottom hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst hv
      simp only [Value.toBC] at hs
      exact (htgt.not_bot hs).elim
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst hv
      simp only [Value.toBC] at hs
      have hd := (htgt.mutLoan_inv (α := some _) hs).1
      exact (hd.not_live (hΩ.allLive_of_envRead hr).2.1).elim
  | @enterSharedLoan pre endPath source child out vis ℓ α P k hv hk hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst source
      have hrchild := hr.append (Read.shrLoan rfl rfl (.base rfl rfl))
      have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
        List.mem_append_left _ hh
      cases vis with
      | false =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hrchild hhchild hT htgt hs
          obtain ⟨vis', c', hroot, hvis⟩ := hr.cyclicSnapshots_shrLoan tables
          have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
          subst hc
          obtain rfl : vis' = false := hvis.elim id id
          refine ⟨tables, _, ht, hroot, ?_⟩
          simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hobs
      | true =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hrchild hhchild hT htgt hs.shrLoan_adt_inv
          obtain ⟨vis', c', hroot, hvis⟩ := hr.cyclicSnapshots_shrLoan tables
          have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
          subst hc
          refine ⟨tables, _, ht, hroot, ?_⟩
          cases vis' with
          | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hobs
          | true =>
              simp only [Value.toBC]
              exact .sharedShrLoanLeftOld rfl rfl rfl hobs
  | @enterFakeMutLoan pre endPath source child out α P k hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst source
      simp only [Value.toBC] at hs
      obtain ⟨hd, hsinner⟩ := (htgt.mutLoan_inv hs)
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (List.mem_append_left _ hh) hT htgt hsinner
      obtain ⟨c', hroot⟩ := hr.cyclicSnapshots_fakeMutLoan tables
      have hc := (hroot.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      refine ⟨tables, _, ht, hroot, ?_⟩
      simp only [Value.toBC]
      exact .mutLoanDeadLeftOld rfl rfl (by decide) hd hobs
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ_f τs
      P k hv hborrow hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hh hT htgt hs
      subst source
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hΩ.bindingsWf hchild hΩ.declsWf
      have hlatest := hΩ.toWellFormed.cml_payload_view hr hborrow
        (latestFuture_mem τ_f τs)
      have hfuture : BC.SharedSubtype D Δ.toBC Γ (latestFuture τ_f τs) τ_p := by
        cases vis with
        | false =>
            simpa only [Value.toBC] using hs
        | true =>
            simp only [Value.toBC] at hs
            exact (htgt.mutLoan_inv hs).2
      have hsource := BC.SubtypeM.trans hlatest hfuture
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hchild
        (List.mem_append_right _ (by simp)) hT htgt hsource
      obtain ⟨href, hi, hbc⟩ := ht.refines hinv
      have hwf : Env.WellFormed D Δ Γ (Ω.cyclicSnapshots tables) := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.toWellFormed
      obtain ⟨bases, htable⟩ := hwf.snapshot_table
        (by simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.allLive)
      have hborrowk := hborrow.cyclicSnapshots_cmb tables
      have hentry := htable hborrowk
      have hc := (hborrowk.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))).det hw
      obtain ⟨σ, σs, hrootk⟩ := hr.cyclicSnapshots_cml tables
      have hview := (htable.cml hrootk).1
      obtain ⟨xs, hroot, hle⟩ := hrootk.cyclicSnapshot_cml_shared bases
      rw [htable.decls] at hle
      have hbw : (bases ℓ).WellFormed D Δ.toBC := by
        rw [hentry]
        exact ((Env.wellFormed_read_at hwf.bindingsWf hborrowk hΩ.declsWf).2.2.2.1.weak
          hΩ.declsWf).toBCWF
      have hlw := hview.wellFormed hΩ.declsWf hbw
      have hrw : (latestFuture (bases ℓ) (List.replicate σs.length (bases.lview ℓ))).WellFormed
          D Δ.toBC :=
        latestFuture_bcWellFormed hbw fun τ hτ => by
          obtain ⟨-, rfl⟩ := List.mem_replicate.mp hτ
          exact hlw
      have hbase : BC.SharedSubtype D Δ.toBC Γ (bases ℓ)
          τ_n := by
        rw [hentry, hc]
        exact hobs
      have hlatest : BC.SharedSubtype D Δ.toBC Γ
          (latestFuture (bases ℓ) (List.replicate σs.length (bases.lview ℓ) ++ xs))
          τ_n := by
        refine BC.SubtypeM.trans ((hle _ hΩ.declsWf hrw).2 _) ?_
        cases latestFuture_replicate_cases (bases ℓ) (bases.lview ℓ) σs.length with
        | inl he =>
            rw [he]
            exact hbase
        | inr he =>
            rw [he]
            exact BC.SubtypeM.trans (hview.shared hΩ.declsWf hbw Γ) hbase
      rw [← Env.cyclicSnapshots_snoc] at hroot
      refine ⟨tables ++ [bases], _, ht.snoc htable, hroot, ?_⟩
      cases vis with
      | false =>
          simpa only [Value.toBC] using hlatest
      | true =>
          simp only [Value.toBC]
          simp only [Value.toBC] at hs
          exact .mutLoanDeadLeftOld rfl rfl (by decide) (htgt.mutLoan_inv hs).1 hlatest

/-- A finite empty-projection observation through an arbitrary retained graph
    can be exposed by a finite sequence of actual source snapshots. Induction
    follows the given finite PlaceEval derivation, including each cyclic jump;
    no size of a Prop proof or assumed acyclicity measure is used. -/
theorem PlaceEval.snapshot_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty} {out : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval Γ Ω pre v [] k out π) (hleaf : out.ConsLeaf T c)
    (hr : EnvRead Ω pre v) (hh : PathElem.cycle ∈ pre.projs)
    (hT : D.HasTypeDecl T T_d) (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ_p) :
    ∃ (tables : List SnapTable) (w : Value),
      Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
      BC.SharedSubtype D Δ.toBC Γ w.toBC τ_n ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, w, ht, hw, hobs⟩ := hp.snapshot_constructor_aux hinv hleaf rfl hr hh hT htgt hs
  obtain ⟨href, hi, hbc⟩ := ht.refines hinv
  exact ⟨tables, w, ht, hw, hobs, href, hi, hbc⟩

end BorrowCheck.LLBCA

end
