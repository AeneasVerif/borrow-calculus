module

public import BorrowCheck.LLBCA.Proofs.Sim.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.CyclicCurrentCandidate
public import BorrowCheck.LLBCA.Proofs.Sim.FixedCurrentRefinement
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace BorrowCheck.LLBCA.CyclicSharedField

private def Γ : BC.LftCtx := ⟨{⟨"a"⟩}, ∅, ∅⟩
private def δ : BC.Value := .adt "T" [some ⟨"a"⟩] []
private def T_d : BC.TypeDecl :=
  { BC.TypeDecl.default with
    lifetimes := [⟨⟨"a"⟩, .invariant⟩]
    constructors := [⟨[.box δ, .shrBorrow (some ⟨"a"⟩) δ]⟩, ⟨[]⟩] }
private def D : BC.DeclCtx :=
  ⟨fun T => if T = "T" then some T_d else none, fun _ => none⟩
private def σ : BC.Value :=
  .cons "T" 0 [some ⟨"a"⟩] [] [.box δ, .shrBorrow (some ⟨"a"⟩) δ]
private def ρ : BC.Value := .cons "T" 1 [some ⟨"a"⟩] [] []
private def τ_f : BC.Value := .shrLoan (some ⟨"a"⟩) δ
private def θ₀ : BC.Value := .shrLoan (some ⟨"a"⟩) σ
private def inner (η : BC.Value) : Value :=
  .shrBorrow ⟨2⟩ [] ⟨"a"⟩ η (some ⟨"a"⟩) δ
private def loan (θ : BC.Value) : Value := .cyclicMutLoan true ⟨0⟩ none θ []
private def node (θ η : BC.Value) : Value :=
  .adt "T" (some 0) true [some ⟨"a"⟩] [] [.box (loan θ), inner η]
private def payload (θ η : BC.Value) : Value :=
  .shrLoan true ⟨1⟩ (some ⟨"a"⟩) (node θ η)
private def cycle : Value := .cyclicMutBorrow ⟨0⟩ none τ_f τ_f (payload θ₀ δ)
private def outerType : BC.Value :=
  .cons "T" 0 [some ⟨"a"⟩] [] [.box σ, .shrBorrow (some ⟨"a"⟩) δ]
private def outer : Value :=
  .shrBorrow ⟨1⟩ [] ⟨"a"⟩ outerType (some ⟨"a"⟩) outerType
private def leaf : Value := .adt "T" (some 1) false [some ⟨"a"⟩] [] []
private def Ω : Env :=
  ⟨[.binding ⟨.named "cycle", .tuple []⟩ cycle,
    .binding ⟨.named "borrow", .tuple []⟩ outer,
    .binding ⟨.named "leaf", .tuple []⟩ (.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf)]⟩
private def targetField : BC.Value :=
  .cons "T" 0 [some ⟨"a"⟩] [] [.box δ, .shrBorrow (some ⟨"a"⟩) ρ]
private def targetType : BC.Value :=
  .cons "T" 0 [some ⟨"a"⟩] [] [.box targetField, .shrBorrow (some ⟨"a"⟩) δ]

private theorem has_decl : D.HasTypeDecl "T" T_d := by
  simp [BC.DeclCtx.HasTypeDecl, D]

private theorem fields_zero : T_d.fieldTypes 0 [some ⟨"a"⟩] [] =
    [.box δ, .shrBorrow (some ⟨"a"⟩) δ] := by
  simp [T_d, δ, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.substDecl,
    BC.TypeDecl.default, BC.TypeDecl.lftArg]

private theorem fields_one : T_d.fieldTypes 1 [some ⟨"a"⟩] [] = [] := by
  simp [T_d, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor]

private theorem δ_wf (Δ : BC.TyVarCtx) : δ.WellFormed D Δ := by
  simp [δ, BC.Value.WellFormed, BC.DeclCtx.HasTypeDecl, D, T_d, BC.TypeDecl.default]

private theorem δ_variance (shared : Bool) :
    BC.WfVariance D shared .covariant T_d δ := by
  refine .adt rfl has_decl rfl ?_ rfl ?_
  · intro i hi
    have hi₀ : i = 0 := by simp at hi; omega
    subst i
    exact ⟨0, by decide, rfl, by change True; trivial⟩
  · intro i hi
    cases hi

private theorem decls_wf : D.WellFormed := by
  constructor
  · intro T Td hT
    have heq : T = "T" ∧ Td = T_d := by
      change (if T = "T" then some T_d else none) = some Td at hT
      split at hT
      · exact ⟨by assumption, (Option.some.inj hT).symm⟩
      · cases hT
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [BC.TypeDecl.Consistent, T_d, BC.TypeDecl.default, δ,
        BC.TypeDecl.boundLifetimes, BC.Value.allLifetimes, BC.Value.typeVars,
        BC.Value.noEmptyLifetime]
    · simp [BC.TypeDecl.WellFormedCtors, T_d, BC.TypeDecl.default]
      intro i hi
      have hiCases : i = 0 ∨ i = 1 := by omega
      rcases hiCases with rfl | rfl
      · simpa only [List.getElem_cons_zero, BC.Value.WellFormed] using δ_wf _
      · simpa only [List.getElem_cons_succ, List.getElem_cons_zero,
          BC.Value.WellFormed] using δ_wf _
    · simp [BC.TypeDecl.WfVarianceCond, T_d, BC.TypeDecl.default]
      exact ⟨.box rfl (δ_variance false),
        .shrBorrow (i := 0) (by decide) rfl rfl (by change True; trivial)
          (δ_variance true)⟩
    · simp [BC.TypeDecl.WfMoveable, T_d, BC.TypeDecl.default]
    · simp [BC.TypeDecl.WfForgettable, T_d, BC.TypeDecl.default]
    · simp [BC.TypeDecl.WfLftConstraints, T_d, BC.TypeDecl.default, δ,
        BC.WfEndable, BC.WfEndablesSel, BC.DeclCtx.HasTypeDecl, D]
  · intro f fd hf
    cases hf

private theorem context_order {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    α = some ⟨"a"⟩ → β = some ⟨"a"⟩ := by
  apply BC.LftLe.rec (t := h)
    (motive_1 := fun α β _ => α = some ⟨"a"⟩ → β = some ⟨"a"⟩)
    (motive_2 := fun α _ => α ≠ some ⟨"a"⟩)
  case refl =>
    intro α β heq hα
    exact heq.symm.trans hα
  case assum =>
    intro α β hmem
    cases hmem
  case trans =>
    intro α β γ hab hbc ihab ihbc hα
    exact ihbc (ihab hα)
  case deadLe =>
    intro α β hd ih hα
    exact (ih hα).elim
  case mem =>
    intro α hnot heq
    cases heq
    exact hnot (by simp [BC.LftLive, Γ])
  case empty =>
    intro heq
    cases heq
  case leDead =>
    intro α β hd hle ihd ihle hβ
    exact ihd (ihle hβ)

private theorem a_not_dead : ¬ BC.LftDead Γ (some ⟨"a"⟩) := by
  intro hd
  have hfalse := context_order (β := none) (BC.LftLe.deadLe hd) rfl
  cases hfalse

private theorem adt_not_selected {Γ' : BC.LftCtx}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ' δ ρ) : False := by
  cases h with
  | adtStruct hv ht hdecl hone hh hf hlen hs => cases ht
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
    | mutLoanRight | shrLoanRight | adt | cons | consAdt =>
      simp_all only [δ, ρ, reduceCtorEq]

private theorem borrow_not_selected
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
      (.shrBorrow (some ⟨"a"⟩) δ) (.shrBorrow (some ⟨"a"⟩) ρ)) : False := by
  cases h with
  | refl heq => cases heq
  | shrBorrow hv ht hge hs =>
      cases hv
      cases ht
      exact adt_not_selected hs
  | shrBorrowDeadRight ht hd hc =>
      cases ht
      exact a_not_dead hd
  | mutBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
    | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [δ, ρ, reduceCtorEq]

private def nodeImage (θ : BC.Value) : BC.Value :=
  .cons "T" 0 [some ⟨"a"⟩] []
    [.box (.mutLoan none θ), .shrBorrow (some ⟨"a"⟩) δ]

private theorem image_not_selected {θ : BC.Value}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (nodeImage θ) targetField) :
    False := by
  cases h with
  | refl heq => cases heq
  | cons hv ht hh hlen hs =>
      cases hv
      cases ht
      exact borrow_not_selected (hs 1 (by simp))
  | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft | shrLoanLeft
    | mutLoanRight | shrLoanRight | adt | consAdt | adtStruct =>
      simp_all only [nodeImage, targetField, reduceCtorEq]

private theorem loanImage_not_selected {θ : BC.Value}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
      (.shrLoan (some ⟨"a"⟩) (nodeImage θ)) targetField) : False := by
  cases h with
  | shrLoanLeft hv ht hs =>
      cases hv
      subst ht
      exact image_not_selected hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | mutLoanDeadLeft
    | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [targetField, reduceCtorEq]

private theorem wrappedImage_not_selected {θ : BC.Value} {β : Option Lifetime}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ
      (.mutLoan β (.shrLoan (some ⟨"a"⟩) (nodeImage θ))) targetField) : False := by
  cases h with
  | mutLoanDeadLeft hv ht hd hs =>
      cases hv
      subst ht
      exact loanImage_not_selected hs
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple | box | bot
    | mutBorrowDeadRight | shrBorrowDeadRight | shrLoanLeft
    | mutLoanRight | shrLoanRight | adt | cons | consAdt | adtStruct =>
      simp_all only [targetField, reduceCtorEq]

private theorem payload_image (θ η : BC.Value) :
    (payload θ η).toBC = .shrLoan (some ⟨"a"⟩) (nodeImage θ) := by
  simp [payload, node, inner, loan, nodeImage, Value.toBC, latestFuture]

/-- No replacement base can both type this retained payload and supply the
    selected shared field view while the retained SB current stays folded.
    This is a local obstruction, not yet an environment/refinement claim. -/
private theorem retained_shared_field_obstruction {θ η : BC.Value}
    (hwf : (payload θ η).WellFormed D TyVarCtx.empty Γ ∅ true)
    (ht : HasType D TyVarCtx.empty Γ ∅ (payload θ η) θ)
    (hs : SharedSubtypeVT D TyVarCtx.empty Γ (loan θ) targetField) : False := by
  obtain ⟨τ, hto, ht⟩ := ht
  have hτ := hto.toBC_eq
  subst τ
  have hw := hwf.toBC
  have hshared := ht.toShared decls_wf hw
  cases hs with
  | cyclicMutLoan hv hmem hview =>
      cases hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hbad := BC.SharedSubtype.trans decls_wf
        (BC.Value.WellFormed.mutLoan_iff.mpr hw)
        (BC.SharedSubtype.mutLoan rfl rfl (.refl rfl) hshared) hview
      rw [payload_image] at hbad
      exact wrappedImage_not_selected hbad
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
    | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
    | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons
    | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [loan, targetField, reduceCtorEq]

private theorem context_wf : LftCtxWellFormed Γ := by
  refine ⟨Set.empty_subset _, ?_⟩
  intro α β hα hle
  have hα' : α = ⟨"a"⟩ := hα
  exact Option.some.inj (context_order hle (congrArg some hα'))

private theorem constructor_folds (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α σ δ :=
  .consAdt rfl rfl has_decl (.refl rfl) (by decide) fields_zero rfl
    (fun i hi => .refl rfl)

private theorem σ_wf : σ.WellFormed D TyVarCtx.empty.toBC :=
  ((constructor_folds ∅).wellFormed_iff decls_wf).mpr (δ_wf _)

private theorem θ₀_wf : θ₀.WellFormed D TyVarCtx.empty.toBC := by
  simpa only [θ₀, BC.Value.WellFormed] using σ_wf

private theorem τ_f_wf : τ_f.WellFormed D TyVarCtx.empty.toBC := by
  simpa only [τ_f, BC.Value.WellFormed] using δ_wf TyVarCtx.empty.toBC

private theorem loan_wf (Α : BC.LftSet) (allow : Bool) :
    (loan θ₀).WellFormed D TyVarCtx.empty Γ Α allow :=
  ⟨by simp, trivial, θ₀_wf, by simp⟩

private theorem inner_wf (Α : BC.LftSet) (allow : Bool) :
    (inner δ).WellFormed D TyVarCtx.empty Γ Α allow :=
  ⟨.refl rfl, .refl rfl, δ_wf _, δ_wf _⟩

private theorem loan_subtype :
    BC.Subtype D TyVarCtx.empty.toBC Γ {some ⟨"a"⟩} (.mutLoan none θ₀) δ :=
  .mutLoanDeadLeft rfl rfl .empty
    (.shrLoanSubsumed (α := some ⟨"a"⟩) rfl rfl
      (by simp) (.refl rfl) (constructor_folds _))

private theorem loan_typed :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (loan θ₀) δ :=
  ⟨.mutLoan none θ₀, .cyclicMutLoanVisible rfl (by simp [latestFuture]), loan_subtype⟩

private theorem node_wf :
    (node θ₀ δ).WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true := by
  refine ⟨⟨T_d, has_decl, rfl, rfl, 0, rfl, by decide, ?_⟩,
    ⟨loan_wf _ true, inner_wf _ true, trivial⟩, δ_wf _⟩
  intro τf hτf
  have heq : τf = [.box δ, .shrBorrow (some ⟨"a"⟩) δ] := hτf.symm.trans fields_zero
  subst τf
  rw [fields_zero]
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk hk'
    have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hkCases with rfl | rfl
    · exact ⟨.box (.mutLoan none θ₀),
        .box rfl (.cyclicMutLoanVisible rfl (by simp [latestFuture])) rfl,
        (BC.Subtype.box rfl rfl loan_subtype).toCompat_target decls_wf
          (by simpa only [BC.Value.WellFormed] using δ_wf TyVarCtx.empty.toBC)⟩
    · exact ⟨.shrBorrow (some ⟨"a"⟩) δ, .shrBorrow rfl rfl, .refl rfl⟩
  · intro hfalse
    cases hfalse

private theorem node_subtype :
    BC.Subtype D TyVarCtx.empty.toBC Γ {some ⟨"a"⟩} (nodeImage θ₀) σ := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hkCases with rfl | rfl
  · exact .box rfl rfl loan_subtype
  · exact .refl rfl

private theorem payload_typed_base :
    HasType D TyVarCtx.empty Γ ∅ (payload θ₀ δ) θ₀ := by
  have hw : (payload θ₀ δ).WellFormed D TyVarCtx.empty Γ ∅ true :=
    ⟨by simp, node_wf⟩
  refine ⟨_, ToBC.total hw.consIndexed, ?_⟩
  rw [payload_image]
  exact .shrLoan rfl rfl (.refl rfl) node_subtype

private theorem payload_typed_current :
    HasType D TyVarCtx.empty Γ ∅ (payload θ₀ δ) τ_f := by
  have hw : (payload θ₀ δ).WellFormed D TyVarCtx.empty Γ ∅ true :=
    ⟨by simp, node_wf⟩
  refine ⟨_, ToBC.total hw.consIndexed, ?_⟩
  rw [payload_image]
  refine .shrLoan rfl rfl (.refl rfl) ?_
  exact node_subtype.trans (constructor_folds _)

private theorem cycle_wf : cycle.WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, .empty, payload_typed_current,
    ⟨by simp, node_wf⟩, τ_f_wf, τ_f_wf⟩

private theorem outer_subtype :
    BC.Subtype D TyVarCtx.empty.toBC Γ ∅ outerType σ := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hkCases with rfl | rfl
  · exact .box rfl rfl (constructor_folds _)
  · exact .refl rfl

private theorem outer_wf : outer.WellFormed D TyVarCtx.empty Γ ∅ false := by
  have hw := (outer_subtype.wellFormed_iff decls_wf).mpr σ_wf
  exact ⟨.refl rfl, .refl rfl, hw, hw⟩

private theorem leaf_wf (Α : BC.LftSet) :
    leaf.WellFormed D TyVarCtx.empty Γ Α false := by
  refine ⟨⟨T_d, has_decl, rfl, rfl, 1, rfl, by decide, ?_⟩, trivial, δ_wf _⟩
  intro τf hτf
  have heq := hτf.symm.trans fields_one
  subst τf
  rw [fields_one]
  simp

private theorem node_shared : SharedSubtypeVT D TyVarCtx.empty Γ (node θ₀ δ) outerType := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hkCases with rfl | rfl
  · exact .box rfl rfl (.cyclicMutLoan rfl (by simp [θ₀])
      (.mutLoanDeadLeft rfl rfl .empty
        (.shrLoanLeft (α := some ⟨"a"⟩) rfl rfl (.refl rfl))))
  · exact .shrBorrow rfl rfl (.refl rfl) (.refl rfl)

private theorem read_unary {source child out : Value} {e₀ : PathElem} {P : PathElems}
    (hc : ∀ e c, source.childAt e = some c → e = e₀ ∧ c = child)
    (hr : Read source P out) :
    (P = [] ∧ out = source) ∨ ∃ Q, P = e₀ :: Q ∧ Read child Q out := by
  cases P with
  | nil => exact .inl ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hc e c hchild
      exact .inr ⟨P, rfl, hr⟩

private theorem read_leaf {source out : Value} {P : PathElems}
    (hc : ∀ e, source.childAt e = none) (hr : Read source P out) :
    P = [] ∧ out = source := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
      rw [hc] at hchild
      cases hchild

private theorem read_loan {θ : BC.Value} {P : PathElems} {w : Value}
    (h : Read (loan θ) P w) : P = [] ∧ w = loan θ := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem read_inner {η : BC.Value} {P : PathElems} {w : Value}
    (h : Read (inner η) P w) : P = [] ∧ w = inner η := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem read_box {θ : BC.Value} {P : PathElems} {w : Value}
    (h : Read (.box (loan θ)) P w) :
    (P = [] ∧ w = .box (loan θ)) ∨ (P = [.deref] ∧ w = loan θ) := by
  have hc : ∀ e c, (Value.box (loan θ)).childAt e = some c →
      e = .deref ∧ c = loan θ := by
    intro e c hc
    cases e with
    | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | loan | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · obtain ⟨rfl, rfl⟩ := read_loan hr
    exact .inr ⟨rfl, rfl⟩

private theorem read_node {θ η : BC.Value} {P : PathElems} {w : Value}
    (h : Read (node θ η) P w) :
    (P = [] ∧ w = node θ η) ∨
    (P = [.field 0] ∧ w = .box (loan θ)) ∨
    (P = [.field 0, .deref] ∧ w = loan θ) ∨
    (P = [.field 1] ∧ w = inner η) := by
  cases P with
  | nil => exact .inl ⟨rfl, h.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨v, hc, hr⟩ := Read.cons_iff.mp h
      cases e with
      | field i =>
          cases i with
          | zero =>
              have heq : some (.box (loan θ)) = some v := hc
              cases Option.some.inj heq
              rcases read_box hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact .inr (.inl ⟨rfl, rfl⟩)
              · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
          | succ i =>
              cases i with
              | zero =>
                  have heq : some (inner η) = some v := hc
                  cases Option.some.inj heq
                  obtain ⟨rfl, rfl⟩ := read_inner hr
                  exact .inr (.inr (.inr ⟨rfl, rfl⟩))
              | succ i => cases hc
      | var | deref | loan | cycle | bot => cases hc

private theorem read_payload {θ η : BC.Value} {P : PathElems} {w : Value}
    (h : Read (payload θ η) P w) :
    (P = [] ∧ w = payload θ η) ∨
    (P = [.loan] ∧ w = node θ η) ∨
    (P = [.loan, .field 0] ∧ w = .box (loan θ)) ∨
    (P = [.loan, .field 0, .deref] ∧ w = loan θ) ∨
    (P = [.loan, .field 1] ∧ w = inner η) := by
  have hc : ∀ e c, (payload θ η).childAt e = some c →
      e = .loan ∧ c = node θ η := by
    intro e c hc
    cases e with
    | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases read_node hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))

private theorem envRead_cases {π : Path} {w : Value} (h : EnvRead Ω π w) :
    (π = ⟨0, []⟩ ∧ w = cycle) ∨
    (π = ⟨0, [.cycle]⟩ ∧ w = payload θ₀ δ) ∨
    (π = ⟨0, [.cycle, .loan]⟩ ∧ w = node θ₀ δ) ∨
    (π = ⟨0, [.cycle, .loan, .field 0]⟩ ∧ w = .box (loan θ₀)) ∨
    (π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = loan θ₀) ∨
    (π = ⟨0, [.cycle, .loan, .field 1]⟩ ∧ w = inner δ) ∨
    (π = ⟨1, []⟩ ∧ w = outer) ∨
    (π = ⟨2, []⟩ ∧ w = .shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) ∨
    (π = ⟨2, [.loan]⟩ ∧ w = leaf) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some cycle = _ := hlook
          cases Option.some.inj heq
          have hc : ∀ e c, cycle.childAt e = some c →
              e = .cycle ∧ c = payload θ₀ δ := by
            intro e c hc
            cases e with
            | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
            | var | deref | loan | bot | field => cases hc
          rcases read_unary hc hr with ⟨rfl, rfl⟩ | ⟨Q, rfl, hinner⟩
          · exact .inl ⟨rfl, rfl⟩
          · rcases read_payload hinner with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inr (.inl ⟨rfl, rfl⟩)
            · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
            · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
            · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      | succ i =>
          cases i with
          | zero =>
              have heq : some outer = _ := hlook
              cases Option.some.inj heq
              have hc : ∀ e, outer.childAt e = none := by
                intro e
                cases e with
                | var | deref | loan | cycle | bot | field => rfl
              obtain ⟨rfl, rfl⟩ := read_leaf hc hr
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
          | succ i =>
              cases i with
              | zero =>
                  have heq : some (Value.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) = _ := hlook
                  cases Option.some.inj heq
                  have hc : ∀ e c,
                      (Value.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf).childAt e = some c →
                      e = .loan ∧ c = leaf := by
                    intro e c hc
                    cases e with
                    | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
                    | var | deref | cycle | bot | field => cases hc
                  rcases read_unary hc hr with ⟨rfl, rfl⟩ | ⟨Q, rfl, hinner⟩
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
                  · have hl : ∀ e, leaf.childAt e = none := by
                      intro e
                      cases e with
                      | var | deref | loan | cycle | bot | field => rfl
                    obtain ⟨rfl, rfl⟩ := read_leaf hl hinner
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
              | succ i => simp [Ω, Env.lookup, Env.bindings] at hlook

private theorem read_cycle : EnvRead Ω ⟨0, []⟩ cycle := .base rfl (.base rfl rfl)
private theorem read_payload_env : EnvRead Ω ⟨0, [.cycle]⟩ (payload θ₀ δ) :=
  .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl))
private theorem read_loan_env :
    EnvRead Ω ⟨0, [.cycle, .loan, .field 0, .deref]⟩ (loan θ₀) :=
  .base rfl (.cyclicMutBorrow rfl rfl
    (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))))
private theorem read_leaf_loan :
    EnvRead Ω ⟨2, []⟩ (.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) :=
  .base rfl (.base rfl rfl)

private theorem loan_origin {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead Ω π w) (hid : w.loanId = some ℓ) :
    (ℓ = ⟨1⟩ ∧ π = ⟨0, [.cycle]⟩ ∧ w = payload θ₀ δ) ∨
    (ℓ = ⟨0⟩ ∧ π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = loan θ₀) ∨
    (ℓ = ⟨2⟩ ∧ π = ⟨2, []⟩ ∧ w = .shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) := by
  rcases envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid
  · cases hid; exact .inl ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · cases hid
  · cases hid
  · cases hid; exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · cases hid

private theorem borrow_origin {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead Ω π w) (hid : w.mutBorrowId = some ℓ) :
    ℓ = ⟨0⟩ ∧ π = ⟨0, []⟩ ∧ w = cycle := by
  rcases envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid; exact ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem invariant : Env.SimInvariant D TyVarCtx.empty Γ [] Ω := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := decls_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        lftWf := context_wf
        allLive := ?_ }
    · intro b hb
      simp [Ω, Env.bindings] at hb
      rcases hb with rfl | rfl | rfl
      · exact cycle_wf
      · exact outer_wf
      · exact ⟨by simp, leaf_wf _⟩
    · intro π vis ℓ α₀ α τ_f τs hr
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τ_p w hr
      obtain ⟨-, -, heq⟩ := borrow_origin hr rfl
      cases heq
    · intro π vis ℓ α τ_f τs hr
      rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
        exact ⟨_, _, _, _, _, read_cycle, payload_typed_base⟩
      · cases heq
    · intro π ℓ α τ_p τ_c w hr
      obtain ⟨-, -, heq⟩ := borrow_origin hr rfl
      cases heq
      exact ⟨_, _, _, _, _, read_loan_env, payload_typed_base⟩
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases loan_origin hr hid with ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases loan_origin hr' hid' with ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩
        · rfl
        · cases hbad
        · cases hbad
      · rcases loan_origin hr' hid' with ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩
        · cases hbad
        · rfl
        · cases hbad
      · rcases loan_origin hr' hid' with ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩
        · cases hbad
        · cases hbad
        · rfl
    · intro π π' ℓ w w' hr hr' hid hid'
      obtain ⟨rfl, rfl, rfl⟩ := borrow_origin hr hid
      obtain ⟨-, rfl, -⟩ := borrow_origin hr' hid'
      rfl
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        exact ⟨⟨2, []⟩, ⟨2, [.loan]⟩, true, some ⟨"a"⟩,
          leaf, leaf, read_leaf_loan, .refl rfl, .base rfl rfl,
          .adt rfl rfl has_decl (.refl rfl) rfl (by decide) fields_one rfl
            (by intro k hk; cases hk)⟩
      · cases heq
        exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
          node θ₀ δ, node θ₀ δ, read_payload_env, .refl rfl, .base rfl rfl, node_shared⟩
      · cases heq
      · cases heq
    · intro b hb
      simp [Ω, Env.bindings] at hb
      rcases hb with rfl | rfl | rfl
      · simp [cycle, payload, node, loan, inner, θ₀, τ_f, σ, δ,
          Value.AllValidLifetimes, Values.AllValidLifetimes,
          BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
          BC.LftLiveOpt, BC.LftLive, Γ]
      · simp [outer, outerType, σ, δ, Value.AllValidLifetimes,
          BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
          BC.LftLiveOpt, BC.LftLive, Γ]
      · simp [leaf, Value.AllValidLifetimes, Values.AllValidLifetimes,
          BC.LftLiveOpt, BC.LftLive, Γ]
  · intro b w hb hbad
    simp [Ω, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbad
    · cases hbad
    · cases hbad
  · simp [Ω, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    rcases loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, rfl, heq⟩ | ⟨-, -, heq⟩
    · cases heq
    · cases heq
      exact ⟨⟨0, []⟩, none, _, _, payload θ₀ δ, read_cycle, rfl,
        ⟨[.loan, .field 0, .deref], rfl⟩⟩
    · cases heq

private theorem acyclic : Ω.BorrowDepAcyclic := by
  have positive {i j : LoanId} {n : Nat} (h : DirectBorrowDep Ω i j n) : 0 < n := by
    cases h with
    | borrow hr hid hread hid' hn =>
        rw [hn]
        omega
    | loan hr hid hread hid' hn =>
        rcases envRead_cases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid
          rcases read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · cases hid'
          · cases hid'
          · cases hid'
          · rw [hn]; decide
          · cases hid'
        · cases hid
        · cases hid
        · cases hid
        · cases hid
        · cases hid
        · cases hid
        · cases hid
        · cases hid
  have allPositive {i j : LoanId} {n : Nat} (h : BorrowDep Ω i j n) : 0 < n := by
    induction h with
    | single h => exact positive h
    | trans heq h₀ h₁ ih₀ ih₁ =>
        rw [heq]
        omega
  intro i n h
  exact allPositive h

private def p : BC.Place := ⟨"borrow", [.deref, .field 0, .deref, .field 1, .deref]⟩

private theorem selected : Place Γ Ω p .immut leaf ⟨2, [.loan]⟩ :=
  .base (i := 1) rfl rfl
    (.derefShrBorrow rfl read_payload_env rfl (.inl rfl)
      (.fieldAdt rfl rfl rfl
        (.derefBox rfl rfl
          (.cyclicMutLoan rfl read_cycle
            (.enterSharedLoan rfl (by decide)
              (.fieldAdt rfl rfl rfl
                (.derefShrBorrow rfl read_leaf_loan rfl (.inl rfl) (.base rfl rfl))))))))

private theorem lookup_outer :
    Ω.toBC.lookup 1 = some (.shrBorrow (some ⟨"a"⟩) outerType) := by
  simp [Ω, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    BC.Env.lookup, outer, Value.toBC]

private theorem access :
    BC.EnvAccess Γ Ω.toBC p .immut δ
      ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩ :=
  .base (i := 1) (τ := .shrBorrow (some ⟨"a"⟩) outerType) (by decide) lookup_outer
    (.derefSharedBorrow rfl rfl rfl (.inl rfl)
      (.fieldCons rfl rfl rfl rfl
        (.derefBox rfl rfl rfl
          (.fieldCons rfl rfl rfl rfl
            (.derefSharedBorrow rfl rfl rfl (.inl rfl) (.base rfl rfl rfl)))))) rfl

private theorem branch_write :
    BC.EnvWrite Ω.toBC ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩ ρ
      (Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) targetType)) :=
  .base (τ := .shrBorrow (some ⟨"a"⟩) outerType) lookup_outer
    (.derefShrBorrow rfl rfl rfl
      (.fieldCons rfl rfl rfl rfl
        (.derefBox rfl rfl rfl
          (.fieldCons rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl)))))) rfl

private theorem payload_initial_family {θ η : BC.Value} {w : Value}
    (h : InitialViews D TyVarCtx.empty Γ (payload θ η) w) :
    ∃ η', w = payload θ η' := by
  obtain ⟨v, rfl, hv⟩ := h.invert
  obtain ⟨vs, rfl, hvs⟩ := hv.invert
  have hlist := hvs.forall₂
  cases hlist with
  | cons hbox htail =>
      cases htail with
      | cons hinner hnil =>
          cases hnil
          obtain ⟨child, rfl, hchild⟩ := hbox.invert
          have heq : child = loan θ := hchild.invert
          subst child
          obtain ⟨η', rfl, hbelow⟩ := hinner.invert
          exact ⟨η', rfl⟩

private theorem payload_cyclic_family {θ η : BC.Value} {w : Value}
    (h : FixedCurrentCyclicRepr D TyVarCtx.empty Γ (payload θ η) w) :
    ∃ θ', w = payload θ' η := by
  obtain ⟨v, rfl, hv⟩ := h.views.invert
  obtain ⟨q, vs, rfl, hq, hvs⟩ := hv.invert
  have hq' : q = true := by
    cases hq with
    | inl h => exact h
    | inr h => cases h.1
  subst q
  have hlist := hvs.forall₂
  cases hlist with
  | cons hbox htail =>
      cases htail with
      | cons hinner hnil =>
          cases hnil
          obtain ⟨child, rfl, hchild⟩ := hbox.invert
          obtain ⟨θ', history, rfl, hbelow, hhistory⟩ := hchild.invert
          cases hhistory
          obtain ⟨τ', rfl, hcurrent⟩ := hinner.invert
          have hsource : Read (payload θ η) [.loan, .field 1] (inner η) :=
            .shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.base rfl rfl))
          have hold := h.shared hsource
          have heq := hold.det
            (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.base rfl rfl)))
          cases heq
          exact ⟨θ', rfl⟩

private def StableCycle (v : Value) : Prop :=
  ∃ P α τ_p τ_c θ η, Read v P (.cyclicMutBorrow ⟨0⟩ α τ_p τ_c (payload θ η))

private structure StableBorrow (v : Value) : Prop where
  metadata : ∀ {Q : PathElems} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
    Read v Q (.shrBorrow ℓ P α₀ τ₀ α τ) → ℓ = ⟨1⟩ ∧ P = [] ∧ α₀ = ⟨"a"⟩
  noLoans : ∀ {Q : PathElems} {w : Value},
    Read v Q w → w.toMutOrCyclicLoan = none

private def RootChange (Λ : Finset LoanId) (v w : Value) : Prop :=
  Subtype D TyVarCtx.empty Γ ∅ Λ v w ∨
  InitialViews D TyVarCtx.empty Γ v w ∨ CurrentViews D Γ v w ∨
  FixedCurrentCyclicRepr D TyVarCtx.empty Γ v w

private theorem RootChange.cycle {Λ : Finset LoanId} {v w : Value}
    (h : RootChange Λ v w) (hs : StableCycle v) : StableCycle w := by
  obtain ⟨P, α, τ_p, τ_c, θ, η, hr⟩ := hs
  rcases h with h | h | h | h
  · obtain ⟨Q, β, σ_p, σ_c, hr', htrace⟩ := h.cyclicLinks.borrowTarget hr
    exact ⟨Q, β, σ_p, σ_c, θ, η, hr'⟩
  · obtain ⟨r, hr', hrel⟩ := h.read hr
    obtain ⟨s, rfl, hs⟩ := hrel.invert
    obtain ⟨η', rfl⟩ := payload_initial_family hs
    exact ⟨P, α, τ_p, τ_c, θ, η', hr'⟩
  · obtain ⟨r, hr', hrel⟩ := h.read hr
    have heq : r = .cyclicMutBorrow ⟨0⟩ α τ_p τ_c (payload θ η) := hrel.invert
    subst r
    exact ⟨P, α, τ_p, τ_c, θ, η, hr'⟩
  · obtain ⟨r, hr', hrel⟩ := h.read hr
    obtain ⟨s, rfl, hs⟩ := hrel.views.invert
    have hs' := hrel.subread (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      (.cyclicMutBorrow rfl rfl (.base rfl rfl)) hs
    obtain ⟨θ', rfl⟩ := payload_cyclic_family hs'
    exact ⟨P, α, τ_p, τ_c, θ', η, hr'⟩

private theorem initial_shared_origin {v : Value} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    (h : InitialViews D TyVarCtx.empty Γ v (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ∃ η, v = .shrBorrow ℓ P α₀ η α τ := by
  cases v with
  | shrBorrow k Q β₀ η β σ =>
      obtain ⟨heq, hs⟩ := h
      cases heq
      exact ⟨η, rfl⟩
  | deadMutBorrow β τ_p τ_c inner | deadShrBorrow β σ inner | bot inner σ =>
      cases inner with
      | none => cases h
      | some c => cases h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan
    | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
    | box | adt => cases h

private theorem RootChange.borrow {Λ : Finset LoanId} {v w : Value}
    (h : RootChange Λ v w) (hwf : v.WellFormed D TyVarCtx.empty Γ ∅ false)
    (hs : StableBorrow v) : StableBorrow w := by
  rcases h with h | h | h | h
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨Q₀, β, η, hr₀, hb, hα, hτ⟩ := h.sharedBorrowOrigin decls_wf hwf hr
      exact hs.metadata hr₀
    · intro Q r hr
      cases r with
      | mutLoan vis ℓ α₀ α τ_f τs =>
          obtain ⟨Q₀, vis₀, β, τs₀, hr₀, hrest⟩ := h.mutLoanOrigin decls_wf hwf hr
          have hfalse := hs.noLoans hr₀
          cases hfalse
      | cyclicMutLoan vis ℓ α τ_f τs =>
          obtain ⟨Q₀, vis₀, β, τs₀, hr₀, htrace⟩ := h.cyclicLinks.loanOrigin hr
          have hfalse := hs.noLoans hr₀
          cases hfalse
      | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow
        | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
        | box | adt | bot => rfl
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨r, hr₀, hrel⟩ := h.read_back hr
      obtain ⟨η, rfl⟩ := initial_shared_origin hrel
      exact hs.metadata hr₀
    · intro Q r hr
      obtain ⟨r₀, hr₀, hrel⟩ := h.read_back hr
      exact hrel.loanRecognizer.trans (hs.noLoans hr₀)
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨r, hr₀, hrel⟩ := h.symm.read hr
      obtain ⟨η, rfl, hc⟩ := hrel.invert
      exact hs.metadata hr₀
    · intro Q r hr
      obtain ⟨r₀, hr₀, hrel⟩ := h.symm.read hr
      exact hrel.loanRecognizer.symm.trans (hs.noLoans hr₀)
  · constructor
    · intro Q ℓ P α₀ τ₀ α τ hr
      obtain ⟨r, hr₀, hrel⟩ := h.views.read_back hr
      obtain ⟨τ', rfl, hcurrent⟩ := hrel.invert_back
      exact hs.metadata hr₀
    · intro Q r hr
      obtain ⟨r₀, hr₀, hrel⟩ := h.views.read_back hr
      exact hrel.loanRecognizer.trans (hs.noLoans hr₀)

private def StableEnv (Ω' : Env) : Prop :=
  ∃ v₀ v₁ v₂,
    Ω' = ⟨[.binding ⟨.named "cycle", .tuple []⟩ v₀,
      .binding ⟨.named "borrow", .tuple []⟩ v₁,
      .binding ⟨.named "leaf", .tuple []⟩ v₂]⟩ ∧
    StableCycle v₀ ∧ StableBorrow v₁

private theorem stable_initial : StableEnv Ω := by
  refine ⟨cycle, outer, _, rfl,
    ⟨[], none, τ_f, τ_f, θ₀, δ, .base rfl rfl⟩, ?_⟩
  have hc : ∀ e, outer.childAt e = none := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field => rfl
  constructor
  · intro Q ℓ P α₀ τ₀ α τ hr
    obtain ⟨rfl, heq⟩ := read_leaf hc hr
    cases heq
    exact ⟨rfl, rfl, rfl⟩
  · intro Q w hr
    obtain ⟨rfl, rfl⟩ := read_leaf hc hr
    rfl

private theorem stable_update {Ω₀ Ω₁ : Env} {i : Nat} {v w : Value}
    (hs : StableEnv Ω₀) (hwf : Env.WellFormed D TyVarCtx.empty Γ Ω₀)
    (hlook : Ω₀.lookup i = some v) (hout : Ω₁ = Ω₀.update i w)
    (h : RootChange Ω₀.loanSet v w) : StableEnv Ω₁ := by
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hlook
  have hvwf := hwf.bindingsWf (b, _) hb
  subst Ω₁
  obtain ⟨v₀, v₁, v₂, rfl, h₀, h₁⟩ := hs
  cases i with
  | zero =>
      have heq : some v₀ = some v := hlook
      cases Option.some.inj heq
      exact ⟨w, v₁, v₂, rfl, h.cycle h₀, h₁⟩
  | succ i =>
      cases i with
      | zero =>
          have heq : some v₁ = some v := hlook
          cases Option.some.inj heq
          exact ⟨v₀, w, v₂, rfl, h₀, h.borrow hvwf h₁⟩
      | succ i =>
          cases i with
          | zero => exact ⟨v₀, v₁, w, rfl, h₀, h₁⟩
          | succ i => cases hlook

private theorem stable_step {Ω₀ Ω₁ : Env}
    (h : FixedCurrentDirectRefine D TyVarCtx.empty Γ Ω₀ Ω₁)
    (hwf : Env.WellFormed D TyVarCtx.empty Γ Ω₀)
    (hs : StableEnv Ω₀) : StableEnv Ω₁ := by
  cases h with
  | earlier h =>
      cases h with
      | physical hlook hsub hc hw =>
          exact stable_update hs hwf hlook (hw.root_eq hlook) (.inl hsub)
      | initial hlook hr hsub hcurrent hw hc hroot =>
          exact stable_update hs hwf hlook (hroot.root_eq hlook)
            (.inr (.inl (InitialViews.of_write hr hsub hw)))
      | current hlook hspine hnonempty hinitial hsub hw hc hroot =>
          obtain ⟨b, old, hget, hnew⟩ := hc
          have hwritten := hnew.1.read_at hw.readback
          have hcomp := hsub.toCompat decls_wf hwritten.2.2.2
          exact stable_update hs hwf hlook (hroot.root_eq hlook)
            (.inr (.inr (.inl (CurrentViews.of_write hspine hcomp hw))))
  | cyclic hlook hrepr hc hpairs hroot =>
      exact stable_update hs hwf hlook (hroot.root_eq hlook) (.inr (.inr (.inr hrepr)))

private theorem stable_refine {Ω₀ Ω₁ : Env}
    (h : FixedCurrentRefine D TyVarCtx.empty Γ Ω₀ Ω₁)
    (hinv : Env.SimInvariant D TyVarCtx.empty Γ [] Ω₀)
    (hacyc : Ω₀.BorrowDepAcyclic) (hs : StableEnv Ω₀) : StableEnv Ω₁ := by
  induction h with
  | refl heq =>
      subst_vars
      exact hs
  | step hstep htail ih =>
      have hwf := hinv.core.wellFormedAndLive.toWellFormed
      rw [Env.consAnonList_nil] at hwf
      have hs' := stable_step hstep hwf hs
      obtain ⟨hinv', hacyc'⟩ := hstep.preserves hinv hacyc
      exact ih hinv' hacyc' hs'

private theorem target_root {v : Value}
    (hwf : v.WellFormed D TyVarCtx.empty Γ ∅ false)
    (hs : StableBorrow v) (hto : v.toBC = .shrBorrow (some ⟨"a"⟩) targetType) :
    ∃ η, v = .shrBorrow ⟨1⟩ [] ⟨"a"⟩ η (some ⟨"a"⟩) targetType := by
  have hconv := ToBC.total hwf.consIndexed
  rw [hto] at hconv
  rcases toBC_shrBorrow_inv hconv with ⟨ℓ, P, α₀, τ₀, rfl⟩ |
    ⟨inner, rfl⟩ | ⟨ℓ, α₀, α, τ_f, τs, rfl, ht⟩ |
    ⟨ℓ, α, τ_f, τs, rfl, ht⟩ | ⟨ℓ, α, inner, rfl, ht⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hs.metadata (.base rfl rfl)
    exact ⟨τ₀, rfl⟩
  · have hd : BC.LftDead Γ (some ⟨"a"⟩) := by
      cases inner with
      | none => exact hwf.1
      | some w => exact hwf.1
    exact (a_not_dead hd).elim
  · have hfalse := hs.noLoans (.base rfl rfl)
    cases hfalse
  · have hfalse := hs.noLoans (.base rfl rfl)
    cases hfalse
  · rcases hwf.1 rfl with ⟨hfalse, hd⟩ | ⟨γ, hmem, hle, hlive⟩
    · cases hfalse
    · cases hmem

private theorem node_empty_eval {Ω' : Env} {π π' : Path}
    {θ η : BC.Value} {k : Capa} {w : Value}
    (h : PlaceEval Γ Ω' π (node θ η) [] k w π') : w = node θ η := by
  cases h with
  | base hp hw => exact hw
  | derefBox | derefMutBorrow | derefMutBorrowDerefCapa
    | enterDeadMutBorrow | enterDeadShrBorrow | enterSharedLoan | enterVirtualMutLoan
    | enterFakeMutLoan | cyclicMutLoan | enterVirtualBottom | fieldTuple | fieldAdt =>
      simp_all [node]

private theorem box_view {θ : BC.Value}
    (h : SharedSubtypeVT D TyVarCtx.empty Γ (.box (loan θ)) (.box targetField)) :
    SharedSubtypeVT D TyVarCtx.empty Γ (loan θ) targetField := by
  cases h with
  | box hv ht hs =>
      cases hv
      cases ht
      exact hs
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
    | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
    | fakeMutLoanSkip | shrLoan | botBot | botEnter | adt | cons
    | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]

private theorem node_not_target {θ η : BC.Value}
    (hw : (payload θ η).WellFormed D TyVarCtx.empty Γ ∅ true)
    (ht : HasType D TyVarCtx.empty Γ ∅ (payload θ η) θ)
    (hs : SharedSubtypeVT D TyVarCtx.empty Γ (node θ η) targetType) : False := by
  cases hs with
  | cons hv hτ hc hlen hfields =>
      cases hv
      cases hτ
      exact retained_shared_field_obstruction hw ht (box_view (hfields 0 (by simp)))
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
    | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
    | mutLoan | virtualMutLoan | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip
    | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt
    | bot | shrLoanLeft | mutLoanRight | shrLoanRight
    | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [node, targetType, reduceCtorEq]

private theorem no_refinement {Ω' : Env}
    (h : FixedCurrentRefine D TyVarCtx.empty Γ Ω Ω')
    (hto : Ω'.toBC = Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) targetType)) : False := by
  have hs := stable_refine h invariant acyclic stable_initial
  obtain ⟨hinv', hacyc'⟩ := h.preserves invariant acyclic
  have hwf := hinv'.core.wellFormedAndLive.toWellFormed
  rw [Env.consAnonList_nil] at hwf
  obtain ⟨v₀, v₁, v₂, henv, hcycle, hborrow⟩ := hs
  have hv₁wf := hwf.bindingsWf (⟨.named "borrow", .tuple []⟩, v₁)
    (by rw [henv]; simp [Env.bindings])
  have heq : v₁.toBC = .shrBorrow (some ⟨"a"⟩) targetType := by
    have heq := congrArg (fun env : BC.Env => env.lookup 1) hto
    simpa [henv, Ω, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
      BC.Env.lookup, BC.Env.update] using heq
  obtain ⟨η_outer, rfl⟩ := target_root hv₁wf hborrow heq
  obtain ⟨P, β, τ_p, τ_c, θ, η, hcycle⟩ := hcycle
  have hlook₀ : Ω'.lookup 0 = some v₀ := by rw [henv]; rfl
  have hlook₁ : Ω'.lookup 1 =
      some (.shrBorrow ⟨1⟩ [] ⟨"a"⟩ η_outer (some ⟨"a"⟩) targetType) := by
    rw [henv]
    rfl
  have hcmb : EnvRead Ω' ⟨0, P⟩
      (.cyclicMutBorrow ⟨0⟩ β τ_p τ_c (payload θ η)) := .base hlook₀ hcycle
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hcmb
  have hpaywf : (payload θ η).WellFormed D TyVarCtx.empty Γ ∅ true :=
    hlocal.2.2.2.1
  have hloan : EnvRead Ω' ⟨0, P ++ [.cycle]⟩ (payload θ η) :=
    .base hlook₀ (hcycle.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  have hcml : EnvRead Ω' ⟨0, P ++ [.cycle, .loan, .field 0, .deref]⟩ (loan θ) :=
    .base hlook₀ (hcycle.append (.cyclicMutBorrow rfl rfl
      (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl))))))
  obtain ⟨π_b, β_b, σ_p, σ_c, retained, hpair, htypedBase⟩ := hwf.cmlToCmb hcml
  have hpath := hwf.borrowUnique hcmb hpair rfl rfl
  subst π_b
  have hretained := hpair.det hcmb
  cases hretained
  obtain ⟨π_l, π', vis, α, v_l, w, hlinked, hα, heval, htyped⟩ :=
    hwf.sbToSl (π_b := ⟨1, []⟩) (.base hlook₁ (.base rfl rfl))
  have hpath := hwf.loanUnique hloan hlinked rfl rfl
  subst π_l
  have hvalue := hlinked.det hloan
  cases hvalue
  have hw := node_empty_eval heval
  subst w
  exact node_not_target hpaywf htypedBase
    (htyped.trans decls_wf hpaywf.2 hv₁wf.2.1)

/-- A finite full-invariant source realizes the nested CML/shared-field case.
    The final conjunct is only the precise retained-payload typing limitation;
    it does not yet quantify over arbitrary Refine outputs. -/
theorem finite_checked_shared_field_case :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (Ω_c : BC.Env)
      (p : BC.Place) (T_d : BC.TypeDecl) (π : BC.Path) (π_v : Path),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d → f_d.BorrowChecks D) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      (Γ.live.Finite ∧ Γ.frozen.Finite ∧ Γ.constraints.Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [some ⟨"a"⟩] []) π ∧
      Place Γ Ω p .immut (.adt "T" (some 1) false [some ⟨"a"⟩] [] []) π_v ∧
      BC.EnvWrite Ω.toBC π
        (.cons "T" 1 [some ⟨"a"⟩] [] (T_d.fieldTypes 1 [some ⟨"a"⟩] [])) Ω_c ∧
      (∀ θ η : BC.Value,
        let v := Value.shrLoan true ⟨1⟩ (some ⟨"a"⟩)
          (.adt "T" (some 0) true [some ⟨"a"⟩] []
            [.box (.cyclicMutLoan true ⟨0⟩ none θ []),
             .shrBorrow ⟨2⟩ [] ⟨"a"⟩ η (some ⟨"a"⟩) (.adt "T" [some ⟨"a"⟩] [])])
        v.WellFormed D TyVarCtx.empty Γ ∅ true →
        HasType D TyVarCtx.empty Γ ∅ v θ →
        ¬ SharedSubtypeVT D TyVarCtx.empty Γ (.cyclicMutLoan true ⟨0⟩ none θ [])
          (.cons "T" 0 [some ⟨"a"⟩] []
            [.box (.adt "T" [some ⟨"a"⟩] []),
             .shrBorrow (some ⟨"a"⟩) (.cons "T" 1 [some ⟨"a"⟩] [] [])])) := by
  refine ⟨D, Γ, Ω, Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) targetType),
    p, T_d, ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩, ⟨2, [.loan]⟩,
    decls_wf, ?_, has_decl, rfl,
    ⟨Set.finite_singleton _, Set.finite_empty, Set.finite_empty⟩,
    invariant, acyclic, access, selected, ?_, ?_⟩
  · intro f f_d hf
    cases hf
  · rw [fields_one]
    exact branch_write
  · intro θ η
    dsimp only
    intro hw ht hs
    exact retained_shared_field_obstruction hw ht hs

/-- The four historical checked generators with SB currents fixed in cyclic
    representation cannot realize this selected match
    write. The source has a finite, positive-distance closed cycle and satisfies
    the full simulation invariant; arbitrary finite Refine chains are excluded. -/
theorem checked_refinement_counterexample :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (Ω_c : BC.Env)
      (p : BC.Place) (T_d : BC.TypeDecl) (π : BC.Path) (π_v : Path),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d → f_d.BorrowChecks D) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      (Γ.live.Finite ∧ Γ.frozen.Finite ∧ Γ.constraints.Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      DirectBorrowDep Ω ⟨0⟩ ⟨0⟩ 1 ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [some ⟨"a"⟩] []) π ∧
      Place Γ Ω p .immut (.adt "T" (some 1) false [some ⟨"a"⟩] [] []) π_v ∧
      BC.EnvWrite Ω.toBC π
        (.cons "T" 1 [some ⟨"a"⟩] [] (T_d.fieldTypes 1 [some ⟨"a"⟩] [])) Ω_c ∧
      ¬ (∃ Ω', FixedCurrentRefine D TyVarCtx.empty Γ Ω Ω' ∧ Ω'.toBC = Ω_c) := by
  refine ⟨D, Γ, Ω, Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) targetType),
    p, T_d, ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩, ⟨2, [.loan]⟩,
    decls_wf, ?_, has_decl, rfl,
    ⟨Set.finite_singleton _, Set.finite_empty, Set.finite_empty⟩,
    invariant, acyclic, ?_, access, selected, ?_, ?_⟩
  · intro f f_d hf
    cases hf
  · exact .loan read_cycle rfl
      (.shrLoan rfl rfl
        (.fieldAdt (f := 0) rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl))))
      rfl rfl
  · rw [fields_one]
    exact branch_write
  · rintro ⟨Ω', href, heq⟩
    exact no_refinement href heq

private theorem access_end_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ δ [] .immut τ Pi) : τ = δ ∧ Pi = [] := by
  cases h with
  | base hp ht hPi => exact ⟨ht, hPi⟩
  | derefBox | derefMutBorrow | derefSharedBorrow | enterMutableLoan
    | enterSharedLoan | fieldTuple | fieldCons => simp_all [δ]

private theorem access_inner_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.shrBorrow (some ⟨"a"⟩) δ) [.deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.deref] := by
  cases h with
  | derefSharedBorrow hv hp hPi hk hi =>
      cases hv
      cases hp
      obtain ⟨rfl, rfl⟩ := access_end_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | enterMutableLoan
    | enterSharedLoan | fieldTuple | fieldCons => simp_all

private theorem access_mid_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ σ [.field 1, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.field 1, .deref] := by
  cases h with
  | fieldCons hv hget hp hPi hi =>
      cases hv
      cases hp
      cases hget
      obtain ⟨rfl, rfl⟩ := access_inner_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | derefSharedBorrow | enterMutableLoan
    | enterSharedLoan | fieldTuple => simp_all [σ]

private theorem access_box_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.box σ) [.deref, .field 1, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.deref, .field 1, .deref] := by
  cases h with
  | derefBox hv hp hPi hi =>
      cases hv
      cases hp
      obtain ⟨rfl, rfl⟩ := access_mid_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefMutBorrow | derefSharedBorrow | enterMutableLoan
    | enterSharedLoan | fieldTuple | fieldCons => simp_all

private theorem access_outer_cons_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ outerType [.field 0, .deref, .field 1, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.field 0, .deref, .field 1, .deref] := by
  cases h with
  | fieldCons hv hget hp hPi hi =>
      cases hv
      cases hp
      cases hget
      obtain ⟨rfl, rfl⟩ := access_box_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | derefSharedBorrow | enterMutableLoan
    | enterSharedLoan | fieldTuple => simp_all [outerType]

private theorem access_outer_unique {τ : BC.Value} {Pi : BC.PathElems}
    (h : BC.Access Γ (.shrBorrow (some ⟨"a"⟩) outerType)
      [.deref, .field 0, .deref, .field 1, .deref] .immut τ Pi) :
    τ = δ ∧ Pi = [.deref, .field 0, .deref, .field 1, .deref] := by
  cases h with
  | derefSharedBorrow hv hp hPi hk hi =>
      cases hv
      cases hp
      obtain ⟨rfl, rfl⟩ := access_outer_cons_unique hi
      exact ⟨rfl, hPi⟩
  | base | derefBox | derefMutBorrow | enterMutableLoan
    | enterSharedLoan | fieldTuple | fieldCons => simp_all

private theorem access_unique {τ : BC.Value} {π : BC.Path}
    (h : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    τ = δ ∧ π = ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩ := by
  cases h with
  | @base i root Pi hfind hlook ha hπ =>
      have hknown : Ω.toBC.findVarPos p.var = some 1 := by decide
      have hi : some 1 = some i := hknown.symm.trans hfind
      cases Option.some.inj hi
      have hr := Option.some.inj (hlook.symm.trans lookup_outer)
      subst root
      obtain ⟨rfl, rfl⟩ := access_outer_unique ha
      exact ⟨rfl, hπ⟩

private theorem write_end_unique {out : BC.Value}
    (h : BC.Write δ [] ρ out) : out = ρ := by
  cases h with
  | base hp ho => exact ho
  | derefBox | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
    | fieldTuple | fieldCons => simp_all

private theorem write_inner_unique {out : BC.Value}
    (h : BC.Write (.shrBorrow (some ⟨"a"⟩) δ) [.deref] ρ out) :
    out = .shrBorrow (some ⟨"a"⟩) ρ := by
  cases h with
  | derefShrBorrow hv hp ho hi =>
      cases hv
      cases hp
      have heq := write_end_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | mutLoan | shrLoan
    | fieldTuple | fieldCons => simp_all

private theorem write_mid_unique {out : BC.Value}
    (h : BC.Write σ [.field 1, .deref] ρ out) : out = targetField := by
  cases h with
  | fieldCons hv hget hp ho hi =>
      cases hv
      cases hp
      cases hget
      have heq := write_inner_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
    | fieldTuple => simp_all [σ]

private theorem write_box_unique {out : BC.Value}
    (h : BC.Write (.box σ) [.deref, .field 1, .deref] ρ out) :
    out = .box targetField := by
  cases h with
  | derefBox hv hp ho hi =>
      cases hv
      cases hp
      have heq := write_mid_unique hi
      subst_vars
      rfl
  | base | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
    | fieldTuple | fieldCons => simp_all

private theorem write_outer_cons_unique {out : BC.Value}
    (h : BC.Write outerType [.field 0, .deref, .field 1, .deref] ρ out) :
    out = targetType := by
  cases h with
  | fieldCons hv hget hp ho hi =>
      cases hv
      cases hp
      cases hget
      have heq := write_box_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | derefShrBorrow | mutLoan | shrLoan
    | fieldTuple => simp_all [outerType]

private theorem write_outer_unique {out : BC.Value}
    (h : BC.Write (.shrBorrow (some ⟨"a"⟩) outerType)
      [.deref, .field 0, .deref, .field 1, .deref] ρ out) :
    out = .shrBorrow (some ⟨"a"⟩) targetType := by
  cases h with
  | derefShrBorrow hv hp ho hi =>
      cases hv
      cases hp
      have heq := write_outer_cons_unique hi
      subst_vars
      rfl
  | base | derefBox | derefMutBorrow | mutLoan | shrLoan
    | fieldTuple | fieldCons => simp_all

private theorem write_unique {Ω_c : BC.Env}
    (h : BC.EnvWrite Ω.toBC
      ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩ ρ Ω_c) :
    Ω_c = Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) targetType) := by
  cases h with
  | base hlook hw ho =>
      have heq := Option.some.inj (hlook.symm.trans lookup_outer)
      subst_vars
      have heq := write_outer_unique hw
      rw [heq]

private def branches : List (Nat × BC.Block) := [(0, []), (1, [])]
private def stmt : BC.Statement := .match p branches

private theorem no_statement {n : Nat} {out : Outcome}
    (h : FixedCurrentMatchEval D TyVarCtx.empty Γ Ω n stmt out) : False := by
  cases h with
  | matchCons hs ha hbr hb =>
      cases hs
      have heq := (access_unique ha).1
      cases heq
  | matchAdt hs ha hp hd hbr ht hw hr he hb =>
      cases hs
      obtain ⟨hτ, hπ⟩ := access_unique ha
      cases hτ
      subst_vars
      have hwf := invariant.core.wellFormedAndLive.toWellFormed
      rw [Env.consAnonList_nil] at hwf
      obtain ⟨hv, hpath⟩ := selected.adt_agree hwf hp
      cases hv
      have hdecl := has_decl.unique hd
      subst hdecl
      rw [fields_one] at hw
      exact no_refinement hr (write_unique hw)

private def constructor_view (c : Nat) : BC.Value :=
  .cons "T" c [some ⟨"a"⟩] [] (T_d.fieldTypes c [some ⟨"a"⟩] [])

private def branch_env (c : Nat) : BC.Env :=
  Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩)
    (.cons "T" 0 [some ⟨"a"⟩] []
      [.box (.cons "T" 0 [some ⟨"a"⟩] []
        [.box δ, .shrBorrow (some ⟨"a"⟩) (constructor_view c)]),
       .shrBorrow (some ⟨"a"⟩) δ]))

private def branch_outcomes : Set BC.Outcome :=
  {.state .unit Γ (branch_env 0), .state .unit Γ (branch_env 1)}

private theorem branch_entry {k : Nat} {br : Nat × BC.Block}
    (h : branches[k]? = some br) :
    (k = 0 ∧ br = (0, [])) ∨ (k = 1 ∧ br = (1, [])) := by
  cases k with
  | zero => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | succ k =>
      cases k with
      | zero => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
      | succ k => cases h

private theorem branch_env_write (c : Nat) :
    BC.EnvWrite Ω.toBC ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩
      (constructor_view c) (branch_env c) :=
  .base (τ := .shrBorrow (some ⟨"a"⟩) outerType) lookup_outer
    (.derefShrBorrow rfl rfl rfl
      (.fieldCons rfl rfl rfl rfl
        (.derefBox rfl rfl rfl
          (.fieldCons rfl rfl rfl rfl (.derefShrBorrow rfl rfl rfl (.base rfl rfl)))))) rfl

private theorem bc_statement :
    BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC stmt branch_outcomes := by
  refine .matchAdt (Ωs := branch_env)
    (outs := fun k => {.state .unit Γ (branch_env k)})
    rfl access has_decl ?_ ?_ ?_ ?_ ?_
  · intro br hb
    simp only [branches, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · decide
    · decide
  · intro c hc
    have heq : c = 0 ∨ c = 1 := by
      change c < 2 at hc
      omega
    rcases heq with rfl | rfl
    · exact ⟨(0, []), by simp [branches], rfl⟩
    · exact ⟨(1, []), by simp [branches], rfl⟩
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact branch_env_write 0
    · exact branch_env_write 1
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .empty rfl .refl rfl
    · exact .empty rfl .refl rfl
  · intro k br hb
    rcases branch_entry hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.singleton_subset_iff.mpr (by simp [branch_outcomes])
    · exact Set.singleton_subset_iff.mpr (by simp [branch_outcomes])

/-- A historical fixed-current statement-boundary counterexample, not just a failed preparation
    interface: BC evaluates both empty branches, whereas no LLBCα outcome at
    any fuel exists. Access/header/path uniqueness and fixed-ADT endpoint
    agreement cover every choice of either match rule. -/
theorem statement_counterexample :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (p : BC.Place)
      (T_d : BC.TypeDecl) (Out : Set BC.Outcome),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d → f_d.BorrowChecks D) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      (Γ.live.Finite ∧ Γ.frozen.Finite ∧ Γ.constraints.Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC
        (.match p [(0, []), (1, [])]) Out ∧
      (∀ n out, ¬ FixedCurrentMatchEval D TyVarCtx.empty Γ Ω n
        (.match p [(0, []), (1, [])]) out) ∧
      ∀ n, ¬ FixedCurrentStmtSim D TyVarCtx.empty Γ n Ω (.match p [(0, []), (1, [])]) := by
  refine ⟨D, Γ, Ω, p, T_d, branch_outcomes, decls_wf, ?_, has_decl, rfl,
    ⟨Set.finite_singleton _, Set.finite_empty, Set.finite_empty⟩,
    invariant, acyclic, bc_statement, ?_, ?_⟩
  · intro f f_d hf
    cases hf
  · intro n out h
    exact no_statement h
  · intro n h
    obtain ⟨out, heval, hsim⟩ := h invariant acyclic branch_outcomes bc_statement
    exact no_statement heval

/- Recovery using the now-approved retained-current cyclic operation.
   The counterexamples above concern its fixed-current predecessor. -/
private def repairLevel (b : Bool) : BC.Value := if b then ρ else δ
private def repairView (b : Bool) : BC.Value :=
  .cons "T" 0 [some ⟨"a"⟩] [] [.box δ, .shrBorrow (some ⟨"a"⟩) (repairLevel b)]
private def repairFuture (b : Bool) : BC.Value := .shrLoan (some ⟨"a"⟩) (repairView b)
private def repairOuterType (b : Bool) : BC.Value :=
  .cons "T" 0 [some ⟨"a"⟩] [] [.box (repairView b), .shrBorrow (some ⟨"a"⟩) δ]
private def repairInner (t : Bool) : Value :=
  .shrBorrow ⟨2⟩ [] ⟨"a"⟩ ρ (some ⟨"a"⟩) (repairLevel t)
private def repairNode (q t : Bool) : Value :=
  .adt "T" (some 0) true [some ⟨"a"⟩] [] [.box (loan (repairFuture q)), repairInner t]
private def repairPayload (q t : Bool) : Value :=
  .shrLoan true ⟨1⟩ (some ⟨"a"⟩) (repairNode q t)
private def repairCycle (q t : Bool) : Value :=
  .cyclicMutBorrow ⟨0⟩ none τ_f τ_f (repairPayload q t)
private def repairOuter (ri rc : Bool) : Value :=
  .shrBorrow ⟨1⟩ [] ⟨"a"⟩ (repairOuterType ri) (some ⟨"a"⟩) (repairOuterType rc)
private def repairEnv (q t ri rc : Bool) : Env :=
  ⟨[.binding ⟨.named "cycle", .tuple []⟩ (repairCycle q t),
    .binding ⟨.named "borrow", .tuple []⟩ (repairOuter ri rc),
    .binding ⟨.named "leaf", .tuple []⟩ (.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf)]⟩

private theorem ρ_folds (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α ρ δ :=
  .consAdt rfl rfl has_decl (.refl rfl) (by decide) fields_one rfl
    (by intro i hi; cases hi)

private theorem ρ_wf : ρ.WellFormed D TyVarCtx.empty.toBC :=
  ((ρ_folds ∅).wellFormed_iff decls_wf).mpr (δ_wf _)

private theorem ρ_shared : BC.SharedSubtype D TyVarCtx.empty.toBC Γ ρ δ :=
  (ρ_folds ∅).toShared decls_wf ρ_wf

private theorem repair_level_wf (b : Bool) :
    (repairLevel b).WellFormed D TyVarCtx.empty.toBC := by
  cases b with
  | false => exact δ_wf _
  | true => exact ρ_wf

private theorem repair_level_below (b : Bool) :
    BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel b) δ := by
  cases b with
  | false => exact .refl rfl
  | true => exact ρ_shared

private theorem repair_initial_support (b : Bool) :
    BC.SharedSubtype D TyVarCtx.empty.toBC Γ ρ (repairLevel b) := by
  cases b with
  | false => exact ρ_shared
  | true => exact .refl rfl

private theorem repair_view_subtype {a b : Bool} (Α : BC.LftSet)
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel a) (repairLevel b)) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α (repairView a) (repairView b) := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hkCases with rfl | rfl
  · exact .refl rfl
  · exact .shrBorrow rfl rfl (.refl rfl) h

private theorem repair_view_folds (b : Bool) (Α : BC.LftSet) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α (repairView b) δ :=
  (repair_view_subtype (b := false) Α (repair_level_below b)).trans (constructor_folds Α)

private theorem repair_view_wf (b : Bool) :
    (repairView b).WellFormed D TyVarCtx.empty.toBC :=
  ((repair_view_folds b ∅).wellFormed_iff decls_wf).mpr (δ_wf _)

private theorem repair_future_wf (b : Bool) :
    (repairFuture b).WellFormed D TyVarCtx.empty.toBC := by
  simpa only [repairFuture, BC.Value.WellFormed] using repair_view_wf b

private theorem repair_future_subtype {a b : Bool} (Α : BC.LftSet)
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel a) (repairLevel b)) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α (repairFuture a) (repairFuture b) :=
  .shrLoan rfl rfl (.refl rfl) (repair_view_subtype _ h)

private theorem repair_outer_subtype {a b : Bool} (Α : BC.LftSet)
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel a) (repairLevel b)) :
    BC.Subtype D TyVarCtx.empty.toBC Γ Α (repairOuterType a) (repairOuterType b) := by
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hkCases with rfl | rfl
  · exact .box rfl rfl (repair_view_subtype Α h)
  · exact .refl rfl

private theorem repair_outer_wf (b : Bool) :
    (repairOuterType b).WellFormed D TyVarCtx.empty.toBC :=
  ((repair_outer_subtype (b := false) ∅ (repair_level_below b)).wellFormed_iff decls_wf).mpr
    ((outer_subtype.wellFormed_iff decls_wf).mpr σ_wf)

private theorem repair_loan_subtype (q : Bool) :
    BC.Subtype D TyVarCtx.empty.toBC Γ {some ⟨"a"⟩} (.mutLoan none (repairFuture q)) δ :=
  .mutLoanDeadLeft rfl rfl .empty
    (.shrLoanSubsumed (α := some ⟨"a"⟩) rfl rfl (by simp) (.refl rfl)
      (repair_view_folds q _))

private theorem repair_node_wf (q t : Bool) :
    (repairNode q t).WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true := by
  have hwloan : (loan (repairFuture q)).WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true :=
    ⟨by simp, trivial, repair_future_wf q, by simp⟩
  have hwinner : (repairInner t).WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} true :=
    ⟨.refl rfl, repair_initial_support t, ρ_wf, repair_level_wf t⟩
  refine ⟨⟨T_d, has_decl, rfl, rfl, 0, rfl, by decide, ?_⟩,
    ⟨hwloan, hwinner, trivial⟩, δ_wf _⟩
  intro τf hτf
  rw [fields_zero] at hτf
  subst τf
  refine ⟨rfl, ?_, ?_⟩
  · intro k hk hk'
    have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hkCases with rfl | rfl
    · exact ⟨.box (.mutLoan none (repairFuture q)),
        .box rfl (.cyclicMutLoanVisible rfl (by simp [latestFuture])) rfl,
        (BC.Subtype.box rfl rfl (repair_loan_subtype q)).toCompat_target decls_wf
          (by simpa only [BC.Value.WellFormed] using δ_wf TyVarCtx.empty.toBC)⟩
    · exact ⟨.shrBorrow (some ⟨"a"⟩) (repairLevel t), .shrBorrow rfl rfl,
        (BC.Subtype.shrBorrow (Α := ∅) rfl rfl (.refl rfl)
          (repair_level_below t)).toCompat_target decls_wf
            (by simpa only [BC.Value.WellFormed] using δ_wf TyVarCtx.empty.toBC)⟩
  · intro hfalse
    cases hfalse

private theorem repair_payload_wf (q t : Bool) :
    (repairPayload q t).WellFormed D TyVarCtx.empty Γ ∅ true :=
  ⟨by simp, repair_node_wf q t⟩

private theorem repair_node_typed {q t b : Bool}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t) (repairLevel b)) :
    HasType D TyVarCtx.empty Γ {some ⟨"a"⟩} (repairNode q t) (repairView b) := by
  refine ⟨_, ToBC.total (repair_node_wf q t).consIndexed, ?_⟩
  simp only [repairNode, Value.toBC, List.map_cons, List.map_nil, loan, repairInner,
    latestFuture]
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hkCases with rfl | rfl
  · exact .box rfl rfl (repair_loan_subtype q)
  · exact .shrBorrow rfl rfl (.refl rfl) h

private theorem repair_payload_base {q t : Bool}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t) (repairLevel q)) :
    HasType D TyVarCtx.empty Γ ∅ (repairPayload q t) (repairFuture q) := by
  obtain ⟨τ, hto, ht⟩ := repair_node_typed (q := q) h
  exact ⟨.shrLoan (some ⟨"a"⟩) τ, .shrLoanVisible rfl hto rfl,
    .shrLoan rfl rfl (.refl rfl) ht⟩

private theorem repair_payload_current (q t : Bool) :
    HasType D TyVarCtx.empty Γ ∅ (repairPayload q t) τ_f := by
  obtain ⟨τ, hto, ht⟩ := repair_node_typed (q := q) (t := t) (b := false) (repair_level_below t)
  exact ⟨.shrLoan (some ⟨"a"⟩) τ, .shrLoanVisible rfl hto rfl,
    .shrLoan rfl rfl (.refl rfl) (ht.trans (constructor_folds _))⟩

private theorem repair_cycle_wf (q t : Bool) :
    (repairCycle q t).WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, .empty, repair_payload_current q t,
    repair_payload_wf q t, τ_f_wf, τ_f_wf⟩

private theorem repair_node_shared {q b : Bool} (t : Bool)
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel q) (repairLevel b)) :
    SharedSubtypeVT D TyVarCtx.empty Γ (repairNode q t) (repairOuterType b) := by
  have hb := (repair_view_subtype ∅ h).toShared decls_wf (repair_view_wf q)
  refine .cons rfl rfl (.refl rfl) rfl ?_
  intro k hk
  have hkCases : k = 0 ∨ k = 1 := by simp at hk; omega
  rcases hkCases with rfl | rfl
  · exact .box rfl rfl (.cyclicMutLoan rfl (by simp [repairFuture])
      (.mutLoanDeadLeft rfl rfl .empty
        (.shrLoanLeft (α := some ⟨"a"⟩) rfl rfl hb)))
  · exact .shrBorrow rfl rfl (.refl rfl) ρ_shared

private theorem repair_outer_local {ri rc : Bool}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel ri) (repairLevel rc)) :
    (repairOuter ri rc).WellFormed D TyVarCtx.empty Γ ∅ false :=
  ⟨.refl rfl, (repair_outer_subtype ∅ h).toShared decls_wf (repair_outer_wf ri),
    repair_outer_wf ri, repair_outer_wf rc⟩

private theorem repair_read_inner {t : Bool} {P : PathElems} {w : Value}
    (h : Read (repairInner t) P w) : P = [] ∧ w = repairInner t := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem repair_read_node {q t : Bool} {P : PathElems} {w : Value}
    (h : Read (repairNode q t) P w) :
    (P = [] ∧ w = repairNode q t) ∨
    (P = [.field 0] ∧ w = .box (loan (repairFuture q))) ∨
    (P = [.field 0, .deref] ∧ w = loan (repairFuture q)) ∨
    (P = [.field 1] ∧ w = repairInner t) := by
  cases P with
  | nil => exact .inl ⟨rfl, h.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨v, hc, hr⟩ := Read.cons_iff.mp h
      cases e with
      | field i =>
          cases i with
          | zero =>
              have heq : some (.box (loan (repairFuture q))) = some v := hc
              cases Option.some.inj heq
              rcases read_box hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact .inr (.inl ⟨rfl, rfl⟩)
              · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
          | succ i =>
              cases i with
              | zero =>
                  have heq : some (repairInner t) = some v := hc
                  cases Option.some.inj heq
                  obtain ⟨rfl, rfl⟩ := repair_read_inner hr
                  exact .inr (.inr (.inr ⟨rfl, rfl⟩))
              | succ i => cases hc
      | var | deref | loan | cycle | bot => cases hc

private theorem repair_read_payload {q t : Bool} {P : PathElems} {w : Value}
    (h : Read (repairPayload q t) P w) :
    (P = [] ∧ w = repairPayload q t) ∨
    (P = [.loan] ∧ w = repairNode q t) ∨
    (P = [.loan, .field 0] ∧ w = .box (loan (repairFuture q))) ∨
    (P = [.loan, .field 0, .deref] ∧ w = loan (repairFuture q)) ∨
    (P = [.loan, .field 1] ∧ w = repairInner t) := by
  have hc : ∀ e c, (repairPayload q t).childAt e = some c →
      e = .loan ∧ c = repairNode q t := by
    intro e c hc
    cases e with
    | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | cycle | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases repair_read_node hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))

private theorem repair_read_cycle {q t : Bool} {P : PathElems} {w : Value}
    (h : Read (repairCycle q t) P w) :
    (P = [] ∧ w = repairCycle q t) ∨
    (P = [.cycle] ∧ w = repairPayload q t) ∨
    (P = [.cycle, .loan] ∧ w = repairNode q t) ∨
    (P = [.cycle, .loan, .field 0] ∧ w = .box (loan (repairFuture q))) ∨
    (P = [.cycle, .loan, .field 0, .deref] ∧ w = loan (repairFuture q)) ∨
    (P = [.cycle, .loan, .field 1] ∧ w = repairInner t) := by
  have hc : ∀ e c, (repairCycle q t).childAt e = some c →
      e = .cycle ∧ c = repairPayload q t := by
    intro e c hc
    cases e with
    | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
    | var | deref | loan | bot | field => cases hc
  rcases read_unary hc h with h | ⟨Q, rfl, hr⟩
  · exact .inl h
  · rcases repair_read_payload hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))

private theorem repair_envRead_cases {q t ri rc : Bool} {π : Path} {w : Value}
    (h : EnvRead (repairEnv q t ri rc) π w) :
    (π = ⟨0, []⟩ ∧ w = repairCycle q t) ∨
    (π = ⟨0, [.cycle]⟩ ∧ w = repairPayload q t) ∨
    (π = ⟨0, [.cycle, .loan]⟩ ∧ w = repairNode q t) ∨
    (π = ⟨0, [.cycle, .loan, .field 0]⟩ ∧ w = .box (loan (repairFuture q))) ∨
    (π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = loan (repairFuture q)) ∨
    (π = ⟨0, [.cycle, .loan, .field 1]⟩ ∧ w = repairInner t) ∨
    (π = ⟨1, []⟩ ∧ w = repairOuter ri rc) ∨
    (π = ⟨2, []⟩ ∧ w = .shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) ∨
    (π = ⟨2, [.loan]⟩ ∧ w = leaf) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some (repairCycle q t) = _ := hlook
          cases Option.some.inj heq
          rcases repair_read_cycle hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
          · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
          · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
      | succ i =>
          cases i with
          | zero =>
              have heq : some (repairOuter ri rc) = _ := hlook
              cases Option.some.inj heq
              have hc : ∀ e, (repairOuter ri rc).childAt e = none := by
                intro e
                cases e with
                | var | deref | loan | cycle | bot | field => rfl
              obtain ⟨rfl, rfl⟩ := read_leaf hc hr
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))))
          | succ i =>
              cases i with
              | zero =>
                  have heq : some (Value.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) = _ := hlook
                  cases Option.some.inj heq
                  have hc : ∀ e c,
                      (Value.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf).childAt e = some c →
                      e = .loan ∧ c = leaf := by
                    intro e c hc
                    cases e with
                    | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
                    | var | deref | cycle | bot | field => cases hc
                  rcases read_unary hc hr with ⟨rfl, rfl⟩ | ⟨Q, rfl, hinner⟩
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))))
                  · have hl : ∀ e, leaf.childAt e = none := by
                      intro e
                      cases e with
                      | var | deref | loan | cycle | bot | field => rfl
                    obtain ⟨rfl, rfl⟩ := read_leaf hl hinner
                    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))))
              | succ i => simp [repairEnv, Env.lookup, Env.bindings] at hlook

private theorem repair_loan_origin {q t ri rc : Bool} {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead (repairEnv q t ri rc) π w) (hid : w.loanId = some ℓ) :
    (ℓ = ⟨1⟩ ∧ π = ⟨0, [.cycle]⟩ ∧ w = repairPayload q t) ∨
    (ℓ = ⟨0⟩ ∧ π = ⟨0, [.cycle, .loan, .field 0, .deref]⟩ ∧ w = loan (repairFuture q)) ∨
    (ℓ = ⟨2⟩ ∧ π = ⟨2, []⟩ ∧ w = .shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) := by
  rcases repair_envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid
  · cases hid; exact .inl ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · cases hid
  · cases hid
  · cases hid; exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  · cases hid

private theorem repair_borrow_origin {q t ri rc : Bool} {π : Path} {w : Value} {ℓ : LoanId}
    (h : EnvRead (repairEnv q t ri rc) π w) (hid : w.mutBorrowId = some ℓ) :
    ℓ = ⟨0⟩ ∧ π = ⟨0, []⟩ ∧ w = repairCycle q t := by
  rcases repair_envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid; exact ⟨rfl, rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem repair_pairs {q t : Bool}
    (h : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t) (repairLevel q)) :
    CyclicPairs D TyVarCtx.empty Γ (repairCycle q t) := by
  intro P vis ℓ α τf τs hr
  rcases repair_read_cycle hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
    ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    exact ⟨[], none, _, _, repairPayload q t, .base rfl rfl, repair_payload_base h⟩
  · cases heq

private theorem repair_level_live (b : Bool) : (repairLevel b).AllValidLifetimes Γ := by
  cases b with
  | false =>
      simp [repairLevel, δ, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
        BC.LftLiveOpt, BC.LftLive, Γ]
  | true =>
      simp [repairLevel, ρ, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
        BC.LftLiveOpt, BC.LftLive, Γ]

private theorem repair_cycle_live (q t : Bool) : (repairCycle q t).AllValidLifetimes Γ := by
  simp [repairCycle, repairPayload, repairNode, repairInner, loan, repairFuture, repairView,
    Value.AllValidLifetimes, Values.AllValidLifetimes, BC.Value.AllValidLifetimes,
    BC.Values.AllValidLifetimes, τ_f, δ, ρ, BC.LftLiveOpt, BC.LftLive, Γ]
  exact ⟨repair_level_live q, repair_level_live t⟩

private theorem repair_outer_live (ri rc : Bool) : (repairOuter ri rc).AllValidLifetimes Γ := by
  simp [repairOuter, repairOuterType, repairView,
    Value.AllValidLifetimes, BC.Value.AllValidLifetimes, BC.Values.AllValidLifetimes,
    δ, BC.LftLiveOpt, BC.LftLive, Γ]
  exact ⟨repair_level_live ri, repair_level_live rc⟩

private theorem repair_cycle_check {Ω_s : Env} {v_s : Value} (q t : Bool)
    (hget : Ω_s.bindings[0]? = some (⟨.named "cycle", .tuple []⟩, v_s))
    (hleaf : EnvRead Ω_s ⟨2, []⟩ (.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf))
    (hframe : 0 < Ω_s.curFrame.bindings.length) :
    CheckBinding D TyVarCtx.empty Γ Ω_s 0 (repairCycle q t) := by
  refine ⟨_, _, hget, repair_cycle_wf q t, repair_cycle_live q t, ?_, ?_, ?_, ?_⟩
  · intro P ℓ α₀ α τp w hr
    rcases repair_read_cycle hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro P ℓ Pb α₀ τ₀ α τ hr
    rcases repair_read_cycle hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      exact ⟨⟨2, []⟩, ⟨2, [.loan]⟩, true, some ⟨"a"⟩, leaf, leaf,
        hleaf, .refl rfl, .base rfl rfl, .cons rfl rfl (.refl rfl) rfl
          (by intro k hk; cases hk)⟩
  · intro hbad
    cases hbad
  · intro hbad
    omega

private theorem repair_read_cmb (q t ri rc : Bool) :
    EnvRead (repairEnv q t ri rc) ⟨0, []⟩ (repairCycle q t) :=
  .base rfl (.base rfl rfl)

private theorem repair_read_sl (q t ri rc : Bool) :
    EnvRead (repairEnv q t ri rc) ⟨0, [.cycle]⟩ (repairPayload q t) :=
  .base rfl (.cyclicMutBorrow rfl rfl (.base rfl rfl))

private theorem repair_read_cml (q t ri rc : Bool) :
    EnvRead (repairEnv q t ri rc) ⟨0, [.cycle, .loan, .field 0, .deref]⟩
      (loan (repairFuture q)) :=
  .base rfl (.cyclicMutBorrow rfl rfl
    (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))))

private theorem repair_read_leaf_sl (q t ri rc : Bool) :
    EnvRead (repairEnv q t ri rc) ⟨2, []⟩ (.shrLoan true ⟨2⟩ (some ⟨"a"⟩) leaf) :=
  .base rfl (.base rfl rfl)

private theorem repair_invariant {q t ri rc : Bool}
    (htq : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t) (repairLevel q))
    (hqri : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel q) (repairLevel ri))
    (hrirc : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel ri) (repairLevel rc)) :
    Env.SimInvariant D TyVarCtx.empty Γ [] (repairEnv q t ri rc) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := decls_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        lftWf := context_wf
        allLive := ?_ }
    · intro b hb
      simp [repairEnv, Env.bindings] at hb
      rcases hb with rfl | rfl | rfl
      · exact repair_cycle_wf q t
      · exact repair_outer_local hrirc
      · exact ⟨by simp, leaf_wf _⟩
    · intro π vis ℓ α₀ α τf τs hr
      rcases repair_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τp w hr
      obtain ⟨-, -, heq⟩ := repair_borrow_origin hr rfl
      cases heq
    · intro π vis ℓ α τf τs hr
      rcases repair_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, -, heq⟩ | ⟨-, -, heq⟩
      · cases heq
      · cases heq
        exact ⟨_, _, _, _, _, repair_read_cmb q t ri rc, repair_payload_base htq⟩
      · cases heq
    · intro π ℓ α τp τc w hr
      obtain ⟨-, -, heq⟩ := repair_borrow_origin hr rfl
      cases heq
      exact ⟨_, _, _, _, _, repair_read_cml q t ri rc, repair_payload_base htq⟩
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases repair_loan_origin hr hid with ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rcases repair_loan_origin hr' hid' with
          ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩
        · rfl
        · cases hbad
        · cases hbad
      · rcases repair_loan_origin hr' hid' with
          ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩ | ⟨hbad, -, -⟩
        · cases hbad
        · rfl
        · cases hbad
      · rcases repair_loan_origin hr' hid' with
          ⟨hbad, -, -⟩ | ⟨hbad, -, -⟩ | ⟨-, rfl, -⟩
        · cases hbad
        · cases hbad
        · rfl
    · intro π π' ℓ w w' hr hr' hid hid'
      obtain ⟨rfl, rfl, rfl⟩ := repair_borrow_origin hr hid
      obtain ⟨-, rfl, -⟩ := repair_borrow_origin hr' hid'
      rfl
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases repair_envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
        ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        exact ⟨⟨2, []⟩, ⟨2, [.loan]⟩, true, some ⟨"a"⟩,
          leaf, leaf, repair_read_leaf_sl q t ri rc, .refl rfl, .base rfl rfl,
          .cons rfl rfl (.refl rfl) rfl (by intro k hk; cases hk)⟩
      · cases heq
        exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
          repairNode q t, repairNode q t, repair_read_sl q t ri rc,
          .refl rfl, .base rfl rfl, repair_node_shared t hqri⟩
      · cases heq
      · cases heq
    · intro b hb
      simp [repairEnv, Env.bindings] at hb
      rcases hb with rfl | rfl | rfl
      · exact repair_cycle_live q t
      · exact repair_outer_live ri rc
      · simp [leaf, Value.AllValidLifetimes, Values.AllValidLifetimes,
          BC.LftLiveOpt, BC.LftLive, Γ]
  · intro b w hb hbad
    simp [repairEnv, Env.bindings] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hbad
    · cases hbad
    · cases hbad
  · simp [repairEnv, Env.OuterFramesFrozen, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τf τs hr
    rcases repair_loan_origin hr rfl with ⟨-, -, heq⟩ | ⟨-, rfl, heq⟩ | ⟨-, -, heq⟩
    · cases heq
    · cases heq
      exact ⟨⟨0, []⟩, none, _, _, repairPayload q t, repair_read_cmb q t ri rc, rfl,
        ⟨[.loan, .field 0, .deref], rfl⟩⟩
    · cases heq

private theorem repair_dep_origin {q t ri rc : Bool}
    {π : Path} {w v : Value} {ℓ : LoanId}
    (h : EnvRead (repairEnv q t ri rc) π w)
    (hid : w.toMutOrCyclicBorrow = some (ℓ, v)) :
    ℓ = ⟨0⟩ ∧ v = repairPayload q t := by
  rcases repair_envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid; exact ⟨rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem repair_direct_spec (q t ri rc : Bool) (i j : LoanId) (n : Nat) :
    DirectBorrowDep (repairEnv q t ri rc) i j n ↔ i = ⟨0⟩ ∧ j = ⟨0⟩ ∧ n = 1 := by
  constructor
  · intro h
    cases h with
    | borrow hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := repair_dep_origin hr hid
        rcases repair_read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
    | loan hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := repair_dep_origin hr hid
        rcases repair_read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'; exact ⟨rfl, rfl, hn⟩
        · cases hid'
  · rintro ⟨rfl, rfl, rfl⟩
    exact .loan (repair_read_cmb q t ri rc) rfl
      (.shrLoan rfl rfl
        (.fieldAdt (f := 0) rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))) rfl rfl

private theorem repair_acyclic (q t ri rc : Bool) :
    (repairEnv q t ri rc).BorrowDepAcyclic := by
  have hpositive {i j : LoanId} {n : Nat}
      (h : BorrowDep (repairEnv q t ri rc) i j n) : 0 < n := by
    induction h with
    | single h =>
        rw [(repair_direct_spec q t ri rc _ _ _).mp h |>.2.2]
        decide
    | trans heq h₀ h₁ ih₀ ih₁ =>
        rw [heq]
        omega
  intro i n h
  exact hpositive h

private theorem repair_candidate {q q' t t' : Bool}
    (hq : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel q') (repairLevel q))
    (ht : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t') (repairLevel t)) :
    CyclicCurrentCandidate D TyVarCtx.empty Γ (repairCycle q t) (repairCycle q' t') := by
  have hf := (repair_future_subtype ∅ hq).toShared decls_wf (repair_future_wf q')
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl,
    ⟨rfl, rfl, rfl, hf, .nil⟩, ⟨rfl, rfl, rfl, rfl, rfl, ht⟩, trivial⟩

private theorem repair_old_repr {q q' : Bool} (t : Bool)
    (hq : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel q') (repairLevel q)) :
    CyclicRepr D TyVarCtx.empty Γ (repairCycle q t) (repairCycle q' t) := by
  have hf := (repair_future_subtype ∅ hq).toShared decls_wf (repair_future_wf q')
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl,
    ⟨rfl, rfl, rfl, hf, .nil⟩, ⟨rfl, rfl, rfl, rfl, rfl, .refl rfl⟩, trivial⟩

private theorem repair_initial_prefix :
    DirectRefine D TyVarCtx.empty Γ Ω (repairEnv false false false false) :=
  .initial (i := 0) (v := cycle) (Pi := [.cycle, .loan, .field 1]) rfl
    (.cyclicMutBorrow rfl rfl (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.base rfl rfl))))
    ρ_shared ρ_shared
    (.cyclicMutBorrow rfl rfl rfl
      (.shrLoan rfl rfl rfl (.fieldAdt rfl rfl rfl rfl (.base rfl rfl))))
    (repair_cycle_check false false rfl read_leaf_loan (by decide))
    (.base rfl (.base rfl rfl) rfl)

private theorem repair_checked_candidate {q q' t t' : Bool} (ri rc : Bool)
    (hq : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel q') (repairLevel q))
    (ht : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t') (repairLevel t))
    (hp : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t') (repairLevel q')) :
    CheckedCyclicCurrentCandidate D TyVarCtx.empty Γ
      (repairEnv q t ri rc) (repairEnv q' t' ri rc) :=
  ⟨0, repairCycle q t, repairCycle q' t', rfl, repair_candidate hq ht,
    repair_cycle_check q' t' rfl (repair_read_leaf_sl q t ri rc)
      (by simp [repairEnv, Env.curFrame, Env.bindings]),
    repair_pairs hp, .base rfl (.base rfl rfl) rfl⟩

private theorem repair_existing_base_step {q q' : Bool} (t ri rc : Bool)
    (hq : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel q') (repairLevel q))
    (hp : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel t) (repairLevel q')) :
    DirectRefine D TyVarCtx.empty Γ (repairEnv q t ri rc) (repairEnv q' t ri rc) :=
  .cyclic (i := 0) rfl (repair_old_repr t hq)
    (repair_cycle_check q' t rfl (repair_read_leaf_sl q t ri rc)
      (by simp [repairEnv, Env.curFrame, Env.bindings]))
    (repair_pairs hp) (.base rfl (.base rfl rfl) rfl)

private theorem repair_read_outer {ri rc : Bool} {P : PathElems} {w : Value}
    (h : Read (repairOuter ri rc) P w) : P = [] ∧ w = repairOuter ri rc := by
  apply read_leaf ?_ h
  intro e
  cases e with
  | var | deref | loan | cycle | bot | field => rfl

private theorem repair_outer_check {q t ri_old rc_old ri rc : Bool}
    (hq : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel q) (repairLevel ri))
    (hr : BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairLevel ri) (repairLevel rc)) :
    CheckBinding D TyVarCtx.empty Γ (repairEnv q t ri_old rc_old) 1
      (repairOuter ri rc) := by
  refine ⟨⟨.named "borrow", .tuple []⟩, repairOuter ri_old rc_old, rfl,
    repair_outer_local hr, repair_outer_live ri rc, ?_, ?_, by simp,
    by simp [repairEnv, Env.curFrame, Env.bindings]⟩
  · intro P ℓ α₀ α τp w hread
    obtain ⟨rfl, heq⟩ := repair_read_outer hread
    cases heq
  · intro P ℓ Pb α₀ τ₀ α τ hread
    obtain ⟨rfl, heq⟩ := repair_read_outer hread
    cases heq
    exact ⟨⟨0, [.cycle]⟩, ⟨0, [.cycle, .loan]⟩, true, some ⟨"a"⟩,
      repairNode q t, repairNode q t, repair_read_sl q t ri_old rc_old,
      .refl rfl, .base rfl rfl, repair_node_shared t hq⟩

private theorem repair_outer_lower :
    BC.SharedSubtype D TyVarCtx.empty.toBC Γ (repairOuterType true) (repairOuterType false) :=
  (repair_outer_subtype (a := true) (b := false) ∅ ρ_shared).toShared
    decls_wf (repair_outer_wf true)

private theorem repair_outer_initial :
    DirectRefine D TyVarCtx.empty Γ (repairEnv true true false false)
      (repairEnv true true true false) :=
  .initial (i := 1) (Pi := []) rfl (.base rfl rfl)
    repair_outer_lower repair_outer_lower (.base rfl rfl)
    (repair_outer_check (.refl rfl) ρ_shared)
    (.base rfl (.base rfl rfl) rfl)

private theorem repair_outer_current :
    DirectRefine D TyVarCtx.empty Γ (repairEnv true true true false)
      (repairEnv true true true true) :=
  .current (i := 1) (Pi := []) rfl rfl (by decide) (.refl rfl)
    repair_outer_lower (.base rfl rfl)
    (repair_outer_check (.refl rfl) (.refl rfl))
    (.base rfl (.base rfl rfl) rfl)

private theorem repair_tail :
    Refine D TyVarCtx.empty Γ (repairEnv true true false false)
      (repairEnv true true true true) :=
  .step repair_outer_initial (.step repair_outer_current (.refl rfl))

private theorem repair_BC_invisible (q t ri : Bool) :
    (repairEnv q t ri false).toBC = Ω.toBC := by
  simp [repairEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    Ω, cycle, outer, repairCycle, repairOuter, Value.toBC]
  rfl

private theorem repair_final_image :
    (repairEnv true true true true).toBC =
      Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) targetType) := by
  simp [repairEnv, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
    Ω, cycle, outer, repairCycle, repairOuter, Value.toBC, BC.Env.update]
  rfl

private theorem repair_loans (q t ri rc : Bool) :
    (repairEnv q t ri rc).loans = Ω.loans := rfl

private theorem source_dep_origin {π : Path} {w v : Value} {ℓ : LoanId}
    (h : EnvRead Ω π w) (hid : w.toMutOrCyclicBorrow = some (ℓ, v)) :
    ℓ = ⟨0⟩ ∧ v = payload θ₀ δ := by
  rcases envRead_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hid; exact ⟨rfl, rfl⟩
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid
  · cases hid

private theorem source_direct_spec (i j : LoanId) (n : Nat) :
    DirectBorrowDep Ω i j n ↔ i = ⟨0⟩ ∧ j = ⟨0⟩ ∧ n = 1 := by
  constructor
  · intro h
    cases h with
    | borrow hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := source_dep_origin hr hid
        rcases read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'
    | loan hr hid hread hid' hn =>
        obtain ⟨rfl, rfl⟩ := source_dep_origin hr hid
        rcases read_payload hread with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hid'
        · cases hid'
        · cases hid'
        · cases hid'; exact ⟨rfl, rfl, hn⟩
        · cases hid'
  · rintro ⟨rfl, rfl, rfl⟩
    exact .loan read_cycle rfl
      (.shrLoan rfl rfl
        (.fieldAdt (f := 0) rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl)))) rfl rfl

private theorem repair_graph (q t ri rc : Bool) (i j : LoanId) (n : Nat) :
    DirectBorrowDep (repairEnv q t ri rc) i j n ↔ DirectBorrowDep Ω i j n :=
  (repair_direct_spec q t ri rc i j n).trans (source_direct_spec i j n).symm

private theorem repair_borrow_graph (q t ri rc : Bool) (i j : LoanId) (n : Nat) :
    BorrowDep (repairEnv q t ri rc) i j n ↔ BorrowDep Ω i j n := by
  constructor
  · intro h
    induction h with
    | single h => exact .single ((repair_graph q t ri rc _ _ _).mp h)
    | trans heq h₀ h₁ ih₀ ih₁ => exact .trans heq ih₀ ih₁
  · intro h
    induction h with
    | single h => exact .single ((repair_graph q t ri rc _ _ _).mpr h)
    | trans heq h₀ h₁ ih₀ ih₁ => exact .trans heq ih₀ ih₁

private theorem repair_base_first_rejected :
    ¬ CyclicPairs D TyVarCtx.empty Γ (repairCycle true false) := by
  intro hp
  have hl : Read (repairCycle true false) [.cycle, .loan, .field 0, .deref]
      (loan (repairFuture true)) :=
    .cyclicMutBorrow rfl rfl
      (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.derefBox rfl rfl (.base rfl rfl))))
  obtain ⟨P, β, τp, τc, w, hr, ht⟩ := hp hl
  rcases repair_read_cycle hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
    ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
  · cases heq
    exact retained_shared_field_obstruction (repair_payload_wf true false) ht
      (.cyclicMutLoan rfl (by simp [repairFuture, repairView, repairLevel, targetField])
        (.mutLoanDeadLeft rfl rfl .empty
          (.shrLoanLeft (α := some ⟨"a"⟩) rfl rfl (.refl rfl))))
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq

private theorem repair_selected (q t ri rc : Bool) :
    Place Γ (repairEnv q t ri rc) p .immut leaf ⟨2, [.loan]⟩ :=
  .base (i := 1) rfl rfl
    (.derefShrBorrow rfl (repair_read_sl q t ri rc) rfl (.inl rfl)
      (.fieldAdt rfl rfl rfl
        (.derefBox rfl rfl
          (.cyclicMutLoan rfl (repair_read_cmb q t ri rc)
            (.enterSharedLoan rfl (by decide)
              (.fieldAdt rfl rfl rfl
                (.derefShrBorrow rfl (repair_read_leaf_sl q t ri rc) rfl (.inl rfl)
                  (.base rfl rfl))))))))

private theorem repair_final_branch_image :
    (repairEnv true true true true).toBC = branch_env 1 := by
  have hc : constructor_view 1 = ρ := by
    rw [constructor_view, fields_one]
    rfl
  rw [repair_final_image]
  simp only [branch_env, hc]
  rfl

private theorem repair_statement (n : Nat) :
    EvalStmt D TyVarCtx.empty Γ (repairEnv true true false false) n stmt
      (.state .unit Γ (repairEnv true true true true)) := by
  have ha : BC.EnvAccess Γ (repairEnv true true false false).toBC p .immut δ
      ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩ := by
    rw [repair_BC_invisible]
    exact access
  have ht : SharedSubtypeVT D TyVarCtx.empty Γ leaf (constructor_view 1) := by
    rw [constructor_view, fields_one]
    exact .cons rfl rfl (.refl rfl) rfl (by intro k hk; cases hk)
  have hw : BC.EnvWrite (repairEnv true true false false).toBC
      ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩ (constructor_view 1) (branch_env 1) := by
    rw [repair_BC_invisible]
    exact branch_env_write 1
  exact .matchAdt (l := 1) rfl ha (repair_selected true true false false) has_decl
    rfl ht hw repair_tail repair_final_branch_image (.empty rfl .refl rfl)

private theorem repair_complete_refine :
    Refine D TyVarCtx.empty Γ Ω (repairEnv true true true true) :=
  .step repair_initial_prefix
    (.step (repair_checked_candidate (q := false) (q' := true) (t := false) (t' := true)
      false false ρ_shared ρ_shared (.refl rfl)).toDirectRefine repair_tail)

private theorem repair_original_statement (n : Nat) :
    EvalStmt D TyVarCtx.empty Γ Ω n stmt
      (.state .unit Γ (repairEnv true true true true)) := by
  have ht : SharedSubtypeVT D TyVarCtx.empty Γ leaf (constructor_view 1) := by
    rw [constructor_view, fields_one]
    exact .cons rfl rfl (.refl rfl) rfl (by intro k hk; cases hk)
  exact .matchAdt (l := 1) rfl access selected has_decl rfl ht (branch_env_write 1)
    repair_complete_refine repair_final_branch_image (.empty rfl .refl rfl)

/-- Concrete recovery, not a universal preparation theorem. An actual initial
    prefix prepares the retained SB. The approved checked cyclic operation
    can then lower its current and the CML base together,
    or lower current first and use the EXISTING cyclic rule afterward.
    Actual initial/current tail steps realize the ORIGINAL selected BC write.
    Every intermediate has the full invariant, identical IDs and exact counted
    graph. Actual match evaluation starts from the ORIGINAL source at every
    fuel. The fixed-current historical impossibility remains separately
    stated; it makes no assertion about the extended semantics. -/
theorem supported_retained_current_match_repair :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx)
      (Ω Ω₁ Ω_a Ω₂ Ω₃ Ω₄ : Env) (Ω_c : BC.Env)
      (p : BC.Place) (T_d : BC.TypeDecl) (π : BC.Path) (π_v : Path)
      (Out : Set BC.Outcome),
      D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d → f_d.BorrowChecks D) ∧
      D.HasTypeDecl "T" T_d ∧ T_d.constructors.length = 2 ∧
      (Γ.live.Finite ∧ Γ.frozen.Finite ∧ Γ.constraints.Finite) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt "T" [some ⟨"a"⟩] []) π ∧
      Place Γ Ω p .immut (.adt "T" (some 1) false [some ⟨"a"⟩] [] []) π_v ∧
      BC.EnvWrite Ω.toBC π
        (.cons "T" 1 [some ⟨"a"⟩] [] (T_d.fieldTypes 1 [some ⟨"a"⟩] [])) Ω_c ∧
      DirectRefine D TyVarCtx.empty Γ Ω Ω₁ ∧
      CheckedCyclicCurrentCandidate D TyVarCtx.empty Γ Ω₁ Ω₂ ∧
      CheckedCyclicCurrentCandidate D TyVarCtx.empty Γ Ω₁ Ω_a ∧
      DirectRefine D TyVarCtx.empty Γ Ω₁ Ω₂ ∧
      DirectRefine D TyVarCtx.empty Γ Ω₁ Ω_a ∧
      DirectRefine D TyVarCtx.empty Γ Ω_a Ω₂ ∧
      DirectRefine D TyVarCtx.empty Γ Ω₂ Ω₃ ∧
      DirectRefine D TyVarCtx.empty Γ Ω₃ Ω₄ ∧
      Refine D TyVarCtx.empty Γ Ω₂ Ω₄ ∧ Ω₄.toBC = Ω_c ∧
      Refine D TyVarCtx.empty Γ Ω Ω₄ ∧
      (∀ n, EvalStmt D TyVarCtx.empty Γ Ω n (.match p [(0, []), (1, [])])
        (.state .unit Γ Ω₄)) ∧
      (∀ Ω_i ∈ [Ω₁, Ω_a, Ω₂, Ω₃], Ω_i.toBC = Ω.toBC) ∧
      (∀ Ω_i ∈ [Ω₁, Ω_a, Ω₂, Ω₃, Ω₄],
        Env.SimInvariant D TyVarCtx.empty Γ [] Ω_i ∧ Ω_i.BorrowDepAcyclic ∧
        Ω_i.loans = Ω.loans ∧
        (∀ i j n, DirectBorrowDep Ω_i i j n ↔ DirectBorrowDep Ω i j n) ∧
        (∀ i j n, BorrowDep Ω_i i j n ↔ BorrowDep Ω i j n) ∧
        Place Γ Ω_i p .immut (.adt "T" (some 1) false [some ⟨"a"⟩] [] []) π_v) ∧
      EnvRead Ω₁ ⟨0, [.cycle, .loan, .field 1]⟩
        (.shrBorrow ⟨2⟩ [] ⟨"a"⟩ (.cons "T" 1 [some ⟨"a"⟩] [] [])
          (some ⟨"a"⟩) (.adt "T" [some ⟨"a"⟩] [])) ∧
      EnvRead Ω₂ ⟨0, [.cycle, .loan, .field 1]⟩
        (.shrBorrow ⟨2⟩ [] ⟨"a"⟩ (.cons "T" 1 [some ⟨"a"⟩] [] [])
          (some ⟨"a"⟩) (.cons "T" 1 [some ⟨"a"⟩] [] [])) ∧
      EnvRead Ω₂ ⟨0, [.cycle, .loan, .field 0, .deref]⟩
        (.cyclicMutLoan true ⟨0⟩ none
          (.shrLoan (some ⟨"a"⟩) (.cons "T" 0 [some ⟨"a"⟩] []
            [.box (.adt "T" [some ⟨"a"⟩] []),
             .shrBorrow (some ⟨"a"⟩) (.cons "T" 1 [some ⟨"a"⟩] [] [])])) []) ∧
      BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC (.match p [(0, []), (1, [])]) Out ∧
      (∀ n, EvalStmt D TyVarCtx.empty Γ Ω₂ n (.match p [(0, []), (1, [])])
        (.state .unit Γ Ω₄)) ∧
      Outcome.Sim D TyVarCtx.empty Out (.state .unit Γ Ω₄) ∧
      (¬ ∃ Ω', FixedCurrentRefine D TyVarCtx.empty Γ Ω Ω' ∧ Ω'.toBC = Ω_c) ∧
      (∀ n out, ¬ FixedCurrentMatchEval D TyVarCtx.empty Γ Ω n
        (.match p [(0, []), (1, [])]) out) := by
  have hi₁ := repair_invariant (q := false) (t := false) (ri := false) (rc := false)
    (.refl rfl) (.refl rfl) (.refl rfl)
  have hi_a := repair_invariant (q := false) (t := true) (ri := false) (rc := false)
    ρ_shared (.refl rfl) (.refl rfl)
  have hi₂ := repair_invariant (q := true) (t := true) (ri := false) (rc := false)
    (.refl rfl) ρ_shared (.refl rfl)
  have hi₃ := repair_invariant (q := true) (t := true) (ri := true) (rc := false)
    (.refl rfl) (.refl rfl) ρ_shared
  have hi₄ := repair_invariant (q := true) (t := true) (ri := true) (rc := true)
    (.refl rfl) (.refl rfl) (.refl rfl)
  refine ⟨D, Γ, Ω, repairEnv false false false false, repairEnv false true false false,
    repairEnv true true false false, repairEnv true true true false,
    repairEnv true true true true, Ω.toBC.update 1 (.shrBorrow (some ⟨"a"⟩) targetType),
    p, T_d, ⟨1, [.deref, .field 0, .deref, .field 1, .deref]⟩, ⟨2, [.loan]⟩,
    branch_outcomes, decls_wf, ?_, has_decl, rfl,
    ⟨Set.finite_singleton _, Set.finite_empty, Set.finite_empty⟩,
    invariant, acyclic, access, selected, ?_, repair_initial_prefix,
    repair_checked_candidate false false ρ_shared ρ_shared (.refl rfl),
    repair_checked_candidate false false (.refl rfl) ρ_shared ρ_shared,
    (repair_checked_candidate (q := false) (q' := true) (t := false) (t' := true)
      false false ρ_shared ρ_shared (.refl rfl)).toDirectRefine,
    (repair_checked_candidate (q := false) (q' := false) (t := false) (t' := true)
      false false (.refl rfl) ρ_shared ρ_shared).toDirectRefine,
    repair_existing_base_step true false false ρ_shared (.refl rfl),
    repair_outer_initial, repair_outer_current, repair_tail, repair_final_image,
    repair_complete_refine, repair_original_statement,
    ?_, ?_, ?_, ?_, repair_read_cml true true false false,
    bc_statement, repair_statement, ?_, ?_, ?_⟩
  · intro f f_d hf
    cases hf
  · rw [fields_one]
    exact branch_write
  · intro Ω_i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact repair_BC_invisible false false false
    · exact repair_BC_invisible false true false
    · exact repair_BC_invisible true true false
    · exact repair_BC_invisible true true true
  · intro Ω_i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hi₁, repair_acyclic _ _ _ _, repair_loans _ _ _ _,
        repair_graph _ _ _ _, repair_borrow_graph _ _ _ _, repair_selected _ _ _ _⟩
    · exact ⟨hi_a, repair_acyclic _ _ _ _, repair_loans _ _ _ _,
        repair_graph _ _ _ _, repair_borrow_graph _ _ _ _, repair_selected _ _ _ _⟩
    · exact ⟨hi₂, repair_acyclic _ _ _ _, repair_loans _ _ _ _,
        repair_graph _ _ _ _, repair_borrow_graph _ _ _ _, repair_selected _ _ _ _⟩
    · exact ⟨hi₃, repair_acyclic _ _ _ _, repair_loans _ _ _ _,
        repair_graph _ _ _ _, repair_borrow_graph _ _ _ _, repair_selected _ _ _ _⟩
    · exact ⟨hi₄, repair_acyclic _ _ _ _, repair_loans _ _ _ _,
        repair_graph _ _ _ _, repair_borrow_graph _ _ _ _, repair_selected _ _ _ _⟩
  · exact .base rfl
      (.cyclicMutBorrow rfl rfl (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.base rfl rfl))))
  · exact .base rfl
      (.cyclicMutBorrow rfl rfl (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.base rfl rfl))))
  · refine ⟨hi₄, repair_acyclic _ _ _ _, ?_⟩
    rw [repair_final_branch_image]
    simp [branch_outcomes]
  · rintro ⟨Ω', href, heq⟩
    exact no_refinement href heq
  · intro n out h
    exact no_statement h

/-- In this SAME prepared fixture, base-first satisfies old CyclicRepr and
    its complete own-source CheckBinding, but fails target CyclicPairs.
    The successful current-first order above is therefore substantive. -/
theorem retained_current_base_first_guard_failure :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω₁ : Env) (v v_bad : Value),
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω₁ ∧ Ω₁.BorrowDepAcyclic ∧
      Ω₁.lookup 0 = some v ∧ CyclicRepr D TyVarCtx.empty Γ v v_bad ∧
      CheckBinding D TyVarCtx.empty Γ Ω₁ 0 v_bad ∧
      ¬ CyclicPairs D TyVarCtx.empty Γ v_bad := by
  exact ⟨D, Γ, repairEnv false false false false, repairCycle false false,
    repairCycle true false,
    repair_invariant (.refl rfl) (.refl rfl) (.refl rfl),
    repair_acyclic _ _ _ _, rfl, repair_old_repr false ρ_shared,
    repair_cycle_check true false rfl (repair_read_leaf_sl false false false false)
      (by decide), repair_base_first_rejected⟩

/-- The same current-only intermediate also supports the alternative design:
    unrestricted physical Read/Write plus whole-binding and target-pair checks.
    Every existing current-rule premise except its canonical spine is present.
    This does NOT assert an actual DirectRefine.current derivation. -/
theorem retained_current_physical_context_witness :
    ∃ (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω_s Ω_t : Env) (v v' : Value)
      (Pi : PathElems) (ℓ : LoanId) (P_b : Projs) (α₀ : Lifetime)
      (τ₀ τ τ' : BC.Value) (α : Option Lifetime),
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_s ∧ Ω_s.BorrowDepAcyclic ∧
      Ω_s.lookup 0 = some v ∧ Read v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ) ∧
      ¬ CurrentViewSpine Γ v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ) ∧
      α ≠ none ∧ BC.SharedSubtype D TyVarCtx.empty.toBC Γ τ₀ τ' ∧
      BC.SharedSubtype D TyVarCtx.empty.toBC Γ τ' τ ∧
      Write v Pi (.shrBorrow ℓ P_b α₀ τ₀ α τ') v' ∧
      CheckBinding D TyVarCtx.empty Γ Ω_s 0 v' ∧
      CyclicPairs D TyVarCtx.empty Γ v' ∧ EnvWrite Ω_s ⟨0, []⟩ v' Ω_t ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_t ∧ Ω_t.BorrowDepAcyclic ∧
      Ω_t.toBC = Ω_s.toBC := by
  refine ⟨D, Γ, repairEnv false false false false, repairEnv false true false false,
    repairCycle false false, repairCycle false true, [.cycle, .loan, .field 1],
    ⟨2⟩, [], ⟨"a"⟩, ρ, δ, ρ, some ⟨"a"⟩,
    repair_invariant (.refl rfl) (.refl rfl) (.refl rfl),
    repair_acyclic _ _ _ _, rfl, ?_, ?_, by decide, .refl rfl, ρ_shared, ?_,
    repair_cycle_check false true rfl (repair_read_leaf_sl false false false false)
      (by decide),
    repair_pairs (q := false) (t := true) ρ_shared, .base rfl (.base rfl rfl) rfl,
    repair_invariant ρ_shared (.refl rfl) (.refl rfl),
    repair_acyclic _ _ _ _, ?_⟩
  · exact .cyclicMutBorrow rfl rfl
      (.shrLoan rfl rfl (.fieldAdt rfl rfl rfl (.base rfl rfl)))
  · intro h
    exact h
  · exact .cyclicMutBorrow rfl rfl rfl
      (.shrLoan rfl rfl rfl (.fieldAdt rfl rfl rfl rfl (.base rfl rfl)))
  · exact (repair_BC_invisible false true false).trans
      (repair_BC_invisible false false false).symm

end BorrowCheck.LLBCA.CyclicSharedField

end
