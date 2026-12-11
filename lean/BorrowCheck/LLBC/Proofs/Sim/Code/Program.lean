module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.CaseContracts
public import BorrowCheck.LLBC.Proofs.Sim.Code.Erasure
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.BC.Proofs.StatementRank

@[expose] public section

namespace BorrowCheck.LLBCA.Program

private theorem forall_foldl_union {α : Type} (P : String → Prop)
    (f : α → Finset String) (xs : List α) (s : Finset String) :
    (∀ a ∈ xs.foldl (fun acc x => acc ∪ f x) s, P a) ↔
      (∀ a ∈ s, P a) ∧ ∀ x ∈ xs, ∀ a ∈ f x, P a := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
      simp [List.foldl_cons, ih, Finset.mem_union, or_imp, forall_and, and_assoc]

private theorem support_of_mem {α : Type} {P : String → Prop}
    {f : α → Finset String} {xs : List α}
    (h : ∀ a ∈ xs.foldl (fun acc x => acc ∪ f x) ∅, P a)
    {x : α} (hx : x ∈ xs) : ∀ a ∈ f x, P a :=
  ((forall_foldl_union P f xs ∅).mp h).2 x hx

private theorem eraseLft_subst (σ : BC.Subst) (α : Option BC.LftVar) :
    BC.LftVar.mapFree (fun _ => none) (BC.LftVar.subst σ α) =
      BC.LftVar.mapFree (fun _ => none) α := by
  match α with
  | none => rfl
  | some (.bound _) => rfl
  | some (.free a) =>
      show BC.LftVar.mapFree (fun _ => none) (BC.LftVar.ofOpt (σ.lftVars a)) = _
      cases σ.lftVars a with
      | none => rfl
      | some _ => rfl

private theorem observe_shift {δ σ ρ : BC.Subst} {a : String}
    (ht : ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    ((σ.shift.tyVars a).subst δ.shift).eraseLifetimes = (ρ.shift.tyVars a).eraseLifetimes := by
  have h := congrArg (BC.Ty.shiftLft 0) ht
  simp only [BC.Ty.eraseLifetimes] at h ⊢
  have hs : σ.shift.tyVars a = (σ.tyVars a).shiftLft 0 := rfl
  have hr : ρ.shift.tyVars a = (ρ.tyVars a).shiftLft 0 := rfl
  rw [hs, hr, BC.Ty.shiftLft_subst (σ.tyVars a) 0 δ δ.shift rfl (fun _ => rfl),
    BC.Ty.mapOptLifetimes_shiftLft, BC.Ty.mapOptLifetimes_shiftLft, h]

theorem observe_value (δ σ ρ : BC.Subst) (τ : BC.Ty)
    (ht : ∀ a ∈ τ.allTypeVars,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    ((τ.subst σ).subst δ).eraseLifetimes =
      (τ.subst ρ).eraseLifetimes := by
  cases τ with
  | lit l => simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes]
  | symbolic s τ =>
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes]
  | ifThenElse s τ₀ τ₁ =>
      simp only [BC.Ty.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes]
      congr 1
      · exact observe_value δ σ ρ τ₀ (fun a ha => (ht a).1 ha)
      · exact observe_value δ σ ρ τ₁ (fun a ha => (ht a).2 ha)
  | var a =>
      simp only [BC.Ty.subst]
      exact ht a (by simp [BC.Ty.allTypeVars])
  | tuple ts =>
      simp only [BC.Ty.allTypeVars] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro τ hτ
      exact observe_value δ σ ρ τ (support_of_mem ht hτ)
  | mutBorrow α tp tc =>
      simp only [BC.Ty.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, eraseLft_subst]
      congr 1
      · exact observe_value δ σ ρ tp (fun a ha => (ht a).1 ha)
      · exact observe_value δ σ ρ tc (fun a ha => (ht a).2 ha)
  | resBorrow α p β f =>
      simp only [BC.Ty.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, eraseLft_subst]
      congr 1
      · exact observe_value δ σ ρ p (fun a ha => (ht a).1 ha)
      · exact observe_value δ σ ρ f (fun a ha => (ht a).2 ha)
  | resLoan α p c β f =>
      simp only [BC.Ty.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, eraseLft_subst]
      congr 1
      · exact observe_value δ σ ρ p (fun a ha => (ht a).1.1 ha)
      · exact observe_value δ σ ρ c (fun a ha => (ht a).1.2 ha)
      · exact observe_value δ σ ρ f (fun a ha => (ht a).2 ha)
  | shrBorrow α τ | mutLoan α τ | shrLoan α τ =>
      simp only [BC.Ty.allTypeVars] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, eraseLft_subst]
      congr 1
      exact observe_value δ σ ρ τ ht
  | box τ | bot τ =>
      simp only [BC.Ty.allTypeVars] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes]
      congr 1
      exact observe_value δ σ ρ τ ht
  | fnPtr n C ts τ =>
      simp only [BC.Ty.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, List.map_map,
        Function.comp_def, BC.LftVarConstraint.mapFree, eraseLft_subst]
      congr 1
      · apply List.map_congr_left
        intro τ' hτ'
        exact observe_value δ.shift σ.shift ρ.shift τ'
          (support_of_mem (fun a ha => observe_shift ((ht a).1 ha)) hτ')
      · exact observe_value δ.shift σ.shift ρ.shift τ (fun a ha => observe_shift ((ht a).2 ha))
  | adt T αs ts =>
      simp only [BC.Ty.allTypeVars] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, List.map_map,
        Function.comp_def, eraseLft_subst]
      congr 1
      apply List.map_congr_left
      intro τ hτ
      exact observe_value δ σ ρ τ (support_of_mem ht hτ)
  | cons T tag ts vs =>
      simp only [BC.Ty.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Ty.subst, BC.Ty.eraseLifetimes, BC.Ty.mapOptLifetimes, List.map_map, Function.comp_def]
      congr 1
      · apply List.map_congr_left
        intro τ hτ
        exact observe_value δ σ ρ τ (support_of_mem (fun a ha => (ht a).1 ha) hτ)
      · apply List.map_congr_left
        intro τ hτ
        exact observe_value δ σ ρ τ (support_of_mem (fun a ha => (ht a).2 ha) hτ)
  | variants T ts V =>
      simp only [BC.Ty.eraseLifetimes, BC.Ty.subst_variants, BC.Ty.mapOptLifetimes_variants,
        List.map_map]
      congr 1
      · apply List.map_congr_left
        intro τ hτ
        exact observe_value δ σ ρ τ
          (support_of_mem (fun a ha => ht a (BC.Ty.mem_allTypeVars_variants.mpr (.inl ha))) hτ)
      · apply List.map_congr_left
        intro υs? hυs?
        cases υs? with
        | none => rfl
        | some υs =>
            simp only [Function.comp_apply, Option.map_some, List.map_map, Option.some.injEq]
            apply List.map_congr_left
            intro τ hτ
            have hlt : sizeOf τ < sizeOf (BC.Ty.variants T ts V) := by
              have h₁ := List.sizeOf_lt_of_mem hτ
              have h₂ := List.sizeOf_lt_of_mem hυs?
              simp only [Option.some.sizeOf_spec] at h₂
              simp only [BC.Ty.variants.sizeOf_spec]
              omega
            exact observe_value δ σ ρ τ (fun a ha =>
              ht a (BC.Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs?, τ, hτ, ha⟩)))
termination_by sizeOf τ

theorem observe_operand (δ σ ρ : BC.Subst) (op : BC.Operand)
    (ht : ∀ a ∈ op.allTypeVars,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    eraseOp ((op.subst σ).subst δ) =
      eraseOp (op.subst ρ) := by
  cases op with
  | move p | copy p | lit lv => simp only [BC.Operand.subst, eraseOp]
  | tuple ops =>
      simp only [BC.Operand.allTypeVars] at ht
      simp only [BC.Operand.subst, eraseOp, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro op hop
      exact observe_operand δ σ ρ op (support_of_mem ht hop)
  | cons T tag ts ops =>
      simp only [BC.Operand.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Operand.subst, eraseOp, List.map_map, Function.comp_def]
      congr 1
      · apply List.map_congr_left
        intro τ hτ
        exact observe_value δ σ ρ τ (support_of_mem (fun a ha => (ht a).1 ha) hτ)
      · apply List.map_congr_left
        intro op hop
        exact observe_operand δ σ ρ op (support_of_mem (fun a ha => (ht a).2 ha) hop)
termination_by sizeOf op

theorem observe_rvalue (δ σ ρ : BC.Subst) (rv : BC.Rvalue)
    (ht : ∀ a ∈ rv.allTypeVars,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    eraseRv ((rv.subst σ).subst δ) =
      eraseRv (rv.subst ρ) := by
  cases rv with
  | op op | unOp u op | new op | cast op τ_int =>
      simp only [BC.Rvalue.allTypeVars] at ht
      simp only [BC.Rvalue.subst, eraseRv]
      congr 1
      exact observe_operand δ σ ρ op ht
  | mutBorrow p | resBorrow p | shrBorrow p => rfl
  | fnPtr f αs ts =>
      simp only [BC.Rvalue.allTypeVars] at ht
      simp only [BC.Rvalue.subst, eraseRv, List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro τ hτ
      exact observe_value δ σ ρ τ (support_of_mem ht hτ)
  | binOp b op₀ op₁ =>
      simp only [BC.Rvalue.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Rvalue.subst, eraseRv]
      congr 1
      · exact observe_operand δ σ ρ op₀ (fun a ha => (ht a).1 ha)
      · exact observe_operand δ σ ρ op₁ (fun a ha => (ht a).2 ha)

mutual

theorem observe_statement (δ σ ρ : BC.Subst) (s : BC.Statement)
    (ht : ∀ a ∈ s.allTypeVars,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    eraseStmt ((s.subst σ).subst δ) =
      eraseStmt (s.subst ρ) := by
  cases s with
  | abort | nop | «return» | «break» n | «continue» n | free p =>
      simp only [BC.Statement.subst, eraseStmt]
  | assign p rv =>
      simp only [BC.Statement.allTypeVars] at ht
      simp only [BC.Statement.subst, eraseStmt]
      congr 1
      exact observe_rvalue δ σ ρ rv ht
  | call p f αs ts ops =>
      simp only [BC.Statement.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Statement.subst, eraseStmt, List.map_map, Function.comp_def]
      congr 1
      · apply List.map_congr_left
        intro τ hτ
        exact observe_value δ σ ρ τ (support_of_mem (fun a ha => (ht a).1 ha) hτ)
      · apply List.map_congr_left
        intro op hop
        exact observe_operand δ σ ρ op (support_of_mem (fun a ha => (ht a).2 ha) hop)
  | callPtr p op ops =>
      simp only [BC.Statement.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Statement.subst, eraseStmt, List.map_map, Function.comp_def]
      congr 1
      · exact observe_operand δ σ ρ op (fun a ha => (ht a).1 ha)
      · apply List.map_congr_left
        intro op hop
        exact observe_operand δ σ ρ op (support_of_mem (fun a ha => (ht a).2 ha) hop)
  | switch p branches fallback =>
      simp only [BC.Statement.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Statement.subst, eraseStmt]
      congr 1
      · exact observe_litBranches δ σ ρ branches (fun a ha => (ht a).1 ha)
      · exact observe_fallback δ σ ρ fallback (fun a ha => (ht a).2 ha)
  | «match» p branches =>
      simp only [BC.Statement.allTypeVars] at ht
      simp only [BC.Statement.subst, eraseStmt]
      congr 1
      exact observe_ctorBranches δ σ ρ branches ht
  | loop b =>
      simp only [BC.Statement.allTypeVars] at ht
      simp only [BC.Statement.subst, eraseStmt]
      congr 1
      exact observe_block δ σ ρ b ht
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem observe_block (δ σ ρ : BC.Subst) (b : BC.Block)
    (ht : ∀ a ∈ BC.Block.allTypeVars b,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    eraseBlock (BC.Block.subst δ (BC.Block.subst σ b)) =
      eraseBlock (BC.Block.subst ρ b) := by
  cases b with
  | nil => rfl
  | cons s b =>
      simp only [BC.Block.allTypeVars, Finset.mem_union, or_imp] at ht
      simp only [BC.Block.subst, eraseBlock]
      congr 1
      · exact observe_statement δ σ ρ s (fun a ha => (ht a).1 ha)
      · exact observe_block δ σ ρ b (fun a ha => (ht a).2 ha)
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

theorem observe_litBranches (δ σ ρ : BC.Subst) (bs : BC.PartialMap BC.Literal.Val BC.Block)
    (ht : ∀ a ∈ BC.Statement.allTypeVarsLitBranches bs,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    eraseLitBranches
        (BC.Statement.substLitBranches δ (BC.Statement.substLitBranches σ bs)) =
      eraseLitBranches (BC.Statement.substLitBranches ρ bs) := by
  cases bs with
  | mk dom get =>
      simp only [BC.Statement.substLitBranches, eraseLitBranches]
      congr 1
      funext k h
      apply observe_block δ σ ρ (get k h)
      intro a ha
      apply ht a
      simp only [BC.Statement.allTypeVarsLitBranches]
      exact Finset.mem_sup.mpr ⟨⟨k, h⟩, Finset.mem_attach _ _, ha⟩
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

theorem observe_ctorBranches (δ σ ρ : BC.Subst) (bs : BC.PartialMap Nat BC.Block)
    (ht : ∀ a ∈ BC.Statement.allTypeVarsCtorBranches bs,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    eraseCtorBranches
        (BC.Statement.substCtorBranches δ (BC.Statement.substCtorBranches σ bs)) =
      eraseCtorBranches (BC.Statement.substCtorBranches ρ bs) := by
  cases bs with
  | mk dom get =>
      simp only [BC.Statement.substCtorBranches, eraseCtorBranches]
      congr 1
      funext k h
      apply observe_block δ σ ρ (get k h)
      intro a ha
      apply ht a
      simp only [BC.Statement.allTypeVarsCtorBranches]
      exact Finset.mem_sup.mpr ⟨⟨k, h⟩, Finset.mem_attach _ _, ha⟩
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

theorem observe_fallback (δ σ ρ : BC.Subst) (b : Option BC.Block)
    (ht : ∀ a ∈ BC.Statement.allTypeVarsFallback b,
      ((σ.tyVars a).subst δ).eraseLifetimes = (ρ.tyVars a).eraseLifetimes) :
    eraseFallback
        (BC.Statement.substFallback δ (BC.Statement.substFallback σ b)) =
      eraseFallback (BC.Statement.substFallback ρ b) := by
  cases b with
  | none => rfl
  | some b =>
      simp only [BC.Statement.allTypeVarsFallback] at ht
      simp only [BC.Statement.substFallback, eraseFallback]
      congr 1
      exact observe_block δ σ ρ b ht
termination_by BC.Statement.fallbackRank b
decreasing_by statement_rank_decreasing

end

theorem finite_type_eq {f_d : BC.FunDecl} {σ δ : BC.Subst}
    {αs : List BC.Lifetime} {τs : List BC.Ty}
    (hlen : τs.length = f_d.typeVars.length)
    (hty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.tyVars a))
    (a : String) (ha : a ∈ f_d.typeVars) :
    (LLBC.FunDecl.callSubst f_d αs (τs.map (BC.Ty.subst δ))).tyVars a =
      (σ.tyVars a).subst δ := by
  show (match f_d.typeVars.findIdx? (fun b => decide (b = a)) with
      | some j => ((τs.map (BC.Ty.subst δ))[j]?).getD (.var a)
      | none => .var a) = _
  cases hf : f_d.typeVars.findIdx? (fun b => decide (b = a)) with
  | none =>
      have hn := List.findIdx?_eq_none_iff.mp hf a ha
      simp at hn
  | some j =>
      obtain ⟨hj, hname, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hname' : f_d.typeVars[j] = a := by simpa using hname
      have hget : f_d.typeVars[j]? = some a := by
        simpa only [hname'] using List.getElem?_eq_getElem hj
      have hjτ : j < τs.length := by omega
      have harg := hty j a hget
      have hval := Option.some.inj ((List.getElem?_eq_getElem hjτ).symm.trans harg)
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjτ, Option.map_some,
        Option.getD_some, hval]

theorem call_body_agreement {D : BC.DeclCtx} {Δ : TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List BC.Lifetime} {τs : List BC.Ty}
    (hwf : f_d.WellFormed D)
    (hlenτ : τs.length = f_d.typeVars.length)
    (hty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.tyVars a)) :
    SameLifetimeErasure
      (BC.Block.subst Δ.layoutSubst (BC.Block.subst σ f_d.body))
      (BC.Block.subst (LLBC.FunDecl.callSubst f_d
        (αs.map Δ.layoutSubst.renameLft) (τs.map (BC.Ty.subst Δ.layoutSubst))) f_d.body) := by
  unfold SameLifetimeErasure
  apply observe_block
  intro a ha
  have hscope : BC.Block.allTypeVars f_d.body ⊆ f_d.typeVars.toFinset :=
    BC.FunDecl.WellFormed.bodyTypeVars hwf
  have hmem : a ∈ f_d.typeVars := List.mem_toFinset.mp (hscope ha)
  rw [finite_type_eq (δ := Δ.layoutSubst) hlenτ hty a hmem]

end BorrowCheck.LLBCA.Program

end
