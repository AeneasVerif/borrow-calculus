/-
  The structural function `Value.expandFn` is an LLBCα expansion (`Value.Expand`) of
  weakly well-formed values (`doc/Proofs/llbca.typ`, § Statement evaluation). The
  other expansions only agree with it up to the layout annotations of their BC types
  (`BorrowCheck.BC.Proofs.ExpandAnnotations`).
-/
module

public import BorrowCheck.LLBCA.Proofs.ExpandFn
public import BorrowCheck.BC.Proofs.ExpandGraph
public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem bc_expand (s : SymbolicId) (b : Bool) {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {τ : BC.Ty} (h : τ.WellFormed D δ) : BC.Ty.Expand s b τ (τ.expandFn s b) :=
  BC.Ty.Expand.expandFn s b τ (BC.Ty.ClosedIn.toLCv h.closed)

private theorem bc_expands (s : SymbolicId) (b : Bool) {τs : List BC.Ty}
    (h : ∀ τ ∈ τs, τ.Closed) : BC.Tys.Expand s b τs (τs.map (BC.Ty.expandFn s b)) := by
  induction τs with
  | nil => exact List.Forall₂.nil
  | cons τ τs ih =>
      exact List.Forall₂.cons
        (BC.Ty.Expand.expandFn s b τ (BC.Ty.ClosedIn.toLCv (h τ (List.mem_cons_self ..))))
        (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

/-- The structural expansion of a weakly well-formed value is an expansion: its
    expanded type annotations are well formed, hence closed. -/
theorem Value.Expand.expandFn (s : SymbolicId) (b : Bool) {D : BC.DeclCtx} {Δ : TyVarCtx}
    (v : Value) (hw : v.WeakWellFormed D Δ) : Value.Expand s b v (v.expandFn s b) := by
  induction hsz : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ N ih =>
  subst hsz
  have ih' : ∀ v₁ : Value, sizeOf v₁ < sizeOf v → v₁.WeakWellFormed D Δ →
      Value.Expand s b v₁ (v₁.expandFn s b) := fun v₁ hlt h₁ => ih _ hlt v₁ h₁ rfl
  have hlist : ∀ vs : List Value, sizeOf vs < sizeOf v → Values.WeakWellFormed D Δ vs →
      ∀ k (hk : k < vs.length), Value.Expand s b vs[k]
        ((vs.map (Value.expandFn s b))[k]'(by simpa only [List.length_map] using hk)) := by
    intro vs hlt hws k hk
    rw [List.getElem_map]
    exact ih' _ (lt_trans (List.sizeOf_lt_of_mem (List.getElem_mem hk)) hlt)
      (hws.mem (List.getElem_mem hk))
  have hclosed : ∀ {τs : List BC.Ty} {P : BC.Ty → Prop},
      (∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ ∧ P τ) → ∀ τ ∈ τs, τ.Closed :=
    fun h τ hτ => (h τ hτ).1.closed
  cases v with
  | lit q v_lit => rw [Value.expandFn]; exact .lit rfl rfl
  | var a v₀ =>
      obtain ⟨τ, -, -, -, hw₀⟩ := hw
      rw [Value.expandFn]
      exact .var rfl rfl (ih' _ (by simp only [Value.var.sizeOf_spec]; omega) hw₀)
  | tuple vs =>
      rw [Value.expandFn]
      exact .tuple rfl rfl (by simp only [List.length_map])
        (hlist vs (by simp only [Value.tuple.sizeOf_spec]; omega) hw)
  | mutLoan vis ℓ α₀ α τ_f τs =>
      rw [Value.expandFn]
      exact .mutLoan rfl rfl (bc_expand s b hw.1) (bc_expands s b (hclosed hw.2))
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v₀ =>
      rw [Value.expandFn]
      exact .mutBorrow rfl rfl (bc_expand s b hw.2.2.2.2) (bc_expand s b hw.2.2.1)
        (ih' _ (by simp only [Value.mutBorrow.sizeOf_spec]; omega) hw.2.1)
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          rw [Value.expandFn]
          exact .deadMutBorrowNone rfl rfl (bc_expand s b hw.2.2.2.2.1) (bc_expand s b hw.2.1)
            (bc_expand s b hw.2.2.2.2.2.2) (bc_expand s b hw.2.2.1)
      | some v₀ =>
          rw [Value.expandFn]
          exact .deadMutBorrowSome rfl rfl (bc_expand s b hw.2.2.2.2.1) (bc_expand s b hw.2.1)
            (bc_expand s b hw.2.2.2.2.2.2.1) (bc_expand s b hw.2.2.1)
            (ih' _ (by simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega)
              hw.2.2.2.2.2.2.2.2)
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      rw [Value.expandFn]
      exact .cyclicMutLoan rfl rfl (bc_expand s b hw.1) (bc_expands s b (hclosed hw.2))
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v₀ =>
      rw [Value.expandFn]
      exact .cyclicMutBorrow rfl rfl (bc_expand s b hw.2.2.2.2.2.2.1) (bc_expand s b hw.2.2.2.1)
        (bc_expand s b hw.2.2.2.2.2.2.2.2) (bc_expand s b hw.2.2.2.2.1)
        (ih' _ (by simp only [Value.cyclicMutBorrow.sizeOf_spec]; omega) hw.2.2.1)
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v₀ =>
      rw [Value.expandFn]
      exact .pinnedMutBorrow rfl rfl (bc_expand s b hw.2.2.2.2.2.2) (bc_expand s b hw.2.2.2.1)
        (bc_expand s b hw.2.2.2.2.1)
        (ih' _ (by simp only [Value.pinnedMutBorrow.sizeOf_spec]; omega) hw.2.2.1)
  | virtualMutLoan α₀ α v₀ τ_f τs =>
      rw [Value.expandFn]
      exact .virtualMutLoan rfl rfl (ih' _ (by simp only [Value.virtualMutLoan.sizeOf_spec]; omega) hw.1) (bc_expand s b hw.2.2.1)
        (bc_expands s b (hclosed hw.2.2.2))
  | fakeMutLoan α v₀ =>
      rw [Value.expandFn]
      exact .fakeMutLoan rfl rfl (ih' _ (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega) hw)
  | shrLoan vis ℓ α v₀ =>
      rw [Value.expandFn]
      exact .shrLoan rfl rfl (ih' _ (by simp only [Value.shrLoan.sizeOf_spec]; omega) hw)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      rw [Value.expandFn]
      exact .shrBorrow rfl rfl (bc_expand s b hw.2.1) (bc_expand s b hw.2.2)
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          rw [Value.expandFn]
          exact .deadShrBorrowNone rfl rfl (bc_expand s b hw.2.2) (bc_expand s b hw.1)
      | some v₀ =>
          rw [Value.expandFn]
          exact .deadShrBorrowSome rfl rfl (bc_expand s b hw.2.2.1) (bc_expand s b hw.1)
            (ih' _ (by simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]; omega)
              hw.2.2.2.2)
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      rw [Value.expandFn]
      exact .resBorrow rfl rfl (bc_expand s b hw.2.1)
        (bc_expands s b (hclosed hw.2.2.2.2.2)) (bc_expand s b hw.2.2.2.2.1)
        (bc_expand s b hw.2.2.1)
  | activatedResBorrow α τ_p β τ_f v₀ =>
      have hc := hw.1.closed
      rw [Value.expandFn]
      exact .activatedResBorrow rfl rfl
        (BC.Ty.Expand.expandFn s b τ_p (BC.Ty.ClosedIn.toLCv hc.2.1))
        (BC.Ty.Expand.expandFn s b τ_f (BC.Ty.ClosedIn.toLCv hc.2.2.2))
        (ih' _ (by simp only [Value.activatedResBorrow.sizeOf_spec]; omega) hw.2.1)
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      rw [Value.expandFn]
      exact .cyclicResBorrow rfl rfl (bc_expand s b hw.2.2.2.1) (bc_expand s b hw.2.1)
        (bc_expand s b hw.2.2.2.2.1) (bc_expands s b (hclosed hw.2.2.2.2.2))
  | resLoan res ℓ α₀ α τ_p v₀ vis β₀ β τ_f τs =>
      rw [Value.expandFn]
      exact .resLoan rfl rfl (bc_expand s b hw.2.2.2.1) (ih' _ (by simp only [Value.resLoan.sizeOf_spec]; omega) hw.1)
        (bc_expand s b hw.2.2.2.2.1) (bc_expands s b (hclosed hw.2.2.2.2.2))
  | activatedResLoan α τ_p τ_c β τ_f v₀ =>
      have hc := hw.1.closed
      rw [Value.expandFn]
      exact .activatedResLoan rfl rfl
        (BC.Ty.Expand.expandFn s b τ_p (BC.Ty.ClosedIn.toLCv hc.2.1))
        (BC.Ty.Expand.expandFn s b τ_c (BC.Ty.ClosedIn.toLCv hc.2.2.1))
        (BC.Ty.Expand.expandFn s b τ_f (BC.Ty.ClosedIn.toLCv hc.2.2.2.2))
        (ih' _ (by simp only [Value.activatedResLoan.sizeOf_spec]; omega) hw.2.1)
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v₀ =>
      rw [Value.expandFn]
      exact .cyclicResLoan rfl rfl (bc_expand s b hw.2.1) (bc_expands s b (hclosed hw.2.2))
        (ih' _ (by simp only [Value.cyclicResLoan.sizeOf_spec]; omega) hw.1)
  | box v₀ =>
      rw [Value.expandFn]
      exact .box rfl rfl (ih' _ (by simp only [Value.box.sizeOf_spec]; omega) hw)
  | adt T n cons αs τs vs =>
      obtain ⟨⟨Td, -, -, hα, -⟩, hws, hτs⟩ := hw
      rw [Value.expandFn]
      cases cons with
      | true =>
          rw [if_pos rfl]
          exact .adtCons rfl rfl (by simp only [List.length_map])
            (hlist vs (by simp only [Value.adt.sizeOf_spec]; omega) hws)
      | false =>
          rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
          refine .adt rfl rfl ?_ (bc_expands s b (fun τ hτ => (hτs τ hτ).closed))
            (by simp only [List.length_map]) (hlist vs (by simp only [Value.adt.sizeOf_spec]; omega) hws)
          cases αs with
          | none => exact .none
          | some hd =>
              obtain ⟨αs, θ₀⟩ := hd
              exact .some ⟨rfl, bc_expand s b (hα αs θ₀ rfl).2.2.1⟩
  | variants T n τs vs V =>
      obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, hws⟩ := hw
      have hc := hV.closed
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Variants.LC_iff] at hc
      rw [Value.expandFn]
      refine .variants rfl rfl (by simp only [List.length_map])
        (hlist vs (by simp only [Value.variants.sizeOf_spec]; omega) hws) (by simp)
        (fun m => ?_) (fun m υs υs' h => ?_) (fun m υs υs' h k hk hk' => ?_)
      · rw [BC.Variants.lookup_map_optMap_eq_none]
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        obtain rfl := Option.some.inj (h.1.symm.trans h₀)
        simp
      · obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp h.2
        obtain rfl := Option.some.inj (h.1.symm.trans h₀)
        simp only [List.getElem_map]
        exact BC.Ty.Expand.expandFn s b _ (BC.Ty.ClosedIn.toLCv
          (hc.2 _ (BC.Variants.mem_set_of_lookup_none hnone (BC.Variants.lookup_mem h₀)) _
            (List.getElem_mem hk)))
  | bot ov τ =>
      cases ov with
      | none => rw [Value.expandFn]; exact .botNone rfl rfl
      | some v₀ =>
          rw [Value.expandFn]
          exact .botSome rfl rfl
            (ih' _ (by simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]; omega) hw.2.1)
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨-, hfn, f_d, -, -, -, -, hfn₀⟩ := hw
      rw [Value.expandFn]
      exact .fnPtr rfl rfl (bc_expand s b hfn) (bc_expand s b hfn₀)
  | ifThenElse s' b' v₀ τ_i_0 τ =>
      by_cases hs : s = s'
      · subst hs
        rw [Value.expandFn, if_pos rfl]
        exact .ifThenElseSame rfl (ih' _ (by simp only [Value.ifThenElse.sizeOf_spec]; omega) hw.1)
      · rw [Value.expandFn, if_neg hs]
        exact .ifThenElseOther rfl hs rfl (ih' _ (by simp only [Value.ifThenElse.sizeOf_spec]; omega) hw.1)
          (bc_expand s b hw.2.2.2.2) (bc_expand s b hw.2.1)

/-- The structural expansion of an environment whose bindings are weakly well
    formed is an expansion. -/
theorem Env.Expand.expandFn (s : SymbolicId) (b : Bool) {D : BC.DeclCtx} {Δ : TyVarCtx}
    (Ω : Env) (hw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    Env.Expand s b Ω (Ω.expandFn s b) := by
  obtain ⟨es, U⟩ := Ω
  simp only [Env.Expand, Env.expandFn]
  simp only [Env.bindings] at hw
  refine ⟨?_, trivial⟩
  induction es with
  | nil => exact List.Forall₂.nil
  | cons e es ih =>
      refine List.Forall₂.cons ?_
        (ih (fun q hq => hw q (List.mem_filterMap.mpr (by
          obtain ⟨x, hx, hxq⟩ := List.mem_filterMap.mp hq
          exact ⟨x, List.mem_cons_of_mem _ hx, hxq⟩))))
      cases e with
      | frame => exact .inl ⟨rfl, rfl⟩
      | binding binder v =>
          exact .inr ⟨binder, v, _, rfl, rfl, Value.Expand.expandFn s b v
            (hw (binder, v) (List.mem_filterMap.mpr ⟨.binding binder v, List.mem_cons_self .., rfl⟩))⟩

end BorrowCheck.LLBCA

end
