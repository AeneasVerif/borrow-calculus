/-
  The LLBCα expansion relation `Value.Expand` is contained in the graph of the
  structural function `Value.expandFn`, and coincides with it on weakly
  well-formed values (`doc/Proofs/llbca.typ`, § Statement evaluation).
-/
module

public import BorrowCheck.LLBCA.Proofs.ExpandFn
public import BorrowCheck.BC.Proofs.ExpandGraph
public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A pointwise BC expansion of a list of types is its structural expansion. -/
theorem _root_.BorrowCheck.BC.Values.Expand.eq_map {s : SymbolId} {b : Bool}
    {τs τs' : List BC.Value} (h : BC.Values.Expand s b τs τs') :
    τs' = τs.map (BC.Value.expandFn s b) := by
  induction h with
  | nil => rfl
  | cons hx _ ih => rw [List.map_cons, BC.Value.Expand.eq_expandFn hx, ih]

private theorem map_eq_of_getElem {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ k (hk : k < vs.length), vs'[k] = Value.expandFn s b vs[k]) :
    vs' = vs.map (Value.expandFn s b) := by
  apply List.ext_getElem (by simpa only [List.length_map] using hlen.symm)
  intro i h₁ h₂
  rw [List.getElem_map]
  exact h i (by simpa only [List.length_map] using h₂)

/-- Every LLBCα expansion is the structural expansion. -/
theorem Value.Expand.eq_expandFn {s : SymbolId} {b : Bool} {v v' : Value}
    (h : Value.Expand s b v v') : v' = v.expandFn s b := by
  induction h with
  | lit h h' => subst h h'; rw [Value.expandFn]
  | var h h' _ ih => subst h h'; rw [Value.expandFn, ih]
  | tuple h h' hlen _ ih =>
      subst h h'
      rw [Value.expandFn, map_eq_of_getElem hlen ih]
  | mutLoan h h' hf hs =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hf, BC.Values.Expand.eq_map hs]
  | mutBorrow h h' h₀ h₁ _ ih =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn h₀, BC.Value.Expand.eq_expandFn h₁, ih]
  | deadMutBorrow h h' h₀ h₁ h₂ h₃ =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn h₀, BC.Value.Expand.eq_expandFn h₁,
        BC.Value.Expand.eq_expandFn h₂, BC.Value.Expand.eq_expandFn h₃]
  | cyclicMutLoan h h' hf hs =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hf, BC.Values.Expand.eq_map hs]
  | cyclicMutBorrow h h' h₀ h₁ h₂ h₃ _ ih =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn h₀, BC.Value.Expand.eq_expandFn h₁,
        BC.Value.Expand.eq_expandFn h₂, BC.Value.Expand.eq_expandFn h₃, ih]
  | pinnedMutBorrow h h' h₀ h₁ h₂ _ ih =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn h₀, BC.Value.Expand.eq_expandFn h₁,
        BC.Value.Expand.eq_expandFn h₂, ih]
  | virtualMutLoan h h' _ hf hs ih =>
      subst h h'
      rw [Value.expandFn, ih, BC.Value.Expand.eq_expandFn hf, BC.Values.Expand.eq_map hs]
  | fakeMutLoan h h' _ ih => subst h h'; rw [Value.expandFn, ih]
  | shrLoan h h' _ ih => subst h h'; rw [Value.expandFn, ih]
  | shrBorrow h h' h₀ h₁ =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn h₀, BC.Value.Expand.eq_expandFn h₁]
  | deadShrBorrow h h' h₀ h₁ =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn h₀, BC.Value.Expand.eq_expandFn h₁]
  | resBorrow h h' hp hs hf₀ hf =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hp, BC.Values.Expand.eq_map hs,
        BC.Value.Expand.eq_expandFn hf₀, BC.Value.Expand.eq_expandFn hf]
  | activatedResBorrow h h' hp hf _ ih =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hp, BC.Value.Expand.eq_expandFn hf, ih]
  | cyclicResBorrow h h' hf₀ hf hp hs =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hf₀, BC.Value.Expand.eq_expandFn hf,
        BC.Value.Expand.eq_expandFn hp, BC.Values.Expand.eq_map hs]
  | resLoan h h' hp _ hf hs ih =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hp, ih, BC.Value.Expand.eq_expandFn hf,
        BC.Values.Expand.eq_map hs]
  | activatedResLoan h h' hp hc hf _ ih =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hp, BC.Value.Expand.eq_expandFn hc,
        BC.Value.Expand.eq_expandFn hf, ih]
  | cyclicResLoan h h' hf hs _ ih =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn hf, BC.Values.Expand.eq_map hs, ih]
  | box h h' _ ih => subst h h'; rw [Value.expandFn, ih]
  | adtCons h h' hlen _ ih =>
      subst h h'
      rw [Value.expandFn, if_pos rfl, if_pos rfl, map_eq_of_getElem hlen ih]
  | adt h h' hθ hτs hlen _ ih =>
      subst h h'
      rw [Value.expandFn, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
        BC.Values.Expand.eq_map hτs, map_eq_of_getElem hlen ih]
      cases hθ with
      | none => rfl
      | @some a c hr =>
          obtain ⟨a₁, a₂⟩ := a
          obtain ⟨c₁, c₂⟩ := c
          obtain ⟨h₁, h₂⟩ := hr
          dsimp only at h₁ h₂
          subst h₁
          rw [Option.map_some, BC.Value.Expand.eq_expandFn h₂]
  | botNone h h' => subst h h'; rw [Value.expandFn]
  | botSome h h' _ ih => subst h h'; rw [Value.expandFn, ih]
  | fnPtr h h' h₀ h₁ =>
      subst h h'
      rw [Value.expandFn, BC.Value.Expand.eq_expandFn h₀, BC.Value.Expand.eq_expandFn h₁]
  | ifThenElseSame h _ ih => subst h; rw [Value.expandFn, if_pos rfl, ih]
  | ifThenElseOther h hs h' _ h₀ h₁ ih =>
      subst h h'
      rw [Value.expandFn, if_neg hs, ih, BC.Value.Expand.eq_expandFn h₀,
        BC.Value.Expand.eq_expandFn h₁]

/-- Every LLBCα expansion of an environment is its structural expansion. -/
theorem Env.Expand.eq_expandFn {s : SymbolId} {b : Bool} {Ω Ω' : Env}
    (h : Env.Expand s b Ω Ω') : Ω' = Ω.expandFn s b := by
  obtain ⟨es⟩ := Ω
  obtain ⟨es'⟩ := Ω'
  simp only [Env.Expand] at h
  simp only [Env.expandFn, Env.mk.injEq]
  induction h with
  | nil => rfl
  | cons hx _ ih =>
      rw [List.map_cons, ← ih]
      congr 1
      rcases hx with ⟨rfl, rfl⟩ | ⟨binder, v, v', rfl, rfl, hv⟩
      · rfl
      · rw [Value.Expand.eq_expandFn hv]

private theorem bc_expand (s : SymbolId) (b : Bool) {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {τ : BC.Value} (h : τ.WellFormed D δ) : BC.Value.Expand s b τ (τ.expandFn s b) :=
  BC.Value.Expand.expandFn s b τ (BC.Value.ClosedIn.toLCv h.closed)

private theorem bc_expands (s : SymbolId) (b : Bool) {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.Closed) : BC.Values.Expand s b τs (τs.map (BC.Value.expandFn s b)) := by
  induction τs with
  | nil => exact List.Forall₂.nil
  | cons τ τs ih =>
      exact List.Forall₂.cons
        (BC.Value.Expand.expandFn s b τ (BC.Value.ClosedIn.toLCv (h τ (List.mem_cons_self ..))))
        (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

/-- The structural expansion of a weakly well-formed value is an expansion: its
    expanded type annotations are well formed, hence closed. -/
theorem Value.Expand.expandFn (s : SymbolId) (b : Bool) {D : BC.DeclCtx} {Δ : TyVarCtx}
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
  have hclosed : ∀ {τs : List BC.Value} {P : BC.Value → Prop},
      (∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ ∧ P τ) → ∀ τ ∈ τs, τ.Closed :=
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
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      rw [Value.expandFn]
      exact .deadMutBorrow rfl rfl (bc_expand s b hw.2.2.2.2.1) (bc_expand s b hw.2.1)
        (bc_expand s b hw.2.2.2.2.2.2) (bc_expand s b hw.2.2.1)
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
  | deadShrBorrow α τ₀ τ =>
      rw [Value.expandFn]
      exact .deadShrBorrow rfl rfl (bc_expand s b hw.2.2) (bc_expand s b hw.1)
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      rw [Value.expandFn]
      exact .resBorrow rfl rfl (bc_expand s b hw.2.1)
        (bc_expands s b (hclosed hw.2.2.2.2.2)) (bc_expand s b hw.2.2.2.2.1)
        (bc_expand s b hw.2.2.1)
  | activatedResBorrow α τ_p β τ_f v₀ =>
      have hc := hw.1.closed
      rw [Value.expandFn]
      exact .activatedResBorrow rfl rfl
        (BC.Value.Expand.expandFn s b τ_p (BC.Value.ClosedIn.toLCv hc.2.1))
        (BC.Value.Expand.expandFn s b τ_f (BC.Value.ClosedIn.toLCv hc.2.2.2))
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
        (BC.Value.Expand.expandFn s b τ_p (BC.Value.ClosedIn.toLCv hc.2.1))
        (BC.Value.Expand.expandFn s b τ_c (BC.Value.ClosedIn.toLCv hc.2.2.1))
        (BC.Value.Expand.expandFn s b τ_f (BC.Value.ClosedIn.toLCv hc.2.2.2.2))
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
theorem Env.Expand.expandFn (s : SymbolId) (b : Bool) {D : BC.DeclCtx} {Δ : TyVarCtx}
    (Ω : Env) (hw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    Env.Expand s b Ω (Ω.expandFn s b) := by
  obtain ⟨es⟩ := Ω
  simp only [Env.Expand, Env.expandFn]
  simp only [Env.bindings] at hw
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
